/-!
# Автономное Ядро Гиперколлатца $\mathcal{H}_K$ и Энергетический Фактор-Граф $\mathcal{E}_K$
(`CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph`)

Полностью самодостаточная динамическая система «в медленном времени» (шаг = $K$ тактов Терраса):
* `hyperStep K N`: оператор редуктора $N \mapsto T^K(N \bmod 2^K) + 3^{S_{\text{odd}}(K, N \bmod 2^K)} \cdot \lfloor N / 2^K \rfloor$.
* `EnergyLevel`: агрегированный узел энергетического графа $\mathcal{E}_K$:
  - `sink`: **Сток** (объединение всех сжимающих плиток с $2^K > 3^s$, где $H_K(N) < N$);
  - `excited s`: **Возбуждённый уровень энергии** $s \in \{s_{\min} \dots K\}$ (все упрямые плитки с $3^s > 2^K$).
* `EnergyTransition`: точное ребро $E_s \to E_{s'}$ (или $E_s \to \text{Сток}$), подсчитывающее:
  - `branchCount`: точное число аделических ветвей из $M_s \cdot 2^K$ продолжений уровня $s$,
  - `excised2K`: сколько из этих ветвей уже на горизонте $2K$ схлопываются в сжимающую над-плитку
    ($2^{2K} > 3^{s + s'}$) и немедленно уходят в Сток второго порядка!
-/

namespace CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph

/-- Базовый тактовый оператор окна `K`: возвращает `(T^K(y), S_odd(K, y))` -/
def evalWindow (K y : Nat) : Nat × Nat :=
  let rec go (steps cur oddCnt : Nat) : Nat × Nat :=
    match steps with
    | 0 => (cur, oddCnt)
    | k + 1 =>
        if cur % 2 == 1 then
          go k ((3 * cur + 1) / 2) (oddCnt + 1)
        else
          go k (cur / 2) oddCnt
  go K y 0

/-- **Оператор Гипершага $H_K(N)$** в медленном времени (1 такт = $K$ бинарных шагов) -/
def hyperStep (K N : Nat) : Nat :=
  let mod2 := 2 ^ K
  let y := N % mod2
  let m := N / mod2
  let (c, s) := evalWindow K y
  c + (3 ^ s) * m

/-- Классификация нечётного числа / плитки по энергетическому уровню окна `K` -/
inductive EnergyState where
  | sink               -- Сток: 2^K > 3^s (гарантированное сжатие за 1 гипершаг)
  | level (s : Nat)    -- Возбуждённый уровень энергии s: 3^s > 2^K
  deriving DecidableEq, Repr

/-- Определение энергетического состояния плитки `y mod 2^K` -/
def tileEnergy (K y : Nat) : EnergyState :=
  let (_, s) := evalWindow K (y % (2 ^ K))
  if (2 ^ K : Nat) > (3 ^ s : Nat) then .sink else .level s

/-- Узел энергетического графа $\mathcal{E}_K$ -/
structure EnergyNode where
  s          : Nat         -- энергетический уровень (число нечётных шагов в окне K)
  tileCount  : Nat         -- число упрямых плиток M_s на этом уровне
  sampleRes  : List Nat    -- первые представители остатков y mod 2^K
  deriving Repr

/-- Направленное ребро в энергетическом фактор-графе $\mathcal{E}_K$ -/
structure EnergyEdge where
  srcLevel      : Nat           -- исходный уровень энергии s
  dstState      : EnergyState   -- целевой уровень энергии s' или Сток (.sink)
  branchCount   : Nat           -- точное число переходов из M_s * 2^K ветвей
  excisedAt2K   : Nat           -- сколько из них схлопывается в сжимающую над-плитку 2K (2^{2K} > 3^{s+s'})
  surviving2K   : Nat           -- сколько ветвей реально остаётся открытыми после 2K тактов
  deriving Repr

/-- Полный Энергетический Фактор-Граф $\mathcal{E}_K$ -/
structure EnergyFactorGraph where
  kWindow       : Nat
  totalOddTiles : Nat
  sinkTiles     : Nat
  nodes         : List EnergyNode
  edges         : List EnergyEdge
  deriving Repr

private def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if x < y then x :: y :: ys
      else y :: insertSortedNat x ys

/-- Сборка Энергетического Фактор-Графа $\mathcal{E}_K$ для окна `K` -/
def buildEnergyFactorGraph (K : Nat) : EnergyFactorGraph :=
  let totalOdd := 2 ^ (K - 1)
  let mod2 := 2 ^ K
  let oddTiles := (List.range totalOdd).map (fun i =>
    let y := 2 * i + 1
    let (c, s) := evalWindow K y
    (y, c, s))
  let sinkCnt := (oddTiles.filter (fun (_, _, s) => (2 ^ K : Nat) > (3 ^ s : Nat))).length
  let stubborn := oddTiles.filter (fun (_, _, s) => !((2 ^ K : Nat) > (3 ^ s : Nat)))
  let levels := stubborn.foldl (fun acc (_, _, s) => insertSortedNat s acc) []
  let nodes := levels.map fun s =>
    let group := stubborn.filter (fun (_, _, s') => s' == s)
    {
      s := s
      tileCount := group.length
      sampleRes := (group.take 4).map (fun (y, _, _) => y)
    }
  let targetStates : List EnergyState := .sink :: levels.map EnergyState.level
  let edges := nodes.flatMap fun nd =>
    let group := stubborn.filter (fun (_, _, s') => s' == nd.s)
    -- Собираем все (y, c, s) и все m ∈ {0 .. 2^K - 1}
    let allBranches := group.flatMap fun (_, c, s) =>
      (List.range mod2).map fun m =>
        let yNext := c + (3 ^ s) * m
        let (_, sNext) := evalWindow K (yNext % mod2)
        let stNext := if (2 ^ K : Nat) > (3 ^ sNext : Nat) then EnergyState.sink else EnergyState.level sNext
        let contract2K : Bool := decide ((2 ^ (2 * K) : Nat) > (3 ^ (s + sNext) : Nat))
        (stNext, contract2K)
    targetStates.filterMap fun dst =>
      let matching := allBranches.filter (fun (st, _) => st == dst)
      if matching.isEmpty then none
      else
        let exc := (matching.filter (fun (_, c2k) => c2k)).length
        let tot := matching.length
        some {
          srcLevel := nd.s
          dstState := dst
          branchCount := tot
          excisedAt2K := exc
          surviving2K := tot - exc
        }
  {
    kWindow := K
    totalOddTiles := totalOdd
    sinkTiles := sinkCnt
    nodes := nodes
    edges := edges
  }

/-- Печать сводного паспорта Энергетического Фактор-Графа $\mathcal{E}_K$ -/
def printEnergyGraph (K : Nat) : IO Unit := do
  let g := buildEnergyFactorGraph K
  let mod2 := 2 ^ K
  let sinkPct := if g.totalOddTiles == 0 then 0 else (100 * g.sinkTiles) / g.totalOddTiles
  IO.println s!"════════════════════════════════════════════════════════════════════"
  IO.println s!" ЭНЕРГЕТИЧЕСКИЙ ФАКТОР-ГРАФ E_{K} (Гиперколлатц H_{K}, окно K = {K} бит)"
  IO.println s!"════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Всего нечётных плиток : {g.totalOddTiles} | Сток (сжатие 1-го порядка) = {g.sinkTiles} ({sinkPct}%)"
  IO.println s!"  • Возбуждённые уровни энергии ({g.nodes.length} узлов вместо {g.totalOddTiles - g.sinkTiles} плиток):"
  for nd in g.nodes do
    IO.println s!"      [Уровень E_{nd.s}] (рост 3^{nd.s} > 2^{K}): {nd.tileCount} плиток | примеры y: {nd.sampleRes}"
  IO.println s!"  • Матрица переходов между уровнями (из M_s · 2^{K} ветвей):"
  for e in g.edges do
    let dstLabel := match e.dstState with
      | .sink => "СТОК (S)"
      | .level s' => s!"Уровень E_{s'}"
    let pct := if e.branchCount == 0 then 0 else (100 * e.branchCount) / (mod2 * ((g.nodes.find? (·.s == e.srcLevel)).map (·.tileCount) |>.getD 1))
    IO.println s!"      E_{e.srcLevel} ──▶ {dstLabel} : {e.branchCount} ветвей ({pct}%) | отсечено на 2K: {e.excisedAt2K} | выжило: {e.surviving2K}"

def run : IO Unit := do
  printEnergyGraph 6
  printEnergyGraph 8
  printEnergyGraph 10

end CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
