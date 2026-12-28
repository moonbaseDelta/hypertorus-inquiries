import CollatzRemake.q00__HyperCollatz.f087t__ThreeAdicSkeleton

/-!
# Резонансный Фактор-Автомат Зоны Обитания $\mathfrak{R}_K$ (`q00__HyperCollatz.f088t__ResonantAutomaton`)

Гиперструктура высшего уровня, построенная на пересечении:
1. Ненильпотентного скелета $\mathcal{C}_2 \setminus \{\bar{1}\}$;
2. 3-адического фильтра замороженных вычетов $c(y) \bmod 9$;
3. Паспорта сопряжённости в группе $(\mathbb{Z}/2^K\mathbb{Z})^\times = \langle -1 \rangle \times \langle 3 \rangle$;
4. Фильтра многошаговой выживаемости (сохраняет только рёбра и узлы, удерживающие траекторию
   внутри скелета минимум на $L$ макро-шагов подряд).

Позволяет изолировать «скелет скелета» (2–4 узла при $K=8$) и конструировать экстремальные
краевые случаи (числа с максимальным временем удержания в зоне обитания).
-/

namespace CollatzRemake.q00__HyperCollatz.f088t__ResonantAutomaton

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

/-- Полный паспорт резонансного узла в зоне обитания -/
structure ResonantNode where
  yRes     : Nat   -- нечётный остаток mod 2^K
  sOdd     : Nat   -- энергетический уровень s (3^s > 2^K)
  isPlus   : Bool  -- знак смежного класса: true = +3^k, false = -3^k
  dlogK    : Nat   -- дискретный логарифм k в ⟨3⟩
  opOrder  : Nat   -- мультипликативный порядок оператора 3^s mod 2^K
  cMod9    : Nat   -- 3-адический инвариант выхода c(y) mod 9
  deriving Repr

/-- Вычисляет дискретный логарифм $y \equiv \pm 3^k \pmod{2^K}$ -/
private def dlogPow2 (K y : Nat) : Bool × Nat :=
  let mod2 := 2 ^ K
  let ord := 2 ^ (K - 2)
  let tgt := y % mod2
  let rec go (k p3 fuel : Nat) : Bool × Nat :=
    match fuel with
    | 0 => (true, 0)
    | f + 1 =>
        if p3 == tgt then (true, k)
        else if (mod2 - p3) % mod2 == tgt then (false, k)
        else go (k + 1) ((p3 * 3) % mod2) f
  go 0 1 (ord + 1)

/-- Восстанавливает непиковый скелет $\mathcal{C}_2 \setminus \{\bar{1}\}$ -/
private def getNonPeakSkeletonResidues (K : Nat) : List Nat :=
  let M := buildRealHyperMagma K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let rec loop (fuel : Nat) (curM : FiniteZeroMagma) (curSyms : List Nat) : List Nat :=
    match fuel with
    | 0 => curSyms
    | f + 1 =>
        let (nextM, keptIndices) := extractNonNilpotentCore curM 2
        if nextM.size == curM.size then curSyms
        else
          let nextSyms := keptIndices.map fun idx => curSyms.getD (idx - 1) 0
          loop f nextM nextSyms
  let allSkel := loop 20 M activeCols
  allSkel.filter (· != (2 ^ K - 1))

/-- Строит паспорт для каждого узла непикового скелета -/
def buildResonantNodes (K : Nat) : List ResonantNode :=
  let ordGroup := 2 ^ (K - 2)
  (getNonPeakSkeletonResidues K).map fun y =>
    let (c, s) := evalWindow K y
    let (sgn, k) := dlogPow2 K y
    { yRes := y
      sOdd := s
      isPlus := sgn
      dlogK := k
      opOrder := ordGroup / Nat.gcd s ordGroup
      cMod9 := c % 9 }

/-- Проверяет, выживает ли пара `(yU, yV)` в непиковом скелете минимум на `depth` гипершагов подряд -/
private def survivesMultiStep (K depth : Nat) (skelSet : List Nat) (yU yV : Nat) : Bool :=
  let mod2 := 2 ^ K
  let rec go (rem : Nat) (curVal : Nat) : Bool :=
    match rem with
    | 0 => true
    | f + 1 =>
        let nxt := hyperStep K curVal
        let z := nxt % mod2
        if skelSet.contains z then go f nxt
        else false
  go depth (yU + mod2 * yV)

/-- Строит и анализирует **Резонансный Индуцированный Граф $\mathfrak{R}_K$** (глубина выживания `depth`),
    выделяя «скелет скелета» и экстремальные краевые случаи -/
def inspectResonantAutomaton (K : Nat) (depth : Nat := 3) : IO Unit := do
  let nodes := buildResonantNodes K
  let skelSet := nodes.map (·.yRes)
  let mut deepEdges : List (ResonantNode × ResonantNode × Nat) := []
  for u in nodes do
    for v in nodes do
      if survivesMultiStep K depth skelSet u.yRes v.yRes then
        let outZ := (hyperStep K (u.yRes + (2 ^ K) * v.yRes)) % (2 ^ K)
        deepEdges := deepEdges ++ [(u, v, outZ)]
  -- Оставляем только те узлы, которые участвуют хотя бы в одном сверхживучем переходе глубины `depth`
  let activeInDeep := nodes.filter fun nd =>
    deepEdges.any (fun (u, v, _) => u.yRes == nd.yRes || v.yRes == nd.yRes)
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" РЕЗОНАНСНЫЙ ИНДУЦИРОВАННЫЙ ГРАФ R_{K} (фильтр выживания ≥ {depth} гипершагов)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Непиковый скелет C_2 \\ 1̄ : {nodes.length} узлов"
  IO.println s!"  • Сверхживучее ядро R_{K}      : {activeInDeep.length} узлов | {deepEdges.length} ребер глубины ≥ {depth}"
  for nd in activeInDeep do
    let sgn := if nd.isPlus then "+3^" else "-3^"
    IO.println s!"    [Узел {nd.yRes}] класс {sgn}{nd.dlogK} | s={nd.sOdd} (ord={nd.opOrder}) | c mod 9 = {nd.cMod9}"
  for (u, v, z) in deepEdges do
    let _ := if u.isPlus then "-" else "+" -- инверсия при отрицательном классе
    let sgnV := if v.isPlus then "+3^" else "-3^"
    IO.println s!"    └─▶ Ребро: {u.yRes} ({if u.isPlus then "+3^" else "-3^"}{u.dlogK}) ∘ {v.yRes} ({sgnV}{v.dlogK}) ──▶ {z}"

/-- Синтезатор краевых случаев (экстремалов): строит число с максимальным удержанием
    внутри резонансного графа $K = 8$ и проверяет его реальную траекторию -/
def synthesizeEdgeCaseK8 : IO Unit := do
  let K := 8
  let mod2 := 256
  let skelSet := getNonPeakSkeletonResidues K
  -- Жадный синтез 64-битного числа, пошагово выбирающего продолжение m ∈ {0..255} так,
  -- чтобы оставаться в непиковом скелете C_2 \ {255} максимально долго
  let rec buildExtremal (step curMask : Nat) : Nat :=
    match step with
    | 0 => curMask
    | f + 1 =>
        let curD := (8 - f) * K
        let (cCur, sCur) := evalWindow curD curMask
        let bestM := (List.range mod2).find? (fun m =>
          let z := (cCur + (3 ^ sCur) * m) % mod2
          skelSet.contains z) |>.getD 0
        buildExtremal f (curMask + (2 ^ curD) * bestM)
  let extremalN := buildExtremal 7 63 -- стартуем из ключевого узла 63 (-3^48)
  IO.println s!"\n=== СИНТЕЗ ЭКСТРЕМАЛЬНОГО КРАЕВОГО СЛУЧАЯ В ЗОНЕ ОБИТАНИЯ K = 8 ==="
  IO.println s!"  • Синтезированное число N_ext = {extremalN}"
  let mut cur := extremalN
  for j in List.range 12 do
    let rem := cur % mod2
    let inSkel := skelSet.contains rem
    IO.println s!"    [Прыжок #{j}] остаток mod 256 = {rem} ({if inSkel then "В ЗОНЕ ОБИТАНИЯ R_8" else "ВЫБРОС В СТОК"}) | значение = {cur}"
    cur := hyperStep K cur

/-- Универсальный синтезатор экстремальных краевых случаев для окна $K$:
    побайтово (пакетами по $K$ бит без пропусков: $K, 2K, 3K, \dots$) подбирает старшие разряды
    от стартового остатка `startSeed`, чтобы удерживать траекторию внутри непикового скелета
    $\mathcal{C}_2 \setminus \{\bar{1}\}$ максимально долго! -/
def synthesizeEdgeCase (K : Nat) (startSeed : Nat) (numPackages : Nat := 8) : IO Unit := do
  let mod2 := 2 ^ K
  let skelSet := getNonPeakSkeletonResidues K
  let rec buildExtremal (rem stepIdx curMask : Nat) : Nat :=
    match rem with
    | 0 => curMask
    | f + 1 =>
        let curD := stepIdx * K
        let (cCur, sCur) := evalWindow curD curMask
        let bestM := (List.range mod2).find? (fun m =>
          let z := (cCur + (3 ^ sCur) * m) % mod2
          skelSet.contains z) |>.getD 0
        buildExtremal f (stepIdx + 1) (curMask + (2 ^ curD) * bestM)
  let extremalN := buildExtremal (numPackages - 1) 1 startSeed
  IO.println s!"\n=== СИНТЕЗ ЭКСТРЕМАЛА В ЗОНЕ ОБИТАНИЯ K = {K} (старт = {startSeed}, настройка {numPackages} × {K} бит) ==="
  IO.println s!"  • Синтезированное число N_ext = {extremalN}"
  let mut cur := extremalN
  for j in List.range (numPackages + 4) do
    let rem := cur % mod2
    let inSkel := skelSet.contains rem
    let status := if inSkel then s!"В ЗОНЕ ОБИТАНИЯ R_{K}" else "ВЫБРОС В СТОК / РАДИКАЛ"
    IO.println s!"    [Прыжок #{if j < 10 then s!"0{j}" else s!"{j}"}] остаток mod {mod2} = {rem} ({status})"
    cur := hyperStep K cur

def run : IO Unit := do
  -- inspectResonantAutomaton 6 3
  -- inspectResonantAutomaton 7 3
  -- inspectResonantAutomaton 8 3
  -- inspectResonantAutomaton 9 3
  -- synthesizeEdgeCaseK8

  -- 1. Непрерывная 8-шаговая настройка для K = 8 (64 бита, старт с ключевого узла 63 = -3^48)
  synthesizeEdgeCase 8 63 8
  -- 2. Непрерывная 8-шаговая настройка для K = 9 (72 бита, старт с узла 367 = -3^84 из 4 ребер R_9)
  synthesizeEdgeCase 9 367 8
  synthesizeEdgeCase 10 367 8

end CollatzRemake.q00__HyperCollatz.f088t__ResonantAutomaton
