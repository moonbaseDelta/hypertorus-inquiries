import CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge

/-!
# Визуализация и структурные зонды Гиперколлатца $\mathcal{H}_K$ (`q00__HyperCollatz.f076e__Examples`)

Делает геометрию Гиперколлатца прозрачной в консоли:
1. `renderAsciiEnergyGraph`: ASCII-диаграмма конечного фактор-графа $\mathcal{E}_K$ (уровни $E_s$, петли и Сток).
2. `inspectExcitationRuns`: статистика максимальных непрерывных серий возбуждения без сброса в Сток.
3. `inspectStubbornLadder`: наглядная трассировка «сгорания» максимального возбуждения $N = 2^{40} - 1$.
4. `inspectHyperReverseTree`: развёртка первых слоёв обратного дерева гиперпрыжков от базового окна $[1, 2^K]$.
-/

namespace CollatzRemake.q00__HyperCollatz.f076e__Examples

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f074t__BinomialLaw
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge

/-- 1. Визуальная ASCII-схема конечного фактор-графа состояний $\mathcal{E}_K$ -/
def renderAsciiEnergyGraph (K : Nat) : IO Unit := do
  let g := buildEnergyFactorGraph K
  let mod2 := 2 ^ K
  let revNodes := g.nodes.reverse
  IO.println s!"\n╔══════════════════════════════════════════════════════════════════════════╗"
  IO.println s!"║  ВИЗУАЛЬНАЯ КАРТА ФАКТОР-ГРАФА E_{K} (Гиперколлатц H_{K}, шаг = {K} тактов)    ║"
  IO.println s!"╚══════════════════════════════════════════════════════════════════════════╝"
  IO.println s!"  [БАЗОВОЕ ОКНО: N ≤ {mod2}] ◀════ (финальное поглощение траекторий)"
  IO.println s!"           ▲"
  IO.println s!"           │  (строгое падение H_{K}(N) < N при N > порога сдвига)"
  IO.println s!"  ┌────────┴───────────────────────────────────────────────────────────────┐"
  IO.println s!"  │  СТОК (S) : {g.sinkTiles} / {g.totalOddTiles} нечётных плиток ({(100 * g.sinkTiles) / g.totalOddTiles}%) — ЗОНА СЖАТИЯ (2^{K} > 3^s)  │"
  IO.println s!"  └────────▲───────────────────────────────────────────────────────────────┘"
  IO.println s!"           │  (82%–85% всех ветвей с каждого верхнего уровня падают сюда!)"
  for nd in revNodes do
    let bVal := binom (K - 1) (nd.s - 1)
    let sinkEdge := g.edges.find? (fun e => e.srcLevel == nd.s && e.dstState == .sink)
    let loopEdge := g.edges.find? (fun e => e.srcLevel == nd.s && e.dstState == .level nd.s)
    let sinkCnt := sinkEdge.map (·.branchCount) |>.getD 0
    let exc2K := sinkEdge.map (·.excisedAt2K) |>.getD 0
    let loopCnt := loopEdge.map (·.branchCount) |>.getD 0
    let totOut := nd.tileCount * mod2
    IO.println s!"           │"
    IO.println s!"  ┌────────┴───────────────────────────────────────────────────────────────┐"
    IO.println s!"  │  УРОВЕНЬ E_{nd.s} : {nd.tileCount} плиток = C({K-1},{nd.s-1})={bVal} | рост 3^{nd.s} > 2^{K}              │"
    IO.println s!"  │    ├─▶ в СТОК (S): {sinkCnt}/{totOut} ветвей (отсечено над-плиток 2K: {exc2K})     │"
    IO.println s!"  │    └─▶ ПЕТЛЯ E_{nd.s} → E_{nd.s}: {loopCnt}/{totOut} ветвей                              │"
    IO.println s!"  └────────────────────────────────────────────────────────────────────────┘"

/-- Считает максимальную серию последовательных шагов в возбуждённой зоне (без захода в Сток)
    и общее число гипершагов до попадания в базовое окно `N ≤ 2^K` -/
private def traceExcitationStats (K N : Nat) (fuel : Nat := 500) : Nat × Nat :=
  let mod2 := 2 ^ K
  let rec go (rem step cur curStreak maxStreak : Nat) : Nat × Nat :=
    match rem with
    | 0 => (step, maxStreak)
    | f + 1 =>
        if cur ≤ mod2 then
          (step, maxStreak)
        else
          let isExcited := match tileEnergy K cur with
            | .sink => false
            | .level _ => true
          let nextStreak := if isExcited then curStreak + 1 else 0
          let nextMax := if nextStreak > maxStreak then nextStreak else maxStreak
          go f (step + 1) (hyperStep K cur) nextStreak nextMax
  go fuel 0 N 0 0

/-- 2. Зонд серий возбуждения: как долго траектория способна держаться вне Стока -/
def inspectExcitationRuns (K : Nat) : IO Unit := do
  IO.println s!"\n=== 2. ЗОНД СЕРИЙ ВОЗБУЖДЕНИЯ В ГИПЕРКОЛЛАТЦЕ H_{K} (на 5000 нечётных чисел) ==="
  let mut globalMaxStreak : Nat := 0
  let mut globalMaxStreakN : Nat := 0
  let mut globalMaxSteps : Nat := 0
  let mut globalMaxStepsN : Nat := 0
  let mut streakHist : List (Nat × Nat) := [(0,0), (1,0), (2,0), (3,0), (4,0), (5,0)]
  for i in List.range 5000 do
    let n := 2 * i + 3
    let (steps, maxSt) := traceExcitationStats K n
    if maxSt > globalMaxStreak then
      globalMaxStreak := maxSt
      globalMaxStreakN := n
    if steps > globalMaxSteps then
      globalMaxSteps := steps
      globalMaxStepsN := n
    streakHist := streakHist.map fun (k, c) =>
      if k == maxSt || (k == 5 && maxSt ≥ 5) then (k, c + 1) else (k, c)
  IO.println s!"  • Макс. длина непрерывной серии вне Стока : {globalMaxStreak} гипершагов (при N = {globalMaxStreakN})"
  IO.println s!"  • Макс. время до попадания в окно ≤ {2^K}  : {globalMaxSteps} гипершагов (при N = {globalMaxStepsN})"
  IO.println s!"  • Распределение чисел по макс. длине серии возбуждения (0 .. ≥5 гипершагов):"
  for (k, c) in streakHist do
    let lbl := if k == 5 then "≥ 5" else s!"  {k}"
    IO.println s!"      серия {lbl} гипершагов : {c} чисел ({(100 * c) / 5000}%)"

/-- 3. Лестница сгорания максимального возбуждения N = 2^40 - 1 в H_8 -/
def inspectStubbornLadder : IO Unit := do
  let K := 8
  let mod2 := 2 ^ K
  let startN := 2 ^ 40 - 1
  IO.println s!"\n=== 3. ЛЕСТНИЦА СГОРАНИЯ МАКСИМАЛЬНОГО ВОЗБУЖДЕНИЯ N = 2^40 - 1 В H_{K} ==="
  let rec go (rem step cur : Nat) : IO Unit := do
    match rem with
    | 0 => IO.println s!"  [Лимит шагов] N = {cur}"
    | f + 1 =>
        if cur ≤ mod2 then
          IO.println s!"  [Гипершаг {step}] N = {cur} (остаток y = {cur % mod2}) ──▶ ФИНИШ В БАЗОВОМ ОКНЕ!"
        else
          let y := cur % mod2
          let m := cur / mod2
          let (_, s) := evalWindow K y
          let st := match tileEnergy K cur with
            | .sink => "СТОК (S)"
            | .level _ => s!"Уровень E_{s}"
          let nxt := hyperStep K cur
          let dir := if nxt < cur then "▼ ПАДЕНИЕ" else "▲ РОСТ"
          IO.println s!"  [Гипершаг {step}] {st} | y={y}, m={m} ──{dir}──▶ {nxt}"
          go f (step + 1) nxt
  go 20 0 startN


/-- 4. Обратное дерево гиперпрыжков: какие числа за 1 и 2 гиперпрыжка H_6 попадают в [1 .. 64] -/
def inspectHyperReverseTree : IO Unit := do
  let K := 6
  let mod2 := 2 ^ K
  IO.println s!"\n=== 4. ОБРАТНОЕ ДЕРЕВО ГИПЕРПРЫЖКОВ H_{K} (глубина 1 и 2 от базового окна [1 .. {mod2}]) ==="
  let mut depth1 : List Nat := []
  let mut depth2 : List Nat := []
  for i in List.range 500 do
    let n := 2 * i + 65
    let h1 := hyperStep K n
    if h1 ≤ mod2 then
      if depth1.length < 10 then depth1 := depth1 ++ [n]
    else
      let h2 := hyperStep K h1
      if h2 ≤ mod2 then
        if depth2.length < 10 then depth2 := depth2 ++ [n]
  IO.println s!"  • Слой глубины 1 (H_6(N) ≤ 64 за 1 прыжок)  : {depth1} ..."
  IO.println s!"  • Слой глубины 2 (H_6^2(N) ≤ 64 за 2 прыжка): {depth2} ..."

def run : IO Unit := do
  renderAsciiEnergyGraph 8
  inspectExcitationRuns 8
  inspectStubbornLadder
  inspectHyperReverseTree

end CollatzRemake.q00__HyperCollatz.f076e__Examples
