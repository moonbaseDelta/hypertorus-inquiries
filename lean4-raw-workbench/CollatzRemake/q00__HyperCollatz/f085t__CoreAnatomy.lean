import CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

/-!
# Анатомия Предельного Ненильпотентного Скелета $\mathcal{C}_r$ (`q00__HyperCollatz.f085t__CoreAnatomy`)

Исследует внутреннюю топологию выжившего скелета магмы после каскадного отсечения радикала:
1. **Тест на ацикличность (DAG-свойство) непикового ядра $\mathcal{C}_r \setminus \{\bar{1}\}$:**
   проверяет, остаются ли в скелете замкнутые циклы после удаления единственного пикового
   резонанса $\bar{1} = 2^K - 1$ (закрытого теоремой `TopLevelBurnout`), и вычисляет
   максимальную длину пути $L_{\max}$ в непиковом скелете.
2. **Вторичные конгруэнции внутри ядра:**
   находит пары выживших узлов скелета, которые становятся идентичными по строкам или
   столбцам **после** вычёркивания радикала.
3. **Энергетический срез скелета:**
   показывает, из каких уровней $E_s$ состоят выжившие вершины предельного скелета.
-/

namespace CollatzRemake.q00__HyperCollatz.f085t__CoreAnatomy

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

/-- Проверяет, является ли матрица перехода скелета на индексах `1 .. dim - 1` (исключая пик `peakIdx`)
    ациклической (DAG), и возвращает `(isDAG, maxPathLen)` -/
private def analyzeNonPeakDAG (skel : FiniteZeroMagma) (peakIdx : Nat) : Bool × Nat :=
  let dim := skel.size
  let nodes := ((List.range (dim - 1)).map (· + 1)).filter (· != peakIdx)
  -- Для каждого узла `u ∈ nodes` собираем множество всех достижимых узлов `v ∈ nodes` за 1 шаг `u ∘ y = v`
  let adj (u : Nat) : List Nat :=
    nodes.filterMap fun y =>
      let v := skel.op u y
      if v != 0 && v != peakIdx then some v else none
  -- Поиск максимальной длины пути от `u` (с детектором цикла через список посещённых `visited`)
  let rec dfs (fuel u : Nat) (visited : List Nat) : Option Nat :=
    match fuel with
    | 0 => some 0
    | f + 1 =>
        if visited.contains u then
          none -- Обнаружен цикл в непиковом скелете!
        else
          let nexts := adj u
          let vis' := u :: visited
          nexts.foldl (fun acc v =>
            match acc, dfs f v vis' with
            | none, _ => none
            | _, none => none
            | some best, some len => some (max best (len + 1))) (some 0)
  nodes.foldl (fun (ok, maxLen) u =>
    if !ok then (false, 0)
    else
      match dfs (dim + 2) u [] with
      | none => (false, 0)
      | some l => (true, max maxLen l)) (true, 0)

/-- Считает вторичные левые конгруэнции (идентичные строки) внутри уже сжатого скелета -/
private def countSecondaryRowClasses (skel : FiniteZeroMagma) : Nat :=
  if skel.size ≤ 1 then 0
  else
    let elems := (List.range (skel.size - 1)).map (· + 1)
    let sameRow (a b : Nat) : Bool :=
      (List.range skel.size).all fun z => skel.op a z == skel.op b z
    let rec group (fuel : Nat) (rem : List Nat) (acc : Nat) : Nat :=
      match fuel, rem with

      | 0, _ | _, [] => acc
      | f + 1, x :: xs =>
          let (_, rest) := xs.partition (sameRow x)
          group f rest (acc + 1)
    group (elems.length + 1) elems 0

/-- Полный диагностический разбор предельного скелета для окна $K$ -/
def inspectCoreAnatomy (K : Nat) (r : Nat := 2) : IO Unit := do
  let M := buildRealHyperMagma K
  let (skel, _) := pruneRadicalFixpoint M r
  let skelDim := skel.size - 1
  -- Пиковый элемент y = 2^K - 1 всегда имеет максимальный индекс `skelDim` в отсортированном списке
  let peakIdx := skelDim
  let (isDag, maxPath) := analyzeNonPeakDAG skel peakIdx
  let secRows := countSecondaryRowClasses skel
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" АНАТОМИЯ ПРЕДЕЛЬНОГО СКЕЛЕТА C_{r} (окно K = {K}, размер скелета = {skelDim} узлов)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Непиковый скелет C_{r} \\ \{1̄} ({if skelDim > 0 then skelDim - 1 else 0} узлов): {if isDag then s!"ЧИСТЫЙ DAG (ацикличен!), макс. путь L_max = {maxPath}" else "СОДЕРЖИТ ЦИКЛЫ (не DAG)"}"
  IO.println s!"  • Вторичная склейка строк внутри скелета : {skelDim} узлов ──▶ {secRows} уникальных строк"

/-- Ищет все простые циклы длины `p ≤ maxLen` в непиковом скелете `skel` (исключая пик `peakIdx`)
    и возвращает список `(длина p, список исходных плиток y, произведение 3^S > 2^{pK})` -/
private def findSimpleCycles (skel : FiniteZeroMagma) (coreSyms : List Nat) (K maxLen : Nat) :
    List (Nat × List Nat × Bool) :=
  let dim := skel.size
  let peakIdx := dim - 1
  let nodes := ((List.range (dim - 1)).map (· + 1)).filter (· != peakIdx)
  let adj (u : Nat) : List Nat :=
    nodes.filterMap fun y =>
      let v := skel.op u y
      if v != 0 && v != peakIdx then some v else none
  let rec dfs (rem : Nat) (start cur : Nat) (path : List Nat) : List (List Nat) :=
    match rem with
    | 0 => []
    | f + 1 =>
        let nexts := adj cur
        let found := if nexts.contains start then [path] else []
        let deeper := nexts.flatMap fun v =>
          if v > start && !path.contains v then
            dfs f start v (path ++ [v])
          else
            []
        found ++ deeper
  let rawCycles := nodes.flatMap fun s => dfs maxLen s s [s]
  rawCycles.map fun cyc =>
    let p := cyc.length
    let origTiles := cyc.map fun idx => coreSyms.getD (idx - 1) 0
    let sumS := origTiles.foldl (fun acc y => acc + (evalWindow K y).2) 0
    let isSupercritical := (3 ^ sumS : Nat) > (2 ^ (p * K) : Nat)
    (p, origTiles, isSupercritical)

/-- Точное восстановление нечётных остатков $y < 2^K$ для узлов предельного скелета после всех раундов -/
private def getExactSkeletonResidues (K : Nat) (r : Nat := 2) : FiniteZeroMagma × List Nat :=
  let M := buildRealHyperMagma K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let rec loop (fuel : Nat) (curM : FiniteZeroMagma) (curSyms : List Nat) : FiniteZeroMagma × List Nat :=
    match fuel with
    | 0 => (curM, curSyms)
    | f + 1 =>
        let (nextM, keptIndices) := extractNonNilpotentCore curM r
        if nextM.size == curM.size then (curM, curSyms)
        else
          let nextSyms := keptIndices.map fun idx => curSyms.getD (idx - 1) 0
          loop f nextM nextSyms
  loop 20 M activeCols

/-- Печатает классификацию элементарных циклов в непиковом скелете для окна $K$ -/
def inspectSkeletonCycles (K : Nat) (maxCycleLen : Nat := 8) : IO Unit := do
  let (skel, coreSyms) := getExactSkeletonResidues K 2
  let cycles := findSimpleCycles skel coreSyms K maxCycleLen
  let superCnt := (cycles.filter (fun (_, _, isSup) => isSup)).length
  let subCnt := cycles.length - superCnt
  IO.println s!"  • Циклы непикового скелета K = {K} (длина p ≤ {maxCycleLen}): всего {cycles.length} (надкритических 3^S > 2^(pK): {superCnt}, субкритических: {subCnt})"
  for (p, tiles, isSup) in cycles.take 6 do
    let sList := tiles.map fun y => (evalWindow K y).2
    IO.println s!"      └─▶ p = {p} | плитки y = {tiles} | уровни s = {sList} | режим = {if isSup then "НАДКРИТИЧЕСКИЙ (рост)" else "субкритический (сжатие)"}"


def run : IO Unit := do
  -- for k in [4, 5, 6, 7, 8, 9, 10] do
  --   inspectCoreAnatomy k 2
  -- for k in [4, 5, 6, 7, 8, 9, 10] do
  --   inspectCoreAnatomy k 4

for k in [4, 5, 6, 7, 8] do
   inspectSkeletonCycles k

end CollatzRemake.q00__HyperCollatz.f085t__CoreAnatomy
