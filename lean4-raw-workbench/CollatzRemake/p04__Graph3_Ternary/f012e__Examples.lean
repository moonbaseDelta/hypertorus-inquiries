import CollatzRemake.p04__Graph3_Ternary.f010d__Defs

namespace CollatzRemake.p04__Graph3_Ternary.f012e__Examples

open CollatzRemake.p00__Core
open CollatzRemake.p04__Graph3_Ternary

/-- Визуализация тернарного дерева на `maxDepth` уровней от корня `1` -/
partial def renderTernaryTree (st : TernaryState) (maxDepth : Nat)
    (prefixStr : String := "") (edgeLbl : String := "ROOT") : String :=
  let oddVal := 2 * st.m - 1
  let line := s!"{prefixStr}{edgeLbl}── [{st.m}] (нечётное {oddVal})\n"
  if maxDepth == 0 then line
  else
    let kids := ternaryChildren st
    let rec renderKids : List (TernaryEdge × TernaryState) → String
      | [] => ""
      | [(e, ch)] =>
          let tag := match e with
            | .leftBlack => "L-black"
            | .centerRed => "C-red"
            | .rightBlue => "R-blue"
          renderTernaryTree ch (maxDepth - 1) (prefixStr ++ "    ") ("└─" ++ tag)
      | (e, ch) :: rest =>
          let tag := match e with
            | .leftBlack => "L-black"
            | .centerRed => "C-red"
            | .rightBlue => "R-blue"
          renderTernaryTree ch (maxDepth - 1) (prefixStr ++ "│   ") ("├─" ++ tag) ++ renderKids rest
    line ++ renderKids kids


-- ============================================================================
-- Анализатор тайлов, L-примитивов и макро-фрагментов (для перехода к Graph4)
-- ============================================================================

-- ============================================================================
-- Канонический анализатор тайлов (4 типа рёбер и группировка как в заметках)
-- ============================================================================

/-- Тип источника веера для чёрного ребра:
    * `0` — веер вырос из основания `m % 3 = 0` (формула `(8m-3)/3` + `4x-1`)
    * `1` — веер вырос из основания `m % 3 = 1` (формула `(4m-1)/3` + `4x-1`, включая корень `1`) -/
def fmtCanonicalEdge (eOpt : Option TernaryEdge) (fanSourceMod3 : Nat) : String :=
  match eOpt with
  | none            => "ROOT"
  | some .rightBlue => "Blue"
  | some .centerRed => "Red"
  | some .leftBlack => s!"Black(src={fanSourceMod3})"

/-- Полная сигнатура тайла: например `Red/0` или `Black(src=1)/2` -/
def fmtCanonicalTile (st : TernaryState) (fanSourceMod3 : Nat) (splitBlack : Bool) : String :=
  let edgeStr := match st.createdBy with
    | none            => "ROOT"
    | some .rightBlue => "Blue"
    | some .centerRed => "Red"
    | some .leftBlack => if splitBlack then s!"Black(src={fanSourceMod3})" else "Black"
  s!"{edgeStr}/{st.m % 3}"

/-- Вычисление `fanSourceMod3` для следующего шага -/
def nextFanSource (parentM : Nat) (edge : TernaryEdge) (curSource : Nat) : Nat :=
  match edge with
  | .leftBlack => curSource          -- продолжаем тот же веер
  | _          => parentM % 3        -- Red и Blue открывают новый веер от parentM

/-- 1. Визуализация дерева от произвольной вершины с 4 каноническими рёбрами -/
partial def renderCanonicalTree (st : TernaryState) (maxDepth : Nat)
    (fanSource : Nat := 1) (prefixStr : String := "") (branchLbl : String := "START") : String :=
  let oddVal := 2 * st.m - 1
  let tile := fmtCanonicalTile st fanSource true
  let line := s!"{prefixStr}{branchLbl}── [{st.m}] (нечёт. {oddVal})  ⟨{tile}⟩\n"
  if maxDepth == 0 then line
  else
    let kids := ternaryChildren st
    let rec renderKids : List (TernaryEdge × TernaryState) → String
      | [] => ""
      | [(e, ch)] =>
          let nxtSrc := nextFanSource st.m e fanSource
          let tag := match e with
            | .leftBlack => s!"L-black(src={nxtSrc})"
            | .centerRed => "C-red"
            | .rightBlue => "R-blue"
          renderCanonicalTree ch (maxDepth - 1) nxtSrc (prefixStr ++ "    ") ("└─" ++ tag)
      | (e, ch) :: rest =>
          let nxtSrc := nextFanSource st.m e fanSource
          let tag := match e with
            | .leftBlack => s!"L-black(src={nxtSrc})"
            | .centerRed => "C-red"
            | .rightBlue => "R-blue"
          renderCanonicalTree ch (maxDepth - 1) nxtSrc (prefixStr ++ "│   ") ("├─" ++ tag) ++ renderKids rest
    line ++ renderKids kids

/-- 2. Сбор канонического словаря правил в формате заметок:
       `Тайл -> [Вариант1 (N раз) | Вариант2 (M раз) | ...]` -/
partial def collectGroupedRules (start : TernaryState) (scanDepth : Nat)
    (horizon : Nat) (splitBlack : Bool) : List (String × List (String × Nat)) :=
  let rec insertRule (head rhs : String) : List (String × List (String × Nat)) → List (String × List (String × Nat))
    | [] => [(head, [(rhs, 1)])]
    | (h, variants) :: rest =>
        if h == head then
          let rec addVar : List (String × Nat) → List (String × Nat)
            | [] => [(rhs, 1)]
            | (v, c) :: vs => if v == rhs then (v, c + 1) :: vs else (v, c) :: addVar vs
          (h, addVar variants) :: rest
        else
          (h, variants) :: insertRule head rhs rest

  let rec buildRhs (st : TernaryState) (h : Nat) (src : Nat) : String :=
    let curTile := fmtCanonicalTile st src splitBlack
    if h == 0 then curTile
    else
      let kids := ternaryChildren st
      if kids.isEmpty then "Ø"
      else
        let parts := kids.map fun (e, ch) =>
          let nxtSrc := nextFanSource st.m e src
          if h == 1 then fmtCanonicalTile ch nxtSrc splitBlack
          else s!"{fmtCanonicalTile ch nxtSrc splitBlack} -> ({buildRhs ch (h - 1) nxtSrc})"
        String.intercalate ", " parts

  let rec walk (st : TernaryState) (d : Nat) (src : Nat)
      (acc : List (String × List (String × Nat))) : List (String × List (String × Nat)) :=
    let head := fmtCanonicalTile st src splitBlack
    let rhs := buildRhs st horizon src
    let acc' := insertRule head rhs acc
    if d == 0 then acc'
    else
      (ternaryChildren st).foldl (fun curAcc (e, ch) =>
        walk ch (d - 1) (nextFanSource st.m e src) curAcc
      ) acc'

  let raw := walk start scanDepth (start.m % 3) []
  raw.mergeSort (fun a b => a.1 < b.1)

/-- Печать сгруппированной таблицы правил -/
def printGroupedRules (rules : List (String × List (String × Nat))) : IO Unit := do
  for (head, variants) in rules do
    let varsStr := variants.map (fun (v, c) => s!"[{v}] ({c}x)")
    IO.println s!"  {head}  ==>  {String.intercalate "  |  " varsStr}"

-- ============================================================================
-- Компактные 2-шаговые склейки и динамика слоёв при углублении
-- ============================================================================

/-- Компактная запись 2-шагового макро-тайла для одного узла:
    формат: `Сын1{Внуки1} + Сын2{Внуки2} ...` -/
def compact2StepRhs (st : TernaryState) (src : Nat) : String :=
  let kids := ternaryChildren st
  if kids.isEmpty then "Ø"
  else
    let blocks := kids.map fun (e1, ch1) =>
      let src1 := nextFanSource st.m e1 src
      let lbl1 := fmtCanonicalTile ch1 src1 true
      let gkids := ternaryChildren ch1
      if gkids.isEmpty then s!"{lbl1}[Ø]"
      else
        let glbls := gkids.map fun (e2, ch2) =>
          let src2 := nextFanSource ch1.m e2 src1
          fmtCanonicalTile ch2 src2 true
        s!"{lbl1}[{String.intercalate "," glbls}]"
    String.intercalate " + " blocks

/-- Печать компактных 2-шаговых склеек с фильтрацией по конкретному головному тайлу -/
partial def printFiltered2Step (start : TernaryState) (scanDepth : Nat) (targetHead : String) : IO Unit := do
  let rec insertVar (rhs : String) : List (String × Nat) → List (String × Nat)
    | [] => [(rhs, 1)]
    | (v, c) :: vs => if v == rhs then (v, c + 1) :: vs else (v, c) :: insertVar rhs vs

  let rec walk (st : TernaryState) (d : Nat) (src : Nat) (acc : List (String × Nat)) : List (String × Nat) :=
    let head := fmtCanonicalTile st src true
    let acc' := if head == targetHead then insertVar (compact2StepRhs st src) acc else acc
    if d == 0 then acc'
    else
      (ternaryChildren st).foldl (fun curAcc (e, ch) =>
        walk ch (d - 1) (nextFanSource st.m e src) curAcc
      ) acc'

  let vars := walk start scanDepth (start.m % 3) []
  IO.println s!"Макро-тайл {targetHead} (2 шага):"
  for (v, c) in vars do
    IO.println s!"  [{c}x]  {v}"

/-- Динамика распределения 12 состояний при углублении (по слоям 0..maxDepth) -/
def printDepthDynamics (maxDepth : Nat) : IO Unit := do
  let root := { m := 1, createdBy := none }
  let rec loop (d : Nat) (layer : List (TernaryState × Nat)) : IO Unit := do
    -- Считаем долю Black, Red, Blue и тупиков на текущем слое
    let total := layer.length
    let nBlack0 := layer.filter (fun (s, src) => s.createdBy == some .leftBlack && src == 0) |>.length
    let nBlack1 := layer.filter (fun (s, src) => s.createdBy == some .leftBlack && src == 1) |>.length
    let nRed    := layer.filter (fun (s, _) => s.createdBy == some .centerRed) |>.length
    let nBlue   := layer.filter (fun (s, _) => s.createdBy == some .rightBlue) |>.length
    let nDead   := layer.filter (fun (s, _) => (ternaryChildren s).isEmpty) |>.length
    IO.println s!"Слой {d} (всего {total}): Black0={nBlack0}, Black1={nBlack1}, Red={nRed}, Blue={nBlue} | тупиков={nDead}"
    if d < maxDepth then
      let nextLayer := layer.flatMap fun (st, src) =>
        (ternaryChildren st).map fun (e, ch) => (ch, nextFanSource st.m e src)
      loop (d + 1) nextLayer
  loop 0 [(root, 1)]


-- ============================================================================
-- Универсальный n-шаговый сканер макро-тайлов (horizon = 1, 2, 3, ...)
-- ============================================================================

/-- Рекурсивная компактная запись `h`-шагового макро-тайла:
    при `h = 0` -> `Тайл`
    при `h ≥ 1` -> `Тайл[Ветка1, Ветка2, ...]` (или `Тайл[Ø]`) -/
def compactNStepRhs (st : TernaryState) (src : Nat) : Nat → String
  | 0 => fmtCanonicalTile st src true
  | h + 1 =>
      let head := fmtCanonicalTile st src true
      let kids := ternaryChildren st
      if kids.isEmpty then s!"{head}[Ø]"
      else
        let parts := kids.map fun (e, ch) =>
          let nxtSrc := nextFanSource st.m e src
          compactNStepRhs ch nxtSrc h
        s!"{head}[{String.intercalate "," parts}]"

/-- Сбор всех уникальных `h`-шаговых макро-тайлов для заданного стартового типа `targetHead` -/
partial def collectNStepMacros (start : TernaryState) (scanDepth : Nat)
    (horizon : Nat) (targetHead : String) : List (String × Nat) :=
  let rec insertVar (rhs : String) : List (String × Nat) → List (String × Nat)
    | [] => [(rhs, 1)]
    | (v, c) :: vs => if v == rhs then (v, c + 1) :: vs else (v, c) :: insertVar rhs vs

  let rec walk (st : TernaryState) (d : Nat) (src : Nat) (acc : List (String × Nat)) : List (String × Nat) :=
    let head := fmtCanonicalTile st src true
    let acc' :=
      if head == targetHead then
        -- Берём только «внутренность» после первого заголовка, чтобы не дублировать `targetHead`
        let kids := ternaryChildren st
        let body :=
          if kids.isEmpty then "Ø"
          else
            let parts := kids.map fun (e, ch) =>
              let nxtSrc := nextFanSource st.m e src
              compactNStepRhs ch nxtSrc (horizon - 1)
            String.intercalate " + " parts
        insertVar body acc
      else acc
    if d == 0 then acc'
    else
      (ternaryChildren st).foldl (fun curAcc (e, ch) =>
        walk ch (d - 1) (nextFanSource st.m e src) curAcc
      ) acc'

  let raw := walk start scanDepth (start.m % 3) []
  raw.mergeSort (fun a b => a.2 > b.2) -- сортируем по убыванию частоты

/-- Печать сводки по `h`-шаговым склейкам (показывает топ вариантов и общее число уникальных шаблонов) -/
def printNStepSummary (scanDepth : Nat) (horizon : Nat) (targets : List String) (topK : Nat := 10) : IO Unit := do
  IO.println s!"--- Горизонт склейки h = {horizon} (скан глубины {scanDepth}) ---"
  for t in targets do
    let vars := collectNStepMacros { m := 1, createdBy := none } scanDepth horizon t
    IO.println s!"Тайл {t}: всего уникальных {horizon}-шаговых макро-блоков = {vars.length}"
    for (v, c) in vars.take topK do
      IO.println s!"    [{c}x]  {v}"
    if vars.length > topK then
      IO.println s!"    ... (ещё {vars.length - topK} вариантов)"


def run : IO Unit := do
  -- IO.println "=== 1. Тернарное дерево исключительно нечётных чисел (глубина 4 от корня) ==="
  -- IO.println (renderTernaryTree { m := 1, createdBy := none } 6)

  -- IO.println "=== 2. Проверка числа 12345 (сверка со списком из финала статьи) ==="
  -- let raw12345 := climbTernaryToRoot 100 6173
  -- IO.println s!"Сырой подъём (с left-black): {raw12345.map Prod.snd}"
  -- IO.println s!"Канонические нечётные числа: {canonicalOddNumbers 100 12345}"

  -- IO.println "\n=== 3. Проверка числа 27 (классический длинный пробег) ==="
  -- IO.println s!"Канонические нечётные для 27: {canonicalOddNumbers 200 27}"

  --- PATTERNS AND COLORS
  IO.println "\n=== 4. Размеченное дерево с 4 каноническими рёбрами (глубина 4 от) ==="
  IO.println (renderCanonicalTree { m := 1, createdBy := none } 4)

  IO.println "=== 5. Каноническая таблица примитивов (9 состояний, обход на глубину 18) ==="
  printGroupedRules (collectGroupedRules { m := 1, createdBy := none } 18 1 false)

  IO.println "\n=== 6. Каноническая таблица с разделением Black(src=0) и Black(src=1) (глубина 18) ==="
  printGroupedRules (collectGroupedRules { m := 1, createdBy := none } 18 1 true)

  IO.println "\n=== 7. Укрупнённые 2-шаговые склейки (макро-тайлы глубины 2, обход на 6) ==="
  printGroupedRules (collectGroupedRules { m := 1, createdBy := none } 18 2 false)

  -- IO.println "\n=== 7. Укрупнённые 2-шаговые склейки (макро-тайлы глубины 2, обход на 18) ==="
  -- printGroupedRules (collectGroupedRules { m := 1, createdBy := none } 18 2 true)
  -- IO.println "\n=== 7. Укрупнённые 2-шаговые склейки (макро-тайлы глубины 3, обход на 6) ==="
  -- printGroupedRules (collectGroupedRules { m := 1, createdBy := none } 6 3 true)
  -- IO.println "\n=== 7. Укрупнённые 2-шаговые склейки (макро-тайлы глубины 4, обход на 6) ==="
  -- printGroupedRules (collectGroupedRules { m := 1, createdBy := none } 6 4 true)


  IO.println "\n=== 7. Компактные 2-шаговые склейки для ключевых тайлов (глубина скана 14) ==="
  for target in ["Blue/0", "Blue/1", "Black(src=0)/1", "Black(src=1)/1", "Red/1"] do
    printFiltered2Step { m := 1, createdBy := none } 14 target

  IO.println "\n=== 8. Динамика 12-состояний мозаики при углублении (слои 0..18) ==="
  printDepthDynamics 18

  IO.println "\n=== 9. Трёхшаговые макро-тайлы (horizon = 3, топ-8 вариантов) ==="
  printNStepSummary 15 3 ["Blue/1", "Black(src=1)/1", "Black(src=0)/1"] 8

  IO.println "\n=== 10. Рост числа уникальных макро-тайлов при углублении h = 1..4 ==="
  for h in [5,6,7,8] do
    printNStepSummary 15 h ["Blue/1", "Blue/0", "Black(src=1)/1", "Black(src=0)/1", "Red/1"] 0
end CollatzRemake.p04__Graph3_Ternary.f012e__Examples
