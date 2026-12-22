import CollatzRemake.p04__Graph3_Ternary.f010d__Defs
import CollatzRemake.p05__Graph3_Mosaic.f015d__Defs
import CollatzRemake.p05__Graph3_Mosaic.f017t__Theorems

/-!
# Мост: Резолвер макро-тайлов по модулю $8 \cdot 3^{h+1}$ (`p02__Bridges.MosaicResolver`)

Реализует прямой переход от произвольного натурального числа к его
локальной геометрии в мозаике `Graph3_Mosaic`:
1. Определение цвета, источника веера и полного `h`-шагового макро-тайла
   исключительно по остатку $m \bmod (8 \cdot 3^{h+1})$.
2. Поиск родственных вершин (узлов с изоморфным поддеревом глубины `h`).
3. Вычисление корня локального поддерева глубины `h` и локального адреса внутри него.
-/

namespace CollatzRemake.p02__Bridges.f014d__MosaicResolver

open CollatzRemake.p04__Graph3_Ternary
open CollatzRemake.p05__Graph3_Mosaic

/-- Модуль фактор-алгебры для горизонта `h`: $M(h) = 8 \cdot 3^{h+1}$ -/
def mosaicModulus (h : Nat) : Nat :=
  8 * (3 ^ (h + 1))

/-- Восстановление состояния `TernaryState` и источника `FanSource`
    из чистого основания `m ≥ 1` без знания истории траектории (по `mod 8` и `mod 3`). -/
def inferMosaicState (m : Nat) : Option (TernaryState × FanSource) :=
  if m < 1 then none
  else if m == 1 then
    some ({ m := 1, createdBy := none }, .src1)
  else if m % 2 == 0 then
    -- Синее ребро: m = 2 * p / 3, где p % 3 = 0 -> источник src0
    some ({ m := m, createdBy := some .rightBlue }, .src0)
  else if m % 4 == 3 then
    -- Чёрное ребро: m = 4 * p - 1; источник определяется остатком родителя p % 3
    let p := (m + 1) / 4
    let src := if p % 3 == 0 then FanSource.src0 else FanSource.src1
    some ({ m := m, createdBy := some .leftBlack }, src)
  else if m % 8 == 7 then
    -- Красное ребро из ветки mod 3 = 0 -> src0
    some ({ m := m, createdBy := some .centerRed }, .src0)
  else
    -- Красное ребро из ветки mod 3 = 1 (m % 8 ∈ {1, 5}) -> src1
    some ({ m := m, createdBy := some .centerRed }, .src1)

/-- Паспорт числа в разметке `8 * 3^(h+1)` -/
structure NumberMosaicPassport where
  oddNumber  : Nat
  baseM      : Nat
  horizon    : Nat
  modulus    : Nat
  residue    : Nat
  tile       : TileType
  macroTree  : MacroTile
  deriving Repr

/-- Сопоставление нечётному числу `oddN` его полного паспорта и макро-тайла глубины `h` -/
def resolveOddNumber (oddN : Nat) (h : Nat) : Option NumberMosaicPassport :=
  let m := (oddN + 1) / 2
  match inferMosaicState m with
  | none => none
  | some (st, src) =>
      let modH := mosaicModulus h
      some {
        oddNumber := oddN,
        baseM     := m,
        horizon   := h,
        modulus   := modH,
        residue   := m % modH,
        tile      := tileOf st src,
        macroTree := extractMacro st src h
      }

/-- Поиск всех родственных оснований `m' ∈ [1..searchLimit]`, которые лежат в том же
    классе вычетов по модулю `8 * 3^(h+1)` и имеют тождественный `h`-шаговый макро-тайл. -/
def findSiblingBases (m : Nat) (h : Nat) (searchLimit : Nat) : List Nat :=
  let modH := mosaicModulus h
  let targetRem := m % modH
  (List.range searchLimit).filterMap fun i =>
    let cand := i + 1
    if cand % modH == targetRem then some cand else none

/-- Подъём на `steps` канонических нечётных шагов вверх к корню макро-тайла глубины `steps`,
    возвращает пару `(корень_поддерева_m, путь_от_корня_поддерева_до_m)`. -/
def jumpToSubtreeRoot (m : Nat) (steps : Nat) : Nat × List TernaryEdge :=
  let rec climb (fuel : Nat) (rem : Nat) (cur : Nat) (accPath : List TernaryEdge) : Nat × List TernaryEdge :=
    match fuel, rem with

    | 0, _ | _, 0 => (cur, accPath)
    | f + 1, r + 1 =>
        match ternaryParent cur with
        | none => (cur, accPath)
        | some (.leftBlack, par) =>
            -- Пропускаем транзитные leftBlack-остановки внутри веера
            climb f (r + 1) par (.leftBlack :: accPath)
        | some (edge, par) =>
            climb f r par (edge :: accPath)
  climb (m * 4 + steps + 10) steps m []

/-- ASCII-визуализация геометрии `MacroTile` в виде наглядного дерева -/
def renderMacroTile (mt : MacroTile) (prefixStr : String := "") (branch : String := "TILE") : String :=
  match mt with
  | .leaf t =>
      s!"{prefixStr}{branch}── [{t}]\n"
  | .node t kids =>
      let headLine := s!"{prefixStr}{branch}── [{t}]\n"
      if kids.isEmpty then
        headLine ++ s!"{prefixStr}    └── Ø (тупик)\n"
      else
        let rec renderKids : List MacroTile → String
          | [] => ""
          | [last] =>
              renderMacroTile last (prefixStr ++ "    ") "└──"
          | k :: rest =>
              renderMacroTile k (prefixStr ++ "│   ") "├──" ++ renderKids rest
        headLine ++ renderKids kids



/-- Демонстрационный прогон резолвера для AllExamples.lean -/
def run : IO Unit := do
  IO.println "=== 1. Паспорт числа в фактор-разметке 8 * 3^(h+1) ==="
  for (oddN, h) in [(25, 1), (25, 2), (12345, 2)] do
    match resolveOddNumber oddN h with
    | none => IO.println s!"Не удалось разрешить {oddN}"
    | some p =>
        IO.println s!"Нечётное {p.oddNumber} (основание [{p.baseM}]) при горизонте h={p.horizon}:"
        IO.println s!"  • Модуль M({h}) = {p.modulus}, остаток = {p.residue}"
        IO.println s!"  • Тайл = {p.tile}"
        IO.println s!"  • Геометрия макро-тайла: {repr p.macroTree}"

  IO.println "\n=== 2. Родственные вершины с идентичным 2-шаговым поддеревом (модуль 216) ==="
  let siblings := findSiblingBases 13 2 1000 -- основание [13] (число 25), горизонт h=2 (модуль 8*27 = 216)
  IO.println s!"Родственники основания [13] (число 25) до 1000: {siblings}"
  IO.println s!"Их нечётные числа: {siblings.map (fun m => 2 * m - 1)}"

  IO.println "\n=== 3. Прыжок к корню локального поддерева глубины 3 для числа 12345 ([6173]) ==="
  let (subRoot, localAddr) := jumpToSubtreeRoot 6173 3
  IO.println s!"Из [6173] (12345) корень 3-шагового поддерева = [{subRoot}] (нечётное {2 * subRoot - 1})"
  IO.println s!"Локальный адрес внутри макро-тайла: {repr localAddr}"

  IO.println "=== 1. Паспорт числа в фактор-разметке 8 * 3^(h+1) ==="
  for (oddN, h) in [(25, 1), (61,1), (25, 2), (61,2), (25, 3), (61,3), (12345, 2)] do
    match resolveOddNumber oddN h with
    | none => IO.println s!"Не удалось разрешить {oddN}"
    | some p =>
        IO.println s!"Нечётное {p.oddNumber} (основание [{p.baseM}]) | h={p.horizon}, M({h})={p.modulus}, ост={p.residue}:"
        IO.print (renderMacroTile p.macroTree "  ")

end CollatzRemake.p02__Bridges.f014d__MosaicResolver
