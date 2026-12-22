import CollatzRemake.p01__Graph1_Binary.f002d__Defs
import CollatzRemake.p01__Graph1_Binary.f004t__Theorems

namespace CollatzRemake.p01__Graph1_Binary.f003e__Examples

open CollatzRemake.p00__Core
open CollatzRemake.p01__Graph1_Binary
open CollatzRemake.p01__Graph1_Binary.f004t__Theorems




/-- Форматирование узла: индекс + само число Коллатца, например: [13] (25) -/
def fmtNode (idx : OrdIdx) : String :=
  s!"{idx} ({idx.toCollatzNum})"

/-- 1. Рекурсивный рендер бинарного дерева с псевдографикой (до глубины maxDepth) -/
partial def renderTree (idx : OrdIdx) (maxDepth : Nat) (prefixStr : String := "") (edgeLabel : String := "ROOT") : String :=
  let line := s!"{prefixStr}{edgeLabel}── {fmtNode idx}\n"
  if maxDepth == 0 then
    line
  else
    let kids := children idx
    let rec renderKids : List (BinaryDir × OrdIdx) → String
      | [] => ""
      | [(dir, child)] =>
          let lbl := match dir with | .left => "L(-)" | .right => "R(+)"
          renderTree child (maxDepth - 1) (prefixStr ++ "    ") ("└─" ++ lbl)
      | (dir, child) :: rest =>
          let lbl := match dir with | .left => "L(-)" | .right => "R(+)"
          renderTree child (maxDepth - 1) (prefixStr ++ "│   ") ("├─" ++ lbl) ++ renderKids rest
    line ++ renderKids kids

/-- 2. Срез по уровням вложенности (BFS по слоям 0..maxLevel) -/
def renderLevels (root : OrdIdx) (maxLevel : Nat) : String :=
  let rec loop (lvl : Nat) (curr : List OrdIdx) (acc : String) : String :=
    let row := String.intercalate ", " (curr.map fmtNode)
    let nextAcc := acc ++ s!"Уровень {lvl} (узлов: {curr.length}): {row}\n"
    if lvl >= maxLevel then
      nextAcc
    else
      let nextNodes := curr.flatMap (fun u => (children u).map Prod.snd)
      loop (lvl + 1) nextNodes nextAcc
  loop 0 [root] ""

/-- 3. Координатная сетка из пункта 5 статьи:
    Для каждого основания [N] строим вертикальную «башню» [N.5] вверх на height шагов -/
def renderTowerColumn (baseN : Nat) (height : Nat) : String :=
  let rec climbLeft (curr : OrdIdx) (h : Nat) (acc : List String) : List String :=
    match h with
    | 0 => acc.reverse
    | h' + 1 =>
        match stepDown .left curr with
        | none => acc.reverse
        | some nxt =>
            -- Помечаем, есть ли у этажа правый выход (+) в новое основание
            let sideExit := match stepDown .right nxt with
              | some target => s!"  ══▶ R(+) в {fmtNode target}"
              | none => ""
            climbLeft nxt h' ((fmtNode nxt ++ sideExit) :: acc)
  let baseIdx := OrdIdx.ofNat baseN
  let baseExit := match stepDown .right baseIdx with
    | some target => s!"  ══▶ R(+) в {fmtNode target}"
    | none => ""
  let header := s!"Основание {fmtNode baseIdx} (mod 3 = {baseN % 3}){baseExit}:\n"
  let tower := climbLeft baseIdx height []
  header ++ String.join (tower.map (fun s => s!"    ↑ {s}\n"))

/-- Вспомогательная функция: пробный пробег "вниз -> вверх" для конкретной вершины -/
def testDownUp (idx : OrdIdx) (dir : BinaryDir) : String :=
  match stepDown dir idx with
  | none => s!"Из {idx} шаг {repr dir} невозможен (тупик по этому направлению)"
  | some child =>
      match parent child with
      | none => s!"Ошибка: у {child} нет родителя"
      | some (backDir, backParent) =>
          s!"Старт: {idx} --({repr dir})--> {child} --(вверх: {repr backDir})--> {backParent}"

/-- Вспомогательная функция: пробный пробег "вверх -> вниз" для конкретной вершины -/
def testUpDown (idx : OrdIdx) : String :=
  match parent idx with
  | none => s!"{idx} — это корень графа, родителя нет"
  | some (dir, par) =>
      match stepDown dir par with
      | none => s!"Ошибка: не удалось вернуться в {idx}"
      | some backChild =>
          s!"Старт: {idx} --(вверх к {par} по {repr dir})--> {par} --({repr dir})--> {backChild}"

/-- Метрика покрытия по уровням: сколько всего узлов, сколько из них [N] и [N.5] -/
def renderCoverageStats (root : OrdIdx) (maxLevel : Nat) : String :=
  let rec loop (lvl : Nat) (curr : List OrdIdx) (acc : String) : String :=
    let ints := curr.filter (fun u => u.doubled % 2 == 0) |>.length
    let halfs := curr.length - ints
    let row := s!"Уровень {lvl}: всего={curr.length} ([N]={ints}, [N.5]={halfs})\n"
    if lvl >= maxLevel then acc ++ row
    else
      let nextNodes := curr.flatMap (fun u => (children u).map Prod.snd)
      loop (lvl + 1) nextNodes (acc ++ row)
  loop 0 [root] ""

def run : IO Unit := do
  -- IO.println "=== 1. Проверка герметичности и обратности (вниз -> вверх) ==="
  -- IO.println (testDownUp (OrdIdx.ofNat 1) .left)    -- [1] -> [1.5] -> [1]
  -- IO.println (testDownUp (OrdIdx.ofNat 1) .right)   -- тупик (защита от петли [1.5] ->)
  -- IO.println (testDownUp (OrdIdx.ofNat 3) .right)   -- [3] -> [2] -> [3]
  -- IO.println (testDownUp (OrdIdx.ofNat 4) .right)   -- тупик (4 не делится на 3)
  -- IO.println (testDownUp (OrdIdx.ofHalf 4) .right)  -- [4.5] -> [3] -> [4.5]

  -- IO.println "\n=== 2. Проверка детерминизма истории (вверх -> вниз) ==="
  -- IO.println (testUpDown (OrdIdx.ofNat 1))          -- корень [1]
  -- IO.println (testUpDown (OrdIdx.ofNat 13))         -- [13] (число 25) -> [19.5] -> [13]
  -- IO.println (testUpDown (OrdIdx.ofHalf 19))        -- [19.5] (число 38) -> [10] -> [19.5]

  -- IO.println "\n=== 3. Маршрут до корня от 25 ([13]) ==="
  -- IO.println s!"{repr (climbToRoot 50 (OrdIdx.fromCollatzNum 25))}"


  -- IO.println s!"4. Дети корня: {repr (children (OrdIdx.ofNat 1))}"
  -- IO.println s!"5. Спуск L->L->R->L: {repr (binaryGraph.trace (OrdIdx.ofNat 1) [.left, .left, .right, .left])}"
  -- IO.println s!"6. Глубина 25 и 38: {depth 50 (OrdIdx.fromCollatzNum 25)}, {depth 50 (OrdIdx.fromCollatzNum 38)}"


  IO.println "=== 1. Бинарное дерево от корня [1] на 6 уровней ==="
  IO.println (renderTree (OrdIdx.ofNat 1) 6)

  IO.println "=== 2. Послойный срез (уровни 0..7) ==="
  IO.println (renderLevels (OrdIdx.ofNat 1) 7)

  IO.println "=== 3. Вертикальные башни над основаниями [1]..[6] (сетка из п. 5 статьи) ==="
  for n in [1, 2, 3, 4, 5, 6] do
    IO.println (renderTowerColumn n 8)

  IO.println "=== 4. Метрики траекторий (числа 25, 27 и 12345) ==="
  for num in [25, 27, 12345] do
    IO.println s!"Число {num}: {repr (getStats 200 (OrdIdx.fromCollatzNum num))}"

  IO.println "\n=== 5. Статистика покрытия уровней 0..10 ==="
  IO.println (renderCoverageStats (OrdIdx.ofNat 1) 10)

end CollatzRemake.p01__Graph1_Binary.f003e__Examples
