import CollatzRemake.p00__Core.f001d__Defs

namespace CollatzRemake.p01__Graph1_Binary

open CollatzRemake.p00__Core

/-- Направление ветвления вниз по бинарному графу -/
inductive BinaryDir where
  | left   -- переход (-) : m ↦ 2m - 0.5
  | right  -- переход (+) : m ↦ 2m / 3
  deriving DecidableEq, Repr

/-- Шаг вниз от родителя к дочерней вершине -/
def stepDown (dir : BinaryDir) (idx : OrdIdx) : Option OrdIdx :=
  let u := idx.doubled
  if u < 2 then none
  else
    match dir with
    | .left  => some ⟨2 * u - 1⟩
    | .right =>
        -- u ≠ 3 исключает цикл [1.5] -> [1]
        if u % 3 == 0 && u != 3 then
          some ⟨2 * u / 3⟩
        else
          none

/-- Бинарный граф как экземпляр контейнера TransitionGraph -/
def binaryGraph : TransitionGraph OrdIdx BinaryDir where
  step := stepDown

/-- Список всех существующих дочерних вершин с указанием направления -/
def children (idx : OrdIdx) : List (BinaryDir × OrdIdx) :=
  let l := match stepDown .left idx with
    | some v => [(.left, v)]
    | none   => []
  let r := match stepDown .right idx with
    | some v => [(.right, v)]
    | none   => []
  l ++ r

/-- Единственный родитель вершины (для корня [1] возвращает none) -/
def parent (idx : OrdIdx) : Option (BinaryDir × OrdIdx) :=
  let u := idx.doubled
  if u <= 2 then
    none -- корень [1] (u = 2) не имеет родителя
  else if u % 2 == 1 then
    -- нечётное u соответствует [N.5], пришли по левой ветке
    some (.left, ⟨(u + 1) / 2⟩)
  else
    -- чётное u > 2 соответствует [N], пришли по правой ветке
    some (.right, ⟨3 * u / 2⟩)

/-- Подъём к корню с ограничением шагов (fuel) для тотальности в Lean -/
def climbToRoot (fuel : Nat) (idx : OrdIdx) : List (OrdIdx × Option BinaryDir) :=
  match fuel with
  | 0 => [(idx, none)]
  | f + 1 =>
      match parent idx with
      | none => [(idx, none)]
      | some (dir, p) => (idx, some dir) :: climbToRoot f p

/-- Уровень вложенности (расстояние до корня) -/
def depth (fuel : Nat) (idx : OrdIdx) : Nat :=
  (climbToRoot fuel idx).length - 1


/-- Подъём по башне на k левых шагов (u ↦ 2u - 1) -/
def leftStepN : Nat → OrdIdx → OrdIdx
  | 0, idx => idx
  | k + 1, idx => ⟨2 * (leftStepN k idx).doubled - 1⟩

/-- Сводная статистика траектории от вершины до корня [1] -/
structure TrajectoryStats where
  startIdx   : OrdIdx
  totalSteps : Nat    -- полная длина пути до корня
  intNodes   : Nat    -- сколько раз зашли в целые [N]
  halfNodes  : Nat    -- сколько раз зашли в полуцелые [N.5]
  peakIdx    : OrdIdx -- максимальный индекс на траектории
  heapAddr   : Nat    -- уникальный адрес в бинарном дереве (корень = 1, L = 2a, R = 2a+1)
  deriving Repr

/-- Расчёт всех метрик траектории за один проход к корню -/
def getStats (fuel : Nat) (idx : OrdIdx) : TrajectoryStats :=
  let path := climbToRoot fuel idx
  let nodes := path.map Prod.fst
  let dirs := path.filterMap Prod.snd
  -- Восстанавливаем адрес в бинарном дереве, идя от корня вниз
  let addr := dirs.reverse.foldl (fun acc d =>
    match d with
    | .left  => 2 * acc
    | .right => 2 * acc + 1) 1
  let peak := nodes.foldl (fun best curr =>
    if curr.doubled > best.doubled then curr else best) idx
  { startIdx   := idx
    totalSteps := path.length - 1
    intNodes   := nodes.filter (fun u => u.doubled % 2 == 0) |>.length
    halfNodes  := nodes.filter (fun u => u.doubled % 2 == 1) |>.length
    peakIdx    := peak
    heapAddr   := addr }


end CollatzRemake.p01__Graph1_Binary
