import CollatzRemake.p02__Bridges.f006t__NatToBinary

/-!
# Примеры и верификация моста `NatToBinary`

Здесь мы:
1. Автоматически восстанавливаем маршрут спуска от корня `` для произвольного `n`
   и проверяем срабатывание Теоремы-моста 4 (`cltzIter path.length n = 1`).
2. Формально доказываем (`example`), что числа `5` (``) и `13` (``) принадлежат
   дереву корня `InRootTree` — эти утверждения проверяются компилятором за миллисекунду.
-/

namespace CollatzRemake.p02__Bridges.f005e__Examples

open CollatzRemake.p00__Core
open CollatzRemake.p01__Graph1_Binary
open CollatzRemake.p02__Bridges

/-- Вспомогательная функция: строит маршрут спуска от корня [1] до числа `n`
    (разворачивая подъём `climbToRoot`). -/
def findPathFromRoot (fuel : Nat) (n : Nat) : Option (List BinaryDir) :=
  let path := climbToRoot fuel (OrdIdx.fromCollatzNum n)
  match path.getLast? with
  | some (lastNode, _) =>
      if lastNode == OrdIdx.ofNat 1 then
        some (path.filterMap Prod.snd).reverse
      else
        none
  | none => none

/-- Вывод классической траектории функции `cltzStep` -/
def cltzTrajectory (fuel : Nat) (n : Nat) : List Nat :=
  match fuel with
  | 0 => [n]
  | f + 1 =>
      if n <= 1 then [n]
      else n :: cltzTrajectory f (cltzStep n)

-- ============================================================================
-- Формальные мини-теоремы (проверяются компилятором Lean на этапе сборки!)
-- ============================================================================

/-- Доказательство для числа 5 (индекс): путь L -> L -> L -> R -/
example : InRootTree (OrdIdx.fromCollatzNum 5) :=
  ⟨[.left, .left, .left, .right],
    by simp [ReachesBy, stepDown, OrdIdx.ofNat, OrdIdx.fromCollatzNum]⟩

/-- Доказательство для числа 13 (индекс): путь L -> L -> L -> R -> L -> L -> R -/
example : InRootTree (OrdIdx.fromCollatzNum 13) :=
  ⟨[.left, .left, .left, .right, .left, .left, .right],
    by simp [ReachesBy, stepDown, OrdIdx.ofNat, OrdIdx.fromCollatzNum]⟩

-- ============================================================================
-- Интерактивный прогон для Main.lean
-- ============================================================================

def run : IO Unit := do
  IO.println "=== 1. Сравнение классической траектории cltz(n) и маршрута в графе ==="
  for n in [5, 13, 25] do
    let traj := cltzTrajectory 100 n
    match findPathFromRoot 100 n with
    | none => IO.println s!"Число {n}: не удалось найти путь до [1] за 100 шагов"
    | some path =>
        let res := cltzIter path.length n
        IO.println s!"Число {n} (индекс {OrdIdx.fromCollatzNum n}):"
        IO.println s!"  • Классическая траектория ({traj.length - 1} шагов): {traj}"
        IO.println s!"  • Маршрут от корня [1] ({path.length} шагов): {repr path}"
        IO.println s!"  • Проверка Теоремы 4: cltzIter {path.length} {n} = {res}"

  IO.println "\n=== 2. Проверка единственности корня (Теорема 2) ==="
  for n in [1, 2, 3, 25] do
    let p := parent (OrdIdx.fromCollatzNum n)
    IO.println s!"n = {n} ({OrdIdx.fromCollatzNum n}) -> parent = {repr p}"

end CollatzRemake.p02__Bridges.f005e__Examples
