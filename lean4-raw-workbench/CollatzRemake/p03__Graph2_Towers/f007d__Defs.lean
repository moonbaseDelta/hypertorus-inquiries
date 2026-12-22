import CollatzRemake.p00__Core.f001d__Defs
import CollatzRemake.p01__Graph1_Binary.f002d__Defs

/-!
# Промежуточный граф со склеенными `[N.5]`-башнями (`Graph2_Towers`)

## Структура графа
* **Вершины (`V = Nat`):** Целые основания `N ≥ 1` (соответствуют индексам `[N]`).
* **Метки рёбер (`Label = Nat`):** Высота подъёма `k` по вертикальной башне `[N.5]`
  перед совершением правого бокового прыжка `R(+)` в новое основание.
* **Бесконечное ветвление:**
  - Если `N % 3 = 2`, у вершины `0` исходящих рёбер (тупик).
  - Если `N % 3 = 0` или `N % 3 = 1`, у вершины счётное (бесконечное) множество
    исходящих рёбер, занумерованных индексом луча `i = 0, 1, 2, ...`.
-/

namespace CollatzRemake.p03__Graph2_Towers

open CollatzRemake.p00__Core
open CollatzRemake.p01__Graph1_Binary

/-- Прыжок вниз из основания `[N]` с подъёмом на `k` этажей по башне `[N.5]`.
    Возвращает новое целое основание `M` (соответствующее `[M]`). -/
def towerStepDown (k : Nat) (N : Nat) : Option Nat :=
  if N < 1 then none
  else
    let floorIdx := leftStepN k (OrdIdx.ofNat N)
    match stepDown .right floorIdx with
    | none => none
    | some target => some (target.doubled / 2)

/-- Промежуточный граф как экземпляр `TransitionGraph` с бесконечным ветвлением по `k : Nat` -/
def towerGraph : TransitionGraph Nat Nat where
  step := towerStepDown

/-- Генератор `i`-го потомка в бесконечном веере (пропускает пустые этажи башни):
    * при `N % 3 = 2` потомков нет (`none`)
    * при `N % 3 = 0` выходы идут на чётных этажах `k = 2 * i`
    * при `N % 3 = 1` выходы идут на нечётных этажах `k = 2 * i + 1`
      (для корня `N = 1` нулевой луч `i = 0` пропускается из-за запрета петли `↔`) -/
def ithChild (i : Nat) (N : Nat) : Option Nat :=
  if N < 1 then none
  else if N % 3 == 0 then
    towerStepDown (2 * i) N
  else if N % 3 == 1 then
    if N == 1 then towerStepDown (2 * (i + 1) + 1) 1
    else towerStepDown (2 * i + 1) N
  else
    none

/-- Выдать первые `count` лучей бесконечного веера потомков для основания `N`
    в виде пар `(высота_этажа_k, целевое_основание_M)` -/
def firstChildren (count : Nat) (N : Nat) : List (Nat × Nat) :=
  (List.range count).filterMap fun i =>
    let k := if N % 3 == 0 then 2 * i
             else if N == 1 then 2 * (i + 1) + 1
             else 2 * i + 1
    match ithChild i N with
    | some M => some (k, M)
    | none   => none

/-- Единственный родитель среди оснований: по основанию `M > 1` восстанавливает
    пару `(высота_этажа_k, родительское_основание_N)` такую, что `towerStepDown k N = some M`. -/
def towerParent (M : Nat) : Option (Nat × Nat) :=
  if M <= 1 then none
  else
    -- Первый шаг вверх из [M] (u = 2M) по right-ветке даёт u₀ = 3M.
    -- Далее спускаемся по нечётным этажам (u ↦ (u + 1) / 2), пока u не станет чётным (2N).
    let rec descend (fuel : Nat) (u : Nat) (k : Nat) : Option (Nat × Nat) :=
      match fuel with
      | 0 => none
      | f + 1 =>
          if u % 2 == 0 then
            some (k, u / 2)
          else
            descend f ((u + 1) / 2) (k + 1)
    descend (3 * M + 1) (3 * M) 0

/-- Подъём по основаниям до корня `1` (сжатая траектория нечётных чисел!) -/
def climbTowersToRoot (fuel : Nat) (M : Nat) : List (Nat × Option Nat) :=
  match fuel with
  | 0 => [(M, none)]
  | f + 1 =>
      match towerParent M with
      | none => [(M, none)]
      | some (k, N) => (M, some k) :: climbTowersToRoot f N

end CollatzRemake.p03__Graph2_Towers
