import CollatzRemake.p00__Core.f001d__Defs

/-!
# Финальный тернарный граф исключительно нечётных чисел (`p04__Graph3_Ternary`)

В этом модуле формализуется конструкция из заключительного раздела статьи:
* **Вершины:** Основания `m ≥ 1`, взаимно-однозначно соответствующие нечётным числам `n = 2m - 1`.
* **Три типа рёбер (цвета из Graphviz-визуализации статьи):**
  1. `leftBlack`: горизонтальная протяжка вдоль веера (`m ↦ 4m - 1`).
  2. `centerRed`: первый генерирующий выход со ствола башни (`(8m - 3)/3` при `m % 3 = 0`,
     `(4m - 1)/3` при `m % 3 = 1`, `m ≠ 1`).
  3. `rightBlue`: выход прямо из основания башни (`2m / 3` при `m % 3 = 0`).
* **Обратный ход и фильтрация:** По любому основанию `m > 1` однозначно определяется
  тип входящего ребра и родительское основание. Фильтрация промежуточных `leftBlack`-узлов
  восстанавливает в точности нечётную подпоследовательность классической траектории Коллатца.
-/

namespace CollatzRemake.p04__Graph3_Ternary

open CollatzRemake.p00__Core

/-- Тип (цвет) ребра в тернарном графе нечётных чисел -/
inductive TernaryEdge where
  | leftBlack  -- чёрное ребро: протяжка по вееру (m ↦ 4m - 1)
  | centerRed  -- красное ребро: первый выход со ствола башни
  | rightBlue  -- синее ребро: выход прямо из основания (2m / 3)
  deriving DecidableEq, Repr

/-- Узел тернарного дерева с метаданными происхождения (повторяет поля `Cltz_node` из кода статьи) -/
structure TernaryState where
  m          : Nat                 -- основание [m] (соответствует нечётному 2m - 1)
  createdBy  : Option TernaryEdge  -- каким ребром порождена вершина (`none` для корня 1)
  deriving DecidableEq, Repr

/-- Шаг вниз из состояния `st` по ребру `edge` (с учётом правил ветвления из статьи):
    * `leftBlack`: разрешён для корня `1`, для узлов, созданных через `leftBlack`,
      а также для любых узлов с `m % 3 ≠ 2`, если они не были созданы через `rightBlue`.
    * `centerRed`: для `m > 1` с `m % 3 = 0` (`(8m - 3)/3`) или `m % 3 = 1` (`(4m - 1)/3`).
    * `rightBlue`: для `m > 1` с `m % 3 = 0` (`2m / 3`). -/
def ternaryStepDown (edge : TernaryEdge) (st : TernaryState) : Option TernaryState :=
  let m := st.m
  if m < 1 then none
  else
    match edge with
    | .leftBlack =>
        let allowed := (st.createdBy == some .leftBlack) ||
                       (m % 3 != 2 && st.createdBy != some .rightBlue)
        if allowed then
          some { m := 4 * m - 1, createdBy := some .leftBlack }
        else
          none
    | .centerRed =>
        if m == 1 then none
        else if m % 3 == 0 then
          some { m := (8 * m - 3) / 3, createdBy := some .centerRed }
        else if m % 3 == 1 then
          some { m := (4 * m - 1) / 3, createdBy := some .centerRed }
        else
          none
    | .rightBlue =>
        if m == 1 || m % 3 != 0 then none
        else
          some { m := 2 * m / 3, createdBy := some .rightBlue }

/-- Тернарный граф как экземпляр контейнера `TransitionGraph` -/
def ternaryGraph : TransitionGraph TernaryState TernaryEdge where
  step := ternaryStepDown

/-- Список всех существующих потомков состояния `st` (от 0 до 3 детей) -/
def ternaryChildren (st : TernaryState) : List (TernaryEdge × TernaryState) :=
  [.leftBlack, .centerRed, .rightBlue].filterMap fun e =>
    match ternaryStepDown e st with
    | some nxt => some (e, nxt)
    | none     => none

-- ============================================================================
-- Обратные функции подъёма (f_l, f_c0, f_c1, f_r из финального раздела статьи)
-- ============================================================================

/-- Обратный шаг для `leftBlack`: `(m + 1) / 4`, если `m % 4 = 3` -/
def invLeftBlack (m : Nat) : Option Nat :=
  if m % 4 == 3 then some ((m + 1) / 4) else none

/-- Обратный шаг для `centerRed` (ветка mod 3 = 0): `3 * (m + 1) / 8`, если `(m + 1) % 8 = 0` -/
def invCenterRed0 (m : Nat) : Option Nat :=
  if (m + 1) % 8 == 0 then some (3 * (m + 1) / 8) else none

/-- Обратный шаг для `centerRed` (ветка mod 3 = 1): `(3 * m + 1) / 4`, если `(3 * m + 1) % 4 = 0` (т.е. `m % 4 = 1`) -/
def invCenterRed1 (m : Nat) : Option Nat :=
  if m % 4 == 1 then some ((3 * m + 1) / 4) else none

/-- Обратный шаг для `rightBlue`: `3 * m / 2`, если `m % 2 = 0` -/
def invRightBlue (m : Nat) : Option Nat :=
  if m % 2 == 0 then some (3 * m / 2) else none

/-- Единственный родитель основания `m > 1` в тернарном графе
    (с приоритетом `centerRed` над `leftBlack`, как в `choose_num` из кода статьи). -/
def ternaryParent (m : Nat) : Option (TernaryEdge × Nat) :=
  if m <= 1 then none
  else
    -- Приоритет: rightBlue -> centerRed (c1, c0) -> leftBlack
    match invRightBlue m with
    | some p => some (.rightBlue, p)
    | none =>
        match invCenterRed1 m with
        | some p => some (.centerRed, p)
        | none =>
            match invCenterRed0 m with
            | some p => some (.centerRed, p)
            | none =>
                match invLeftBlack m with
                | some p => some (.leftBlack, p)
                | none   => none

/-- Полный подъём к корню `1` в тернарном графе с записью типов рёбер -/
def climbTernaryToRoot (fuel : Nat) (m : Nat) : List (Option TernaryEdge × Nat) :=
  let rec loop (f : Nat) (curr : Nat) (incoming : Option TernaryEdge) : List (Option TernaryEdge × Nat) :=
    match f with
    | 0 => [(incoming, curr)]
    | f' + 1 =>
        match ternaryParent curr with
        | none => [(incoming, curr)]
        | some (edge, par) => (incoming, curr) :: loop f' par (some edge)
  loop fuel m none

/-- Фильтрация `leftBlack`-остановок (`make_repaired_odds_list` из статьи):
    оставляет корень `1` и все вершины, в которые мы пришли не по `leftBlack` —
    это в точности каноническая последовательность оснований `[m]` нечётных чисел Коллатца! -/
def canonicalOddOrdinals (fuel : Nat) (m : Nat) : List Nat :=
  let raw := climbTernaryToRoot fuel m
  let filtered := raw.filter (fun (edgeOpt, idx) => idx == 1 || edgeOpt != some .leftBlack)
  filtered.map Prod.snd

/-- Перевод канонической цепочки оснований в сами нечётные числа `2m - 1` -/
def canonicalOddNumbers (fuel : Nat) (oddN : Nat) : List Nat :=
  let m := (oddN + 1) / 2
  (canonicalOddOrdinals fuel m).map (fun idx => 2 * idx - 1)

end CollatzRemake.p04__Graph3_Ternary
