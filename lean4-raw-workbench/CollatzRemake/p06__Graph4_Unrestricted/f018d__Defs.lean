import CollatzRemake.p00__Core.f001d__Defs

/-!
# Свободный рациональный граф / L-система на нечётных числах (`p06__Graph4_Unrestricted`)

Формальная реализация 4-арного свободного дерева без ограничений делимости на 3:
От каждой вершины `q` (стартуя от корня `q = 1`) безусловно порождаются 4 потомка:
1. `blue`   ($B$):   $q \mapsto \frac{2q - 1}{3}$
2. `red`    ($R$):   $q \mapsto \frac{4q - 1}{3}$
3. `black0` ($K_0$): $q \mapsto \frac{8q - 1}{3}$
4. `black1` ($K_1$): $q \mapsto 4q + 1 = \frac{12q + 3}{3}$

Если не сокращать знаменатель при делении на 3, на глубине `d` все вершины
имеют вид `num / 3^d`, а целочисленными узлами тернарного дерева являются
ровно те вершины, где `num` делится на `3^d` (и `num / 3^d > 1`).
-/

namespace CollatzRemake.p06__Graph4_Unrestricted

open CollatzRemake.p00__Core

/-- Несократимая рациональная дробь `num / den` (`den ≥ 1`) -/
structure QNum where
  num : Int
  den : Nat
  den_pos : den ≥ 1 := by decide
  deriving DecidableEq

instance : ToString QNum where
  toString q := if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

instance : Repr QNum where
  reprPrec q _ := toString q

/-- Каноническое приведение дроби `n / d` -/
def QNum.mkNorm (n : Int) (d : Nat) (hd : d ≥ 1 := by omega) : QNum :=
  let g := Nat.gcd n.natAbs d
  if hg : g ≥ 1 then
    { num := n / (g : Int),
      den := d / g,
      den_pos := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg }
  else
    { num := n, den := d, den_pos := hd }

def QNum.ofNat (n : Nat) : QNum :=
  { num := (n : Int), den := 1, den_pos := by decide }

/-- Проверка: является ли узел живым нечётным числом `> 1` тернарного дерева -/
def QNum.isLiveOdd (q : QNum) : Bool :=
  q.den == 1 && q.num > 1 && q.num % 2 == 1

/-- Несокращённая L-форма узла на глубине `d`: `rawNum / 3^d` (как `27/9, 57/9, 117/9, 189/9`) -/
structure LNode where
  rawNum : Int
  depth  : Nat
  deriving DecidableEq

instance : ToString LNode where
  toString node :=
    let denom := 3 ^ node.depth
    if node.depth == 0 then s!"{node.rawNum}"
    else s!"{node.rawNum}/{denom}"

/-- Перевод несокращённого `LNode` в сокращённую дробь `QNum` -/
def LNode.toQNum (node : LNode) : QNum :=
  have hd : 3 ^ node.depth ≥ 1 := Nat.one_le_pow node.depth 3 (by decide)
  QNum.mkNorm node.rawNum (3 ^ node.depth) hd

/-- Четыре безусловные операции свободного графа -/
inductive FreeOp where
  | blue    -- (2q - 1) / 3
  | red     -- (4q - 1) / 3
  | black0  -- (8q - 1) / 3
  | black1  -- 4q + 1 = (12q + 3) / 3
  deriving DecidableEq, Repr

instance : ToString FreeOp where
  toString
    | .blue   => "B"
    | .red    => "R"
    | .black0 => "K0"
    | .black1 => "K1"

/-- Шаг вниз в сокращённой рациональной форме `QNum` -/
def freeStepDown (op : FreeOp) (q : QNum) : QNum :=
  have hd1 : q.den ≥ 1 := q.den_pos
  have hd3 : 3 * q.den ≥ 1 := by omega
  match op with
  | .blue   => QNum.mkNorm (2 * q.num - (q.den : Int)) (3 * q.den) hd3
  | .red    => QNum.mkNorm (4 * q.num - (q.den : Int)) (3 * q.den) hd3
  | .black0 => QNum.mkNorm (8 * q.num - (q.den : Int)) (3 * q.den) hd3
  | .black1 => QNum.mkNorm (4 * q.num + (q.den : Int)) q.den hd1

/-- Шаг вниз в несокращённой форме L-системы (`rawNum / 3^d`) — чистая полиномиальная подстановка! -/
def lSystemStepDown (op : FreeOp) (node : LNode) : LNode :=
  let pow3 : Int := (3 ^ node.depth : Nat)
  let nextNum := match op with
    | .blue   => 2 * node.rawNum - pow3
    | .red    => 4 * node.rawNum - pow3
    | .black0 => 8 * node.rawNum - pow3
    | .black1 => 12 * node.rawNum + 3 * pow3
  { rawNum := nextNum, depth := node.depth + 1 }

/-- Обратный шаг вверх в `QNum` (всегда определён в `ℚ`!) -/
def freeStepUp (op : FreeOp) (q : QNum) : QNum :=
  have hd1 : q.den ≥ 1 := q.den_pos
  have hd2 : 2 * q.den ≥ 1 := by omega
  have hd4 : 4 * q.den ≥ 1 := by omega
  have hd8 : 8 * q.den ≥ 1 := by omega
  match op with
  | .blue   => QNum.mkNorm (3 * q.num + (q.den : Int)) (2 * q.den) hd2
  | .red    => QNum.mkNorm (3 * q.num + (q.den : Int)) (4 * q.den) hd4
  | .black0 => QNum.mkNorm (3 * q.num + (q.den : Int)) (8 * q.den) hd8
  | .black1 => QNum.mkNorm (q.num - (q.den : Int)) (4 * q.den) hd4

/-- Свободный граф как экземпляр `TransitionGraph` -/
def freeRationalGraph : TransitionGraph QNum FreeOp where
  step op q := some (freeStepDown op q)

def freeChildren (q : QNum) : List (FreeOp × QNum) :=
  [.blue, .red, .black0, .black1].map fun op => (op, freeStepDown op q)

def lSystemChildren (node : LNode) : List (FreeOp × LNode) :=
  [.blue, .red, .black0, .black1].map fun op => (op, lSystemStepDown op node)

end CollatzRemake.p06__Graph4_Unrestricted
