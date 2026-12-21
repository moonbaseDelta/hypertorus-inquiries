namespace CollatzRemake.p00__Core

/-- Порядковый индекс: хранит doubled = 2 * m.
    Чётные doubled -> [m], нечётные -> [m.5] -/
structure OrdIdx where
  doubled : Nat
  deriving DecidableEq, Hashable

namespace OrdIdx

/-- Конструктор для целого индекса [n] (n ≥ 1) -/
def ofNat (n : Nat) : OrdIdx := ⟨2 * n⟩

/-- Конструктор для полуцелого индекса [n.5] -/
def ofHalf (n : Nat) : OrdIdx := ⟨2 * n + 1⟩

/-- Перевод индекса в само число Коллатца: n = 2m - 1 -/
def toCollatzNum (idx : OrdIdx) : Nat := idx.doubled - 1

/-- Перевод числа Коллатца в индекс: m = (n + 1) / 2 -/
def fromCollatzNum (n : Nat) : OrdIdx := ⟨n + 1⟩

instance : Repr OrdIdx where
  reprPrec idx _ :=
    if idx.doubled % 2 == 0 then
      s!"[{idx.doubled / 2}]"
    else
      s!"[{idx.doubled / 2}.5]"

instance : ToString OrdIdx where
  toString idx := reprStr idx

end OrdIdx

/-- Абстрактный граф переходов с помеченными рёбрами (морфизмами) -/
structure TransitionGraph (V : Type) (Label : Type) where
  step : Label → V → Option V

namespace TransitionGraph

/-- Проход по цепочке меток с записью траектории -/
def trace {V Label : Type} (G : TransitionGraph V Label) : V → List Label → Option (List V)
  | v, [] => some [v]
  | v, l :: ls => do
      let next ← G.step l v
      let rest ← G.trace next ls
      return v :: rest

end TransitionGraph

end CollatzRemake.p00__Core
