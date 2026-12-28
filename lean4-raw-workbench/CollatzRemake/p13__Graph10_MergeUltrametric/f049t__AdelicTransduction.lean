import CollatzRemake.p13__Graph10_MergeUltrametric.f048t__DualUltrametrics

/-!
# Фундаментальная теорема Аделической Трансдукции (`p13__Graph10_MergeUltrametric.f049t__AdelicTransduction`)

Доказывает универсальный закон линейного сопряжения между 2-адическими цилиндрами
и 3-адическими арифметическими прогрессиями вдоль траектории Коллатца:
* `oddStepsCount K y`: число нечётных шагов (вес Хэмминга $K$-битного адреса $Q_K(y)$)
  на первых $K$ тактах Терраса из точки $y$.
* `terrasStep_adelic_base`: 1-шаговая трансдукция $T(y + 2m) = T(y) + 3^{y \bmod 2} m$.
* `adelic_transduction_law`: **Фундаментальная теорема аделической трансдукции** —
  для любых $K, y, m \in \mathbb{N}$ выполняется точное равенство:
  $$T^K(y + 2^K \cdot m) = T^K(y) + 3^{\text{oddStepsCount } K\ y} \cdot m.$$
* `adelic_transduction_parity_invariance`: вдоль всей прогрессии $y + 2^K \cdot m$
  сохраняются все $K$ бит адреса спуска $Q_K(y + 2^K \cdot m) = Q_K(y)$ и число
  нечётных шагов $\text{oddStepsCount } K\ (y + 2^K \cdot m) = \text{oddStepsCount } K\ y$.
-/

namespace CollatzRemake.p13__Graph10_MergeUltrametric

open CollatzRemake.p12__Graph9_twoAdicConjugacy

/-- Число нечётных шагов Терраса на первых $K$ тактах из числа $y$
    (вес Хэмминга $K$-битного адреса $Q_K(y)$, равный $S_{\text{odd}}$) -/
def oddStepsCount : Nat → Nat → Nat
  | 0, _     => 0
  | K + 1, y => (y % 2) + oddStepsCount K (terrasStep y)

/-- **Базовая 1-шаговая трансдукция (`terrasStep_adelic_base`):**
    $T(y + 2m) = T(y) + 3^{y \bmod 2} \cdot m$. -/
theorem terrasStep_adelic_base (y m : Nat) :
    terrasStep (y + 2 * m) = terrasStep y + 3 ^ (y % 2) * m := by
  unfold terrasStep
  by_cases heven : y % 2 = 0
  · have heven' : (y + 2 * m) % 2 = 0 := by omega
    simp only [heven, heven', beq_self_eq_true, ↓reduceIte, Nat.pow_zero]
    omega
  · have hmod1 : y % 2 = 1 := by omega
    have hodd : (y % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    have hodd' : ((y + 2 * m) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [hodd, hodd', Bool.false_eq_true, ↓reduceIte]
    rw [hmod1, Nat.pow_one]
    omega

/-- **Фундаментальная теорема Аделической Трансдукции (`adelic_transduction_law`):**
    Для любых $K, y, m \in \mathbb{N}$ $K$-кратная итерация Терраса переводит
    2-адический цилиндр $y + 2^K \cdot m$ в 3-адическую прогрессию с шагом $3^{S_{\text{odd}}}$:
    $$T^K(y + 2^K \cdot m) = T^K(y) + 3^{\text{oddStepsCount } K\ y} \cdot m.$$ -/
theorem adelic_transduction_law : ∀ (K y m : Nat),
    terrasIter K (y + 2 ^ K * m) = terrasIter K y + 3 ^ (oddStepsCount K y) * m
  | 0, y, m => by simp [terrasIter, oddStepsCount]
  | K + 1, y, m => by
      simp only [terrasIter, oddStepsCount]
      have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc, terrasStep_adelic_base y (2 ^ K * m)]
      rw [Nat.mul_left_comm (3 ^ (y % 2)) (2 ^ K) m]
      rw [adelic_transduction_law K (terrasStep y) (3 ^ (y % 2) * m)]
      rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm (3 ^ (y % 2))]

/-- **Теорема инвариантности адреса и веса вдоль аделического слоя (`adelic_transduction_invariance`):**
    Для всех $m \in \mathbb{N}$ точки $y + 2^K \cdot m$ имеют тождественный $K$-битный
    адрес спуска $Q_K(y + 2^K \cdot m) = Q_K(y)$ и одинаковое число нечётных шагов $S_{\text{odd}}$. -/
theorem adelic_transduction_invariance (K y m : Nat) :
    parityAddress K (y + 2 ^ K * m) = parityAddress K y ∧
    oddStepsCount K (y + 2 ^ K * m) = oddStepsCount K y := by
  have hcongr : (y + 2 ^ K * m) % 2 ^ K = y % 2 ^ K := by
    rw [Nat.add_mul_mod_self_left]
  refine ⟨parityAddress_congr K (y + 2 ^ K * m) y hcongr, ?_⟩
  induction K generalizing y m with
  | zero => rfl
  | succ k ih =>
      simp only [oddStepsCount]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmod2 : (y + 2 ^ (k + 1) * m) % 2 = y % 2 := by
        rw [hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      rw [hmod2, hpow, Nat.mul_assoc, terrasStep_adelic_base y (2 ^ k * m)]
      rw [Nat.mul_left_comm (3 ^ (y % 2)) (2 ^ k) m]
      exact congrArg (y % 2 + ·)
        (ih (terrasStep y) (3 ^ (y % 2) * m) (Nat.add_mul_mod_self_left _ _ _))


end CollatzRemake.p13__Graph10_MergeUltrametric
