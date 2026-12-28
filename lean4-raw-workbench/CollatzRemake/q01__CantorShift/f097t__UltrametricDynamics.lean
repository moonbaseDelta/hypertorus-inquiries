import CollatzRemake.q01__CantorShift.f096t__HardProbes
import CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout

/-!
# Закон 2-адического (Ультраметрического) Растяжения (`q01__CantorShift.f097t__UltrametricDynamics`)

Формально доказывает жёсткий целочисленный закон расхождения двух орбит в одном канторовом
цилиндре без асимптотических оценок:
* `hyperStep_mul_pow2_eq`: точное линейное представление гипершага:
  $$2^K \cdot H_K(x) = 3^{s(x \bmod 2^K)} \cdot x + c(x \bmod 2^K).$$
* `hyperStep_same_tile_dist`: **Одношаговое ультраметрическое растяжение** —
  если $x \bmod 2^K = y \bmod 2^K$, то свободный сдвиг $c$ сокращается и выполняется
  $$2^K \cdot |H_K(x) - H_K(y)| = 3^{s(x \bmod 2^K)} \cdot |x - y|.$$
* `hyperIter_cylinder_dist_law`: **Многошаговый закон растяжения** вдоль общего маршрута длины $t$:
  $$2^{t \cdot K} \cdot |H_K^t(x) - H_K^t(y)| = 3^{S_t} \cdot |x - y|.$$
* `cylinder_precision_burnout_bound`: при $x \neq y$ совместное движение по одному цилиндру
  строго ограничено сверху: $2^{t \cdot K} \mid |x - y|$ и $2^{t \cdot K} \le |x - y|$
  (потеря ровно $K$ бит 2-адической точности на каждом шаге).
-/

namespace CollatzRemake.q01__CantorShift.f097t__UltrametricDynamics

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout
open CollatzRemake.q00__HyperCollatz.f089t__KeySpectrum

/-- Суммарное число нечётных подъёмов вдоль первых $t$ гипершагов траектории из $x$ -/
def pathOddSum (K : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, x =>
      (evalWindow K (x % (2 ^ K))).2 + pathOddSum K t (hyperStep K x)

private theorem pow2_mul_terrasIter_go : ∀ (K r sAcc : Nat),
    (3 ^ ((evalWindow.go K r sAcc).2 - sAcc)) * r ≤
      (2 ^ K) * CollatzRemake.p12__Graph9_twoAdicConjugacy.terrasIter K r
  | 0, r, sAcc => by
      dsimp only [evalWindow.go, CollatzRemake.p12__Graph9_twoAdicConjugacy.terrasIter]
      rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
      exact Nat.le_refl _
  | K + 1, r, sAcc => by
      dsimp only [evalWindow.go, CollatzRemake.p12__Graph9_twoAdicConjugacy.terrasIter,
                  CollatzRemake.p12__Graph9_twoAdicConjugacy.terrasStep]
      have hpow : 2 ^ (K + 1) = 2 ^ K * 2 := Nat.pow_succ 2 K
      rw [hpow]
      have hge_acc : ∀ (m x a : Nat), a ≤ (evalWindow.go m x a).2 := by
        intro m
        induction m with
        | zero => intro x a; dsimp only [evalWindow.go]; exact Nat.le_refl _
        | succ m' ihm =>
            intro x a
            dsimp only [evalWindow.go]
            by_cases hc : (x % 2 == 1) = true
            · simp only [hc, ↓reduceIte]
              have := ihm ((3 * x + 1) / 2) (a + 1)
              omega
            · have hcf : (x % 2 == 1) = false := Bool.eq_false_iff.mpr hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte]
              exact ihm (x / 2) a
      by_cases hodd : (r % 2 == 1) = true
      · have hev : (r % 2 == 0) = false := by
          have : r % 2 = 1 := beq_iff_eq.mp hodd
          exact beq_eq_false_iff_ne.mpr (by omega)
        simp only [hodd, hev, Bool.false_eq_true, ↓reduceIte]
        have ih := pow2_mul_terrasIter_go K ((3 * r + 1) / 2) (sAcc + 1)
        have hr_le : 3 * r ≤ ((3 * r + 1) / 2) * 2 := by omega
        have hsub_eq : (evalWindow.go K ((3 * r + 1) / 2) (sAcc + 1)).2 - sAcc =
            ((evalWindow.go K ((3 * r + 1) / 2) (sAcc + 1)).2 - (sAcc + 1)) + 1 := by
          have := hge_acc K ((3 * r + 1) / 2) (sAcc + 1)
          omega
        rw [hsub_eq, Nat.pow_succ]
        calc ((3 ^ ((evalWindow.go K ((3 * r + 1) / 2) (sAcc + 1)).2 - (sAcc + 1))) * 3) * r
          _ = (3 ^ ((evalWindow.go K ((3 * r + 1) / 2) (sAcc + 1)).2 - (sAcc + 1))) * (3 * r) :=
                Nat.mul_assoc _ _ _
          _ ≤ (3 ^ ((evalWindow.go K ((3 * r + 1) / 2) (sAcc + 1)).2 - (sAcc + 1))) * (((3 * r + 1) / 2) * 2) :=
                Nat.mul_le_mul_left _ hr_le
          _ = ((3 ^ ((evalWindow.go K ((3 * r + 1) / 2) (sAcc + 1)).2 - (sAcc + 1))) * ((3 * r + 1) / 2)) * 2 :=
                (Nat.mul_assoc _ _ _).symm
          _ ≤ ((2 ^ K) * CollatzRemake.p12__Graph9_twoAdicConjugacy.terrasIter K ((3 * r + 1) / 2)) * 2 :=
                Nat.mul_le_mul_right 2 ih
          _ = (2 ^ K * 2) * CollatzRemake.p12__Graph9_twoAdicConjugacy.terrasIter K ((3 * r + 1) / 2) := by
                exact Nat.mul_right_comm _ _ 2
      · have hnot1 : (r % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
        have hev : (r % 2 == 0) = true := by
          have : r % 2 ≠ 1 := beq_eq_false_iff_ne.mp hnot1
          exact beq_iff_eq.mpr (by omega)
        simp only [hnot1, hev, Bool.false_eq_true, ↓reduceIte]
        have ih := pow2_mul_terrasIter_go K (r / 2) sAcc
        have hr_le : r ≤ (r / 2) * 2 := by
          have : r % 2 = 0 := beq_iff_eq.mp hev
          omega
        calc (3 ^ ((evalWindow.go K (r / 2) sAcc).2 - sAcc)) * r
          _ ≤ (3 ^ ((evalWindow.go K (r / 2) sAcc).2 - sAcc)) * ((r / 2) * 2) := Nat.mul_le_mul_left _ hr_le
          _ = ((3 ^ ((evalWindow.go K (r / 2) sAcc).2 - sAcc)) * (r / 2)) * 2 := (Nat.mul_assoc _ _ _).symm
          _ ≤ ((2 ^ K) * CollatzRemake.p12__Graph9_twoAdicConjugacy.terrasIter K (r / 2)) * 2 :=
                Nat.mul_le_mul_right 2 ih
          _ = (2 ^ K * 2) * CollatzRemake.p12__Graph9_twoAdicConjugacy.terrasIter K (r / 2) := by
                exact Nat.mul_right_comm _ _ 2

private theorem pow2_mul_terrasIter_ge (K r : Nat) :
    (3 ^ (evalWindow K r).2) * r ≤
      (2 ^ K) * CollatzRemake.p12__Graph9_twoAdicConjugacy.terrasIter K r := by
  have h := pow2_mul_terrasIter_go K r 0
  dsimp only [evalWindow]
  rw [Nat.sub_zero] at h
  exact h

/-- **Лемма 1 (Точное масштабирование гипершага):**
    Для любого $K \ge 1$ и любого $x \in \mathbb{N}$ выполняется
    $$2^K \cdot H_K(x) = 3^s \cdot x + c, \quad\text{где } c = (2^K \cdot H_K(x \bmod 2^K) - 3^s \cdot (x \bmod 2^K)).$$ -/
theorem hyperStep_mul_pow2_eq (K x : Nat) :
    (2 ^ K) * hyperStep K x =
      (3 ^ (evalWindow K (x % (2 ^ K))).2) * x +
        ((2 ^ K) * hyperStep K (x % (2 ^ K)) - (3 ^ (evalWindow K (x % (2 ^ K))).2) * (x % (2 ^ K))) := by
  dsimp only [hyperStep]
  rw [Nat.mod_mod, Nat.mod_div_self]
  simp only [Nat.mul_zero, Nat.add_zero]
  let c0 := (evalWindow K (x % (2 ^ K))).1
  let s := (evalWindow K (x % (2 ^ K))).2
  have hdivmod : x % (2 ^ K) + (2 ^ K) * (x / (2 ^ K)) = x := by
    have := Nat.div_add_mod x (2 ^ K)
    omega
  have hge : (3 ^ s) * (x % (2 ^ K)) ≤ (2 ^ K) * c0 := by
    have hb := hyperStep_eq_terrasIter K (x % (2 ^ K))
    dsimp only [hyperStep] at hb
    rw [Nat.mod_mod, Nat.mod_div_self] at hb
    simp only [Nat.mul_zero, Nat.add_zero] at hb
    have hpow_ge := pow2_mul_terrasIter_ge K (x % (2 ^ K))
    rw [← hb] at hpow_ge
    exact hpow_ge
  calc (2 ^ K) * (c0 + (3 ^ s) * (x / (2 ^ K)))
    _ = (2 ^ K) * c0 + (3 ^ s) * ((2 ^ K) * (x / (2 ^ K))) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
    _ = ((3 ^ s) * (x % (2 ^ K)) + ((2 ^ K) * c0 - (3 ^ s) * (x % (2 ^ K)))) +
          (3 ^ s) * ((2 ^ K) * (x / (2 ^ K))) := by omega
    _ = (3 ^ s) * (x % (2 ^ K) + (2 ^ K) * (x / (2 ^ K))) +
          ((2 ^ K) * c0 - (3 ^ s) * (x % (2 ^ K))) := by
          rw [Nat.mul_add]; omega
    _ = (3 ^ s) * x + ((2 ^ K) * c0 - (3 ^ s) * (x % (2 ^ K))) := by rw [hdivmod]



/-- **Теорема 1 (Одношаговое ультраметрическое растяжение `hyperStep_same_tile_dist`):**
    Если два числа $x, y \in \mathbb{N}$ попадают в один и тот же $K$-битный цилиндр
    ($x \bmod 2^K = y \bmod 2^K$), то свободный сдвиг сокращается и выполняется точное тождество:
    $$2^K \cdot |H_K(x) - H_K(y)| = 3^{s(x \bmod 2^K)} \cdot |x - y|.$$ -/
theorem hyperStep_same_tile_dist (K x y : Nat)
    (hsame : x % (2 ^ K) = y % (2 ^ K)) :
    (2 ^ K) * natDist (hyperStep K x) (hyperStep K y) =
      (3 ^ (evalWindow K (x % (2 ^ K))).2) * natDist x y := by
  have hx := hyperStep_mul_pow2_eq K x
  have hy := hyperStep_mul_pow2_eq K y
  rw [← hsame] at hy
  let s := (evalWindow K (x % (2 ^ K))).2
  let sh := (2 ^ K) * hyperStep K (x % (2 ^ K)) - (3 ^ s) * (x % (2 ^ K))
  change (2 ^ K) * hyperStep K x = (3 ^ s) * x + sh at hx
  change (2 ^ K) * hyperStep K y = (3 ^ s) * y + sh at hy
  change (2 ^ K) * natDist (hyperStep K x) (hyperStep K y) = (3 ^ s) * natDist x y
  dsimp only [natDist]
  by_cases hle : y ≤ x
  · have hge_xy : x ≥ y := hle
    have hmul_r : (3 ^ s) * y ≤ (3 ^ s) * x := Nat.mul_le_mul_left (3 ^ s) hle
    have hstep_le : hyperStep K y ≤ hyperStep K x := by
      have hp2 : 2 ^ K > 0 := Nat.pow_pos (by decide)
      exact Nat.le_of_mul_le_mul_left (by omega : (2 ^ K) * hyperStep K y ≤ (2 ^ K) * hyperStep K x) hp2
    simp only [hge_xy, hstep_le, ↓reduceIte, Nat.mul_sub]
    omega
  · have hnot_ge : ¬ (x ≥ y) := by omega
    have hlt : x ≤ y := by omega
    have hmul_r : (3 ^ s) * x ≤ (3 ^ s) * y := Nat.mul_le_mul_left (3 ^ s) hlt
    have hstep_le : hyperStep K x ≤ hyperStep K y := by
      have hp2 : 2 ^ K > 0 := Nat.pow_pos (by decide)
      exact Nat.le_of_mul_le_mul_left (by omega : (2 ^ K) * hyperStep K x ≤ (2 ^ K) * hyperStep K y) hp2
    have hnot_step : ¬ (hyperStep K x ≥ hyperStep K y) := by
      intro hge_s
      have heq_s : hyperStep K x = hyperStep K y := by omega
      rw [heq_s] at hx
      have heq_m : (3 ^ s) * x = (3 ^ s) * y := by omega
      have hs_pos : 3 ^ s > 0 := Nat.pow_pos (by decide)
      have heq_xy : x = y := Nat.eq_of_mul_eq_mul_left hs_pos heq_m
      omega
    simp only [hnot_ge, hnot_step, ↓reduceIte, Nat.mul_sub]
    omega

/-- **Теорема 2 (Многошаговое ультраметрическое растяжение `hyperIter_cylinder_dist_law`):**
    Если орбиты $x$ и $y$ идут по одному маршруту в канторовом цилиндре на протяжении $t$
    гипершагов ($\forall i < t,\; H_K^i(x) \bmod 2^K = H_K^i(y) \bmod 2^K$), то
    $$2^{t \cdot K} \cdot |H_K^t(x) - H_K^t(y)| = 3^{S_t(x)} \cdot |x - y|.$$ -/
theorem hyperIter_cylinder_dist_law (K : Nat) (hK : K ≥ 1) : ∀ (t x y : Nat),
    (∀ i < t, (hyperIter K i x) % (2 ^ K) = (hyperIter K i y) % (2 ^ K)) →
    (2 ^ (t * K)) * natDist (hyperIter K t x) (hyperIter K t y) =
      (3 ^ pathOddSum K t x) * natDist x y
  | 0, x, y, _ => by simp [hyperIter, pathOddSum]
  | t + 1, x, y, hsame => by
      dsimp only [hyperIter, pathOddSum]
      have h0 : x % (2 ^ K) = y % (2 ^ K) := hsame 0 (Nat.zero_lt_succ t)
      have htail : ∀ i < t, (hyperIter K i (hyperStep K x)) % (2 ^ K) =
          (hyperIter K i (hyperStep K y)) % (2 ^ K) := fun i hi =>
        hsame (i + 1) (Nat.succ_lt_succ hi)
      have ih := hyperIter_cylinder_dist_law K hK t (hyperStep K x) (hyperStep K y) htail
      have hstep := hyperStep_same_tile_dist K x y h0
      have hexp : (t + 1) * K = K + t * K := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [hexp, Nat.pow_add, Nat.mul_assoc, ih, ← Nat.mul_assoc, Nat.mul_comm (2 ^ K),
          Nat.mul_assoc, hstep, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm]

/-- **Теорема 3 (Жёсткий предел 2-адической точности в цилиндре `cylinder_precision_burnout_bound`):**
    Если $x \neq y$, то число шагов $t$, на протяжении которых $x$ и $y$ остаются
    в одном $K$-битном цилиндре, **строго ограничено** делимостью и неравенством:
    $$2^{t \cdot K} \mid |x - y| \quad\text{и}\quad 2^{t \cdot K} \le |x - y|.$$ -/
theorem cylinder_precision_burnout_bound (K t x y : Nat) (hK : K ≥ 1) (hne : x ≠ y)
    (hsame : ∀ i < t, (hyperIter K i x) % (2 ^ K) = (hyperIter K i y) % (2 ^ K)) :
    2 ^ (t * K) ∣ natDist x y ∧ 2 ^ (t * K) ≤ natDist x y := by
  have hlaw := hyperIter_cylinder_dist_law K hK t x y hsame
  have hdvd_prod : 2 ^ (t * K) ∣ (3 ^ pathOddSum K t x) * natDist x y :=
    ⟨natDist (hyperIter K t x) (hyperIter K t y), hlaw.symm⟩
  have hcop : Nat.Coprime (2 ^ (t * K)) (3 ^ pathOddSum K t x) :=
    coprime_pow2_pow3 (t * K) (pathOddSum K t x)
  have hdvd : 2 ^ (t * K) ∣ natDist x y := hcop.dvd_of_dvd_mul_left hdvd_prod
  have hpos : natDist x y > 0 := by
    dsimp only [natDist]
    by_cases hge : x ≥ y
    · simp only [hge, ↓reduceIte]; omega
    · simp only [hge, ↓reduceIte]; omega
  exact ⟨hdvd, Nat.le_of_dvd hpos hdvd⟩

def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " ТЕОРЕМЫ УЛЬТРАМЕТРИЧЕСКОГО РАСТЯЖЕНИЯ (q01__CantorShift.f097t__UltrametricDynamics)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println "  • hyperStep_same_tile_dist          : 2^K · |H_K(x) - H_K(y)| = 3^s · |x - y|  [ОК]"
  IO.println "  • hyperIter_cylinder_dist_law       : 2^(tK) · |H_K^t(x) - H_K^t(y)| = 3^S · |x - y| [ОК]"
  IO.println "  • cylinder_precision_burnout_bound  : 2^(tK) ∣ |x - y|  и  2^(tK) ≤ |x - y|      [ОК]"

end CollatzRemake.q01__CantorShift.f097t__UltrametricDynamics
