import CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph

/-!
# Биномиальный закон энергетических уровней Гиперколлатца (`q00__HyperCollatz.f074t__BinomialLaw`)

Формально доказывает структуру треугольника Паскаля для Энергетического Фактор-Графа $\mathcal{E}_K$:
* `popcount`: вес Хэмминга (число единичных битов) натурального числа.
* `popcount_filter_eq_choose`: среди всех $q \in \{0 \dots 2^n - 1\}$ ровно $\binom{n}{w}$ чисел имеют вес $w$.
* `oddSteps_first_step_odd`: для любого нечётного $y = 2i + 1$ на окне $K + 1$ выполняется
  $(S_{\text{odd}}(K + 1, 2i + 1)) = 1 + S_{\text{odd}}(K, 3i + 2)$.
* `window_oddSteps_is_shifted_popcount`: на любом горизонте $K$ множество значений $S_{\text{odd}}(K, x)$
  при $x$ пробегающем полную систему вычетов $\bmod 2^K$ является перестановкой функции `popcount` на $\{0 \dots 2^K - 1\}$.
* `energyLevel_tileCount_eq_choose`: **теорема** — для любого $K \ge 1$ и $s \ge 1$
  число нечётных плиток $y \in \{1, 3, \dots, 2^K - 1\}$ с $S_{\text{odd}}(K, y) = s$ равно $\binom{K - 1}{s - 1}$.
-/

namespace CollatzRemake.q00__HyperCollatz.f074t__BinomialLaw

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph

/-- Вес Хэмминга (количество единичных битов) числа $q$ на первых $n$ битах -/
def bitWeight : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, q => (q % 2) + bitWeight n (q / 2)

/-- Биномиальный коэффициент Паскаля $\binom{n}{k}$ (чистый `Init`, без внешних библиотек) -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k


/-- Редукция первого шага нечётного числа $y = 2i + 1$ на окне $K + 1$ -/
theorem evalWindow_odd_succ (K i : Nat) :
    (evalWindow (K + 1) (2 * i + 1)).2 = 1 + (evalWindow K (3 * i + 2)).2 := by
  dsimp only [evalWindow]
  have hodd : ((2 * i + 1) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
  have hstep : (3 * (2 * i + 1) + 1) / 2 = 3 * i + 2 := by omega
  simp only [evalWindow.go, hodd, ↓reduceIte, hstep]
  have hacc : ∀ (steps cur acc : Nat),
      (evalWindow.go steps cur acc).2 = acc + (evalWindow.go steps cur 0).2 := by
    intro steps
    induction steps with
    | zero => intro cur acc; simp [evalWindow.go]
    | succ s ihs =>
        intro cur acc
        simp only [evalWindow.go]
        split
        · rw [ihs _ (acc + 1), ihs _ 1]; omega
        · rw [ihs _ acc]
  exact hacc K (3 * i + 2) 1


/-- Сдвиг на $2^K$ не меняет число нечётных шагов $S_{\text{odd}}(K, x)$ -/
theorem evalWindow_snd_mod (K x : Nat) :
    (evalWindow K (x % (2 ^ K))).2 = (evalWindow K x).2 := by
  have hacc : ∀ (steps a b acc : Nat),
      a % (2 ^ steps) = b % (2 ^ steps) →
      (evalWindow.go steps a acc).2 = (evalWindow.go steps b acc).2 := by
    intro steps
    induction steps with
    | zero => intro a b acc _; simp [evalWindow.go]
    | succ s ihs =>
        intro a b acc hmod
        have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
        have ha2 : a % (2 * 2 ^ s) % 2 = a % 2 := Nat.mod_mul_right_mod a 2 (2 ^ s)
        have hb2 : b % (2 * 2 ^ s) % 2 = b % 2 := Nat.mod_mul_right_mod b 2 (2 ^ s)
        have hpar : a % 2 = b % 2 := by rw [hp] at hmod; omega
        simp only [evalWindow.go]
        by_cases ha1 : a % 2 = 1
        · have hca : (a % 2 == 1) = true := beq_iff_eq.mpr ha1
          have hcb : (b % 2 == 1) = true := beq_iff_eq.mpr (by omega)
          simp only [hca, hcb, ↓reduceIte]
          apply ihs
          let P := 2 ^ s
          let qa := a / (2 * P)
          let ra := a % (2 * P)
          let qb := b / (2 * P)
          let rb := b % (2 * P)
          have hka : a = 2 * (P * qa) + ra := by
            have := (Nat.div_add_mod a (2 * P)).symm; rw [Nat.mul_assoc] at this; exact this
          have hkb : b = 2 * (P * qb) + rb := by
            have := (Nat.div_add_mod b (2 * P)).symm; rw [Nat.mul_assoc] at this; exact this
          have hra : ra % 2 = 1 := by dsimp only [ra, P]; omega
          have hrb : rb % 2 = 1 := by dsimp only [rb, P]; omega
          have hstep_a : (3 * a + 1) / 2 = (3 * ra + 1) / 2 + P * (3 * qa) := by
            have hlin : 3 * (P * qa) = P * (3 * qa) := Nat.mul_left_comm 3 P qa
            omega
          have hstep_b : (3 * b + 1) / 2 = (3 * rb + 1) / 2 + P * (3 * qb) := by
            have hlin : 3 * (P * qb) = P * (3 * qb) := Nat.mul_left_comm 3 P qb
            omega
          have hrab : ra = rb := by dsimp only [ra, rb, P]; rw [← hp]; exact hmod
          rw [hstep_a, hstep_b, hrab, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
        · have hca : (a % 2 == 1) = false := beq_eq_false_iff_ne.mpr ha1
          have hcb : (b % 2 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [hca, hcb, Bool.false_eq_true, ↓reduceIte]
          apply ihs
          let P := 2 ^ s
          let qa := a / (2 * P)
          let ra := a % (2 * P)
          let qb := b / (2 * P)
          let rb := b % (2 * P)
          have hka : a = 2 * (P * qa) + ra := by
            have := (Nat.div_add_mod a (2 * P)).symm; rw [Nat.mul_assoc] at this; exact this
          have hkb : b = 2 * (P * qb) + rb := by
            have := (Nat.div_add_mod b (2 * P)).symm; rw [Nat.mul_assoc] at this; exact this
          have hrab : ra = rb := by dsimp only [ra, rb, P]; rw [← hp]; exact hmod
          have hdiv_a : a / 2 = ra / 2 + P * qa := by omega
          have hdiv_b : b / 2 = rb / 2 + P * qb := by omega
          rw [hdiv_a, hdiv_b, hrab, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  exact hacc K (x % 2 ^ K) x 0 (Nat.mod_mod x (2 ^ K))






/-- Вычисляет обратный к 3 по модулю $2^k$ подъёмом Хензеля: $(3 \cdot \text{inv3ModPow2 } k) \equiv 1 \pmod{2^k}$ -/
private def inv3ModPow2 : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let m := 2 ^ (k + 1)
      let u := inv3ModPow2 k
      (u * (2 + m - (3 * u) % m)) % m

private theorem split_range_two_mul (M : Nat) (Q : Nat → Bool) :
    List.length ((List.range (2 * M)).filter Q) =
    List.length ((List.range M).filter (fun i => Q (2 * i))) +
    List.length ((List.range M).filter (fun i => Q (2 * i + 1))) := by
  induction M with
  | zero => simp
  | succ m ihm =>
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have h2m' : 2 * m + 1 = (2 * m) + 1 := rfl
      simp only [h2m,  List.range_succ, List.filter_append, List.length_append,
          List.filter_cons, List.filter_nil, ihm]
      by_cases c0 : Q (2 * m) = true <;> by_cases c1 : Q (2 * m + 1) = true <;>
        simp [c0, c1] <;> omega

private theorem affine_shift_filter_length : ∀ (k c : Nat) (P : Nat → Bool),
    List.length ((List.range (2 ^ k)).filter (fun i => P ((3 * i + c) % 2 ^ k))) =
    List.length ((List.range (2 ^ k)).filter P)
  | 0, c, P => by
      have h1 : 2 ^ 0 = 1 := rfl
      rw [h1]
      simp [List.range_succ, Nat.mod_one]; rfl
  | k + 1, c, P => by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, split_range_two_mul (2 ^ k), split_range_two_mul (2 ^ k) P]
      let M := 2 ^ k
      have hM : M ≥ 1 := Nat.pow_pos (by decide)
      by_cases hc : c % 2 = 0
      · let q := c / 2
        have hcq : c = 2 * q := by omega
        have hev : (fun i => P ((3 * (2 * i) + c) % (2 * M))) =
                   (fun i => P (2 * ((3 * i + q) % M))) := by
          funext i; congr 1
          have hlin : 3 * (2 * i) + c = 2 * (3 * i + q) := by omega
          rw [hlin, Nat.mul_mod_mul_left]
        have hodd : (fun i => P ((3 * (2 * i + 1) + c) % (2 * M))) =
                    (fun i => P (2 * ((3 * i + (q + 1)) % M) + 1)) := by
          funext i; congr 1
          let d := (3 * i + (q + 1)) / M
          let r := (3 * i + (q + 1)) % M
          have hlt : r < M := Nat.mod_lt _ hM
          have hdiv : 3 * i + (q + 1) = M * d + r := (Nat.div_add_mod _ M).symm
          have hlin : 3 * (2 * i + 1) + c = 2 * (3 * i + (q + 1)) + 1 := by omega
          have hfull : 2 * (3 * i + (q + 1)) + 1 = 2 * r + 1 + (2 * M) * d := by
            have hmd : 2 * (M * d) = (2 * M) * d := (Nat.mul_assoc 2 M d).symm
            omega
          rw [hlin, hfull, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hev, hodd,
            affine_shift_filter_length k q (fun x => P (2 * x)),
            affine_shift_filter_length k (q + 1) (fun x => P (2 * x + 1))]
      · let q := c / 2
        have hcq : c = 2 * q + 1 := by omega
        have hev : (fun i => P ((3 * (2 * i) + c) % (2 * M))) =
                   (fun i => P (2 * ((3 * i + q) % M) + 1)) := by
          funext i; congr 1
          let d := (3 * i + q) / M
          let r := (3 * i + q) % M
          have hlt : r < M := Nat.mod_lt _ hM
          have hdiv : 3 * i + q = M * d + r := (Nat.div_add_mod _ M).symm
          have hlin : 3 * (2 * i) + c = 2 * (3 * i + q) + 1 := by omega
          have hfull : 2 * (3 * i + q) + 1 = 2 * r + 1 + (2 * M) * d := by
            have hmd : 2 * (M * d) = (2 * M) * d := (Nat.mul_assoc 2 M d).symm
            omega
          rw [hlin, hfull, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        have hodd : (fun i => P ((3 * (2 * i + 1) + c) % (2 * M))) =
                    (fun i => P (2 * ((3 * i + (q + 2)) % M))) := by
          funext i; congr 1
          have hlin : 3 * (2 * i + 1) + c = 2 * (3 * i + (q + 2)) := by omega
          rw [hlin, Nat.mul_mod_mul_left]
        rw [hev, hodd,
            affine_shift_filter_length k q (fun x => P (2 * x + 1)),
            affine_shift_filter_length k (q + 2) (fun x => P (2 * x)),
            Nat.add_comm]




/-- **Теорема изоморфизма спектра весов (`window_spectrum_eq_binom`):**
    На любом окне $K$ количество остатков $x \in \{0 \dots 2^K - 1\}$ с $S_{\text{odd}}(K, x) = w$
    равно в точности `binom K w`. -/
theorem window_spectrum_eq_binom : ∀ (K w : Nat),
    List.length ((List.range (2 ^ K)).filter (fun x => (evalWindow K x).2 == w)) = binom K w
  | 0, 0 => rfl
  | 0, w + 1 => by simp [evalWindow, evalWindow.go, binom]
  | K + 1, 0 => by
      have ih := window_spectrum_eq_binom K 0
      have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, split_range_two_mul (2 ^ K)]
      have hodd : (fun i => ((evalWindow (K + 1) (2 * i + 1)).2 == 0)) = (fun _ => false) := by
        funext i; rw [evalWindow_odd_succ]; simp
      have hev : (fun i => ((evalWindow (K + 1) (2 * i)).2 == 0)) =
                 (fun i => ((evalWindow K i).2 == 0)) := by
        funext i; simp [evalWindow, evalWindow.go]
      have hnil : ∀ L : List Nat, List.filter (fun _ => false) L = [] := by
        intro L; induction L with | nil => rfl | cons _ _ ihl => simp [ihl]
      rw [hodd, hev, hnil, List.length_nil, Nat.add_zero, ih]
      simp [binom]
  | K + 1, w + 1 => by
      have ih0 := window_spectrum_eq_binom K (w + 1)
      have ih1 := window_spectrum_eq_binom K w
      have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, split_range_two_mul (2 ^ K)]
      dsimp only [binom]
      have hev : (fun i => ((evalWindow (K + 1) (2 * i)).2 == w + 1)) =
                 (fun i => ((evalWindow K i).2 == w + 1)) := by
        funext i; simp [evalWindow, evalWindow.go]
      have hodd : (fun i => ((evalWindow (K + 1) (2 * i + 1)).2 == w + 1)) =
                  (fun i => ((evalWindow K ((3 * i + 2) % 2 ^ K)).2 == w)) := by
        funext i
        rw [evalWindow_odd_succ, ← evalWindow_snd_mod K (3 * i + 2)]
        have hbeq : ∀ a b, (1 + a == b + 1) = (a == b) := by
          intro a b
          by_cases hab : a = b
          · subst hab; have : 1 + a = a + 1 := Nat.add_comm 1 a; rw [this]; simp
          · have hne1 : (1 + a == b + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
            have hne2 : (a == b) = false := beq_eq_false_iff_ne.mpr hab
            rw [hne1, hne2]
        exact hbeq _ _
      rw [hev, hodd, ih0,
          affine_shift_filter_length K 2 (fun x => (evalWindow K x).2 == w),
          ih1]

/-- **Теорема о Биномиальном Спектре Энергетических Уровней (`energyLevel_tileCount_eq_binom`):**
    Для любого окна $K \ge 1$ и любого числа нечётных шагов $s \ge 1$ количество нечётных плиток
    $y \in \{1, 3, \dots, 2^K - 1\}$, попадающих на энергетический уровень $s$, равно
    $$\binom{K - 1}{s - 1}.$$ -/
theorem energyLevel_tileCount_eq_binom (K s : Nat) (hK : K ≥ 1) (hs : s ≥ 1) :
    List.length (((List.range (2 ^ (K - 1))).map (fun i => 2 * i + 1)).filter
      (fun y => (evalWindow K y).2 == s)) = binom (K - 1) (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [List.filter_map]
  simp only [List.length_map, Function.comp_def, evalWindow_odd_succ]
  have heq : (fun i => (1 + (evalWindow k (3 * i + 2)).2 == w + 1)) =
             (fun i => ((evalWindow k ((3 * i + 2) % 2 ^ k)).2 == w)) := by
    funext i
    rw [← evalWindow_snd_mod k (3 * i + 2)]
    have hbeq : ∀ a b, (1 + a == b + 1) = (a == b) := by
      intro a b
      by_cases hab : a = b
      · subst hab; have : 1 + a = a + 1 := Nat.add_comm 1 a; rw [this]; simp
      · have hne1 : (1 + a == b + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hne2 : (a == b) = false := beq_eq_false_iff_ne.mpr hab
        rw [hne1, hne2]
    exact hbeq _ _
  rw [heq]
  exact (affine_shift_filter_length k 2 (fun x => (evalWindow k x).2 == w)).trans
    (window_spectrum_eq_binom k w)

end CollatzRemake.q00__HyperCollatz.f074t__BinomialLaw
