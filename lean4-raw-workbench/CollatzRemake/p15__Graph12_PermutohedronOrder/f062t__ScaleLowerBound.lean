import CollatzRemake.p15__Graph12_PermutohedronOrder.f059t__BlueFreePermutohedron
import CollatzRemake.p15__Graph12_PermutohedronOrder.f061t__WindingCeiling
import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-!
# Теорема точной нижней границы беспрепятственного пермутоэдра (`p15__Graph12_PermutohedronOrder.f062t__ScaleLowerBound`)

Доказывает конструктивный алгебраический закон для любого выжившего слова
беспрепятственного подпермутоэдра $W \in \{R, K_0, K_1\}^*$ (`isBlueFreeWord W = true`,
`resolveWordToNat W = some N`, $N > 1$, $W.\text{head?} \neq \text{some } .red$):
* `pow2Exp W`: суммарный показатель двойки $a = c_B + 2 c_R + 3 c_{K_0} + 2 c_{K_1}$.
* `pow3Exp W`: суммарный показатель тройки $b = c_B + c_R + c_{K_0}$.
* `blueFree_step_preserves_margin`: **Точное сохранение задела $+3^b$** —
  инвариант $x \cdot 3^b \ge 2^a + 3^b$ сохраняется с точным равенством при шаге `.red`
  ($4(2^a + 3^b) - 3^b = 2^{a+2} + 3^{b+1}$) и со строгим усилением при шагах `.black0` и `.black1`.
* `blueFree_exact_lower_bound`: **теорема точной нижней границы** —
  для любого примитивного беспрепятственного слова $W$ с `resolveWordToNat W = some N` ($N > 1$)
  выполняется
  $$N \cdot 3^{\text{pow3Exp } W} \ge 2^{\text{pow2Exp } W} + 3^{\text{pow3Exp } W}.$$
-/

namespace CollatzRemake.p15__Graph12_PermutohedronOrder

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p13__Graph10_MergeUltrametric
open CollatzRemake.p15__Graph12_PermutohedronOrder
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-- Суммарный показатель степени двойки $a(W) = c_B + 2 c_R + 3 c_{K_0} + 2 c_{K_1}$ -/
def pow2Exp : List FreeOp → Nat
  | [] => 0
  | .blue :: rest   => 1 + pow2Exp rest
  | .red :: rest    => 2 + pow2Exp rest
  | .black0 :: rest => 3 + pow2Exp rest
  | .black1 :: rest => 2 + pow2Exp rest

/-- Суммарный показатель степени тройки $b(W) = c_B + c_R + c_{K_0}$ -/
def pow3Exp : List FreeOp → Nat
  | [] => 0
  | .blue :: rest   => 1 + pow3Exp rest
  | .red :: rest    => 1 + pow3Exp rest
  | .black0 :: rest => 1 + pow3Exp rest
  | .black1 :: rest => pow3Exp rest

theorem pow2Exp_append (P S : List FreeOp) : pow2Exp (P ++ S) = pow2Exp P + pow2Exp S := by
  induction P with
  | nil => simp [pow2Exp]
  | cons op rest ih =>
      cases op <;> simp [pow2Exp, ih] <;> omega

theorem pow3Exp_append (P S : List FreeOp) : pow3Exp (P ++ S) = pow3Exp P + pow3Exp S := by
  induction P with
  | nil => simp [pow3Exp]
  | cons op rest ih =>
      cases op <;> simp [pow3Exp, ih] <;> omega

private theorem local_int_ofNat_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction b with
  | zero => simp
  | succ n ih =>
      have hs : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := rfl
      rw [Nat.mul_succ, hs, Int.mul_add, Int.mul_one, ← ih]
      omega

private theorem int_pow3_cast : ∀ (d : Nat), ((3 ^ d : Nat) : Int) = (3 : Int) ^ d
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ, Int.pow_succ, local_int_ofNat_mul, int_pow3_cast n] ; rfl

private theorem not_dvd_pow3_append (Q : List FreeOp)
    (hnot : ¬ ((3 : Int) ^ (evalWordOnRoot Q).depth ∣ (evalWordOnRoot Q).rawNum)) :
    ∀ (tail : List FreeOp),
    ¬ ((3 : Int) ^ (evalWordOnRoot (Q ++ tail)).depth ∣ (evalWordOnRoot (Q ++ tail)).rawNum) := by
  have hrev : ∀ rev : List FreeOp,
      ¬ ((3 : Int) ^ (evalWordOnRoot (Q ++ rev.reverse)).depth ∣
         (evalWordOnRoot (Q ++ rev.reverse)).rawNum) := by
    intro rev
    induction rev with
    | nil => simpa using hnot
    | cons op tail ih =>
        have hlist : Q ++ (op :: tail).reverse = (Q ++ tail.reverse) ++ [op] := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hlist]
        intro hdvd
        apply ih
        have hstep :
            (op = .blue ∧ (evalWordOnRoot ((Q ++ tail.reverse) ++ [op])).rawNum = 2 * (evalWordOnRoot (Q ++ tail.reverse)).rawNum - (3 : Int) ^ (evalWordOnRoot (Q ++ tail.reverse)).depth ∧
             (evalWordOnRoot ((Q ++ tail.reverse) ++ [op])).depth = (evalWordOnRoot (Q ++ tail.reverse)).depth + 1) ∨
            (op = .red ∧ (evalWordOnRoot ((Q ++ tail.reverse) ++ [op])).rawNum = 4 * (evalWordOnRoot (Q ++ tail.reverse)).rawNum - (3 : Int) ^ (evalWordOnRoot (Q ++ tail.reverse)).depth ∧
             (evalWordOnRoot ((Q ++ tail.reverse) ++ [op])).depth = (evalWordOnRoot (Q ++ tail.reverse)).depth + 1) ∨
            (op = .black0 ∧ (evalWordOnRoot ((Q ++ tail.reverse) ++ [op])).rawNum = 8 * (evalWordOnRoot (Q ++ tail.reverse)).rawNum - (3 : Int) ^ (evalWordOnRoot (Q ++ tail.reverse)).depth ∧
             (evalWordOnRoot ((Q ++ tail.reverse) ++ [op])).depth = (evalWordOnRoot (Q ++ tail.reverse)).depth + 1) ∨
            (op = .black1 ∧ (evalWordOnRoot ((Q ++ tail.reverse) ++ [op])).rawNum = 12 * (evalWordOnRoot (Q ++ tail.reverse)).rawNum + 3 * (3 : Int) ^ (evalWordOnRoot (Q ++ tail.reverse)).depth ∧
             (evalWordOnRoot ((Q ++ tail.reverse) ++ [op])).depth = (evalWordOnRoot (Q ++ tail.reverse)).depth + 1) := by
          cases op <;> simp [evalWordOnRoot, compileLWord, List.foldl_append] <;> omega
        rcases hstep with ⟨_, hnum, hdep⟩ | ⟨_, hnum, hdep⟩ | ⟨_, hnum, hdep⟩ | ⟨_, hnum, hdep⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 1 (evalWordOnRoot (Q ++ tail.reverse)).depth
          exact ⟨3 * q + 1, by rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]; omega⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 2 (evalWordOnRoot (Q ++ tail.reverse)).depth
          exact ⟨3 * q + 1, by rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]; omega⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 3 (evalWordOnRoot (Q ++ tail.reverse)).depth
          exact ⟨3 * q + 1, by rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]; omega⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 2 (evalWordOnRoot (Q ++ tail.reverse)).depth
          exact ⟨q - 1, by rw [Int.mul_sub, Int.mul_one]; omega⟩
  intro tail
  simpa using hrev tail.reverse

-- private theorem resolveWordToNat_append_of_not_dvd (Q tail : List FreeOp)
--     (hnot : ¬ (((3 ^ (evalWordOnRoot Q).depth : Nat) : Int) ∣ (evalWordOnRoot Q).rawNum)) :
--     resolveWordToNat (Q ++ tail) = none := by
--   have hnot' := not_dvd_pow3_append Q hnot tail
--   simp only [resolveWordToNat]
--   split
--   · next h =>
--       have hdiv := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).2
--       exact absurd (Int.dvd_of_emod_eq_zero hdiv) hnot'
--   · rfl
private theorem resolveWordToNat_append_of_not_dvd (Q tail : List FreeOp)
    (hnot : ¬ ((3 : Int) ^ (evalWordOnRoot Q).depth ∣ (evalWordOnRoot Q).rawNum)) :
    resolveWordToNat (Q ++ tail) = none := by
  have hnot' := not_dvd_pow3_append Q hnot tail
  simp only [resolveWordToNat]
  split
  · next h =>
      have hdiv := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).2
      rw [int_pow3_cast] at hdiv
      exact absurd (Int.dvd_of_emod_eq_zero hdiv) hnot'
  · rfl

private theorem not_dvd_pow3_append_R_of_mod_ne_zero (P : List FreeOp) (x : Nat)
    (hP : resolveWordToNat P = some x) (hne : (4 * x - 1) % 3 ≠ 0) :
    ¬ ((3 : Int) ^ (evalWordOnRoot (P ++ [.red])).depth ∣ (evalWordOnRoot (P ++ [.red])).rawNum) := by
  simp only [resolveWordToNat] at hP
  split at hP
  · next cP =>
      split at hP
      · have hposP : (evalWordOnRoot P).rawNum > 0 :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp cP).1
        have hdivP : (evalWordOnRoot P).rawNum % ((3 ^ (evalWordOnRoot P).depth : Nat) : Int) = 0 :=
          beq_iff_eq.mp ((Bool.and_eq_true _ _).mp cP).2
        rw [int_pow3_cast] at hdivP
        cases hP
        obtain ⟨qP, hqP⟩ := Int.dvd_of_emod_eq_zero hdivP
        have h3pos : (3 : Int) ^ (evalWordOnRoot P).depth > 0 := by
          rw [← int_pow3_cast]; have : (3 ^ (evalWordOnRoot P).depth : Nat) > 0 := Nat.pow_pos (by decide); omega
        have hx_eq : (((evalWordOnRoot P).rawNum / ((3 ^ (evalWordOnRoot P).depth : Nat) : Int)).toNat : Int) = qP := by
          rw [int_pow3_cast, hqP, Int.mul_ediv_cancel_left _ (by omega)]
          rw [hqP] at hposP
          have hqp_nn : qP ≥ 0 := Int.nonneg_of_mul_nonneg_right (by omega) h3pos
          omega
        intro hdvdR
        have hstep : (evalWordOnRoot (P ++ [.red])).rawNum =
            4 * (evalWordOnRoot P).rawNum - (3 : Int) ^ (evalWordOnRoot P).depth ∧
            (evalWordOnRoot (P ++ [.red])).depth = (evalWordOnRoot P).depth + 1 := by
          simp [evalWordOnRoot, compileLWord, List.foldl_append]; omega
        rw [hstep.1, hstep.2, hqP, Int.pow_succ] at hdvdR
        obtain ⟨qR, hqR⟩ := hdvdR
        have hcan : (4 * qP - 1) * (3 : Int) ^ (evalWordOnRoot P).depth =
            (3 * qR) * (3 : Int) ^ (evalWordOnRoot P).depth := by
          rw [Int.sub_mul, Int.one_mul, Int.mul_assoc 4, Int.mul_comm qP _,
              hqR, Int.mul_assoc, Int.mul_left_comm ((3 : Int) ^ (evalWordOnRoot P).depth) 3 qR]; rw [Int.mul_assoc 3 qR _, Int.mul_comm qR _];
        have h4q : 4 * qP - 1 = 3 * qR := Int.eq_of_mul_eq_mul_right (by omega) hcan
        omega
      · cases hP
  · cases hP

private theorem not_dvd_pow3_append_K0_of_mod_ne_zero (P : List FreeOp) (x : Nat)
    (hP : resolveWordToNat P = some x) (hne : (8 * x - 1) % 3 ≠ 0) :
    ¬ ((3 : Int) ^ (evalWordOnRoot (P ++ [.black0])).depth ∣ (evalWordOnRoot (P ++ [.black0])).rawNum) := by
  simp only [resolveWordToNat] at hP
  split at hP
  · next cP =>
      split at hP
      · have hposP : (evalWordOnRoot P).rawNum > 0 :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp cP).1
        have hdivP : (evalWordOnRoot P).rawNum % ((3 ^ (evalWordOnRoot P).depth : Nat) : Int) = 0 :=
          beq_iff_eq.mp ((Bool.and_eq_true _ _).mp cP).2
        rw [int_pow3_cast] at hdivP
        cases hP
        obtain ⟨qP, hqP⟩ := Int.dvd_of_emod_eq_zero hdivP
        have h3pos : (3 : Int) ^ (evalWordOnRoot P).depth > 0 := by
          rw [← int_pow3_cast]; have : (3 ^ (evalWordOnRoot P).depth : Nat) > 0 := Nat.pow_pos (by decide); omega
        have hx_eq : (((evalWordOnRoot P).rawNum / ((3 ^ (evalWordOnRoot P).depth : Nat) : Int)).toNat : Int) = qP := by
          rw [int_pow3_cast, hqP, Int.mul_ediv_cancel_left _ (by omega)]
          rw [hqP] at hposP
          have hqp_nn : qP ≥ 0 := Int.nonneg_of_mul_nonneg_right (by omega) h3pos
          omega
        intro hdvdK
        have hstep : (evalWordOnRoot (P ++ [.black0])).rawNum =
            8 * (evalWordOnRoot P).rawNum - (3 : Int) ^ (evalWordOnRoot P).depth ∧
            (evalWordOnRoot (P ++ [.black0])).depth = (evalWordOnRoot P).depth + 1 := by
          simp [evalWordOnRoot, compileLWord, List.foldl_append]; omega
        rw [hstep.1, hstep.2, hqP, Int.pow_succ] at hdvdK
        obtain ⟨qK, hqK⟩ := hdvdK
        have hcan : (8 * qP - 1) * (3 : Int) ^ (evalWordOnRoot P).depth =
            (3 * qK) * (3 : Int) ^ (evalWordOnRoot P).depth := by
          rw [Int.sub_mul, Int.one_mul, Int.mul_assoc 8, Int.mul_comm qP _,
              hqK, Int.mul_assoc, Int.mul_left_comm ((3 : Int) ^ (evalWordOnRoot P).depth) 3 qK]; rw [Int.mul_assoc 3 qK _, Int.mul_comm qK _];
        have h8q : 8 * qP - 1 = 3 * qK := Int.eq_of_mul_eq_mul_right (by omega) hcan
        omega
      · cases hP
  · cases hP




section FastMargin

attribute [local irreducible] resolveWordToNat

/-- **Индуктивный инвариант задела $+3^b$ вдоль любого беспрепятственного хвоста `rest`** -/
theorem blueFree_tail_preserves_margin (rest : List FreeOp) : ∀ (P : List FreeOp) (x N : Nat),
    isBlueFreeWord rest = true →
    resolveWordToNat P = some x →
    x * 3 ^ pow3Exp P ≥ 2 ^ pow2Exp P + 3 ^ pow3Exp P →
    resolveWordToNat (P ++ rest) = some N →
    N * 3 ^ pow3Exp (P ++ rest) ≥ 2 ^ pow2Exp (P ++ rest) + 3 ^ pow3Exp (P ++ rest) := by
  induction rest with
  | nil =>
      intro P x N _ hresP hinv hresAll
      simp only [List.append_nil] at hresAll ⊢
      rw [hresP] at hresAll
      cases hresAll
      exact hinv
  | cons op tail ih =>
      intro P x N hbf hresP hinv hresAll
      have hx_pos : x ≥ 1 := by
        cases x with
        | zero => simp at hinv
        | succ _ => omega
      have hresAll' : resolveWordToNat ((P ++ [op]) ++ tail) = some N := by
        simpa [List.append_assoc] using hresAll
      cases op with
      | blue => simp [isBlueFreeWord] at hbf
      | red =>
          simp only [isBlueFreeWord] at hbf
          rcases (by omega : x % 3 = 1 ∨ (4 * x - 1) % 3 ≠ 0) with hmod3 | hne
          · have hstep : resolveWordToNat (P ++ [.red]) = some ((4 * x - 1) / 3) :=
              resolveWordToNat_append_R P x hresP hmod3
            have hdiv3 : 3 * ((4 * x - 1) / 3) = 4 * x - 1 := by omega
            have hinv_next : ((4 * x - 1) / 3) * 3 ^ pow3Exp (P ++ [.red]) ≥
                2 ^ pow2Exp (P ++ [.red]) + 3 ^ pow3Exp (P ++ [.red]) := by
              rw [pow2Exp_append, pow3Exp_append]
              have hp2_r : pow2Exp [.red] = 2 := rfl
              have hp3_r : pow3Exp [.red] = 1 := rfl
              rw [hp2_r, hp3_r, Nat.pow_add, Nat.pow_add]
              have h2_2 : 2 ^ 2 = 4 := rfl
              have h3_1 : 3 ^ 1 = 3 := rfl
              rw [h2_2, h3_1]
              have hmul_assoc : ((4 * x - 1) / 3) * (3 ^ pow3Exp P * 3) =
                  (3 * ((4 * x - 1) / 3)) * 3 ^ pow3Exp P := by
                rw [Nat.mul_comm (3 ^ pow3Exp P) 3, ← Nat.mul_assoc, Nat.mul_comm ((4 * x - 1) / 3) 3]
              rw [hmul_assoc, hdiv3, Nat.sub_mul, Nat.one_mul]
              have h4x : 4 * x * 3 ^ pow3Exp P = 4 * (x * 3 ^ pow3Exp P) := Nat.mul_assoc 4 x _
              rw [h4x]
              omega
            have hfin := ih (P ++ [.red]) ((4 * x - 1) / 3) N hbf hstep hinv_next hresAll'; simp only [List.append_assoc, List.singleton_append] at hfin; exact hfin
          · have hnone := resolveWordToNat_append_of_not_dvd (P ++ [.red]) tail
              (not_dvd_pow3_append_R_of_mod_ne_zero P x hresP hne)
            rw [hnone] at hresAll'
            cases hresAll'
      | black0 =>
          simp only [isBlueFreeWord] at hbf
          rcases (by omega : x % 3 = 2 ∨ (8 * x - 1) % 3 ≠ 0) with hmod3 | hne
          · have hstep : resolveWordToNat (P ++ [.black0]) = some ((8 * x - 1) / 3) :=
              resolveWordToNat_append_K0 P x hresP hmod3
            have hdiv3 : 3 * ((8 * x - 1) / 3) = 8 * x - 1 := by omega
            have hinv_next : ((8 * x - 1) / 3) * 3 ^ pow3Exp (P ++ [.black0]) ≥
                2 ^ pow2Exp (P ++ [.black0]) + 3 ^ pow3Exp (P ++ [.black0]) := by
              rw [pow2Exp_append, pow3Exp_append]
              have hp2_k0 : pow2Exp [.black0] = 3 := rfl
              have hp3_k0 : pow3Exp [.black0] = 1 := rfl
              rw [hp2_k0, hp3_k0, Nat.pow_add, Nat.pow_add]
              have h2_3 : 2 ^ 3 = 8 := rfl
              have h3_1 : 3 ^ 1 = 3 := rfl
              rw [h2_3, h3_1]
              have hmul_assoc : ((8 * x - 1) / 3) * (3 ^ pow3Exp P * 3) =
                  (3 * ((8 * x - 1) / 3)) * 3 ^ pow3Exp P := by
                rw [Nat.mul_comm (3 ^ pow3Exp P) 3, ← Nat.mul_assoc, Nat.mul_comm ((8 * x - 1) / 3) 3]
              rw [hmul_assoc, hdiv3, Nat.sub_mul, Nat.one_mul]
              have h8x : 8 * x * 3 ^ pow3Exp P = 8 * (x * 3 ^ pow3Exp P) := Nat.mul_assoc 8 x _
              rw [h8x]
              omega
            have hfin := ih (P ++ [.black0]) ((8 * x - 1) / 3) N hbf hstep hinv_next hresAll'; simp only [List.append_assoc, List.singleton_append] at hfin; exact hfin
          · have hnone := resolveWordToNat_append_of_not_dvd (P ++ [.black0]) tail
              (not_dvd_pow3_append_K0_of_mod_ne_zero P x hresP hne)
            rw [hnone] at hresAll'
            cases hresAll'
      | black1 =>
          simp only [isBlueFreeWord] at hbf
          have hstep : resolveWordToNat (P ++ [.black1]) = some (4 * x + 1) :=
            resolveWordToNat_append_K1 P x hresP
          have hinv_next : (4 * x + 1) * 3 ^ pow3Exp (P ++ [.black1]) ≥
              2 ^ pow2Exp (P ++ [.black1]) + 3 ^ pow3Exp (P ++ [.black1]) := by
            rw [pow2Exp_append, pow3Exp_append]
            have hp2_k1 : pow2Exp [.black1] = 2 := rfl
            have hp3_k1 : pow3Exp [.black1] = 0 := rfl
            rw [hp2_k1, hp3_k1, Nat.add_zero, Nat.pow_add (2 : Nat)]
            have h2_2 : 2 ^ 2 = 4 := rfl
            rw [h2_2, Nat.add_mul, Nat.one_mul]
            have h4x : 4 * x * 3 ^ pow3Exp P = 4 * (x * 3 ^ pow3Exp P) := Nat.mul_assoc 4 x _
            simp only [Nat.add_zero] at *
            calc 2 ^ pow2Exp P * 4 + 3 ^ pow3Exp P
                ≤ 4 * (2 ^ pow2Exp P + 3 ^ pow3Exp P) + 3 ^ pow3Exp P := by
                    rw [Nat.mul_add, Nat.mul_comm 4 (2 ^ pow2Exp P)]
                    omega
              _ ≤ 4 * (x * 3 ^ pow3Exp P) + 3 ^ pow3Exp P := by
                    exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 hinv) _
              _ = 4 * x * 3 ^ pow3Exp P + 3 ^ pow3Exp P := by
                    rw [Nat.mul_assoc]
          have hfin := ih (P ++ [.black1]) (4 * x + 1) N hbf hstep hinv_next hresAll'; simp only [List.append_assoc, List.singleton_append] at hfin; exact hfin

end FastMargin


/-- **Теорема точной нижней границы беспрепятственного пермутоэдра (`blueFree_exact_lower_bound`):**
    Для любого примитивного слова $W \in \{R, K_0, K_1\}^*$ (`isBlueFreeWord W = true`, $W.\text{head?} \neq \text{some } .red$),
    порождающего $N > 1$ (`resolveWordToNat W = some N`), выполняется точное неравенство
    $$N \cdot 3^{\text{pow3Exp } W} \ge 2^{\text{pow2Exp } W} + 3^{\text{pow3Exp } W}.$$ -/
theorem blueFree_exact_lower_bound (W : List FreeOp) (N : Nat)
    (hgt1 : N > 1) (hne_red : W.head? ≠ some .red)
    (hbf : isBlueFreeWord W = true) (hres : resolveWordToNat W = some N) :
    N * 3 ^ pow3Exp W ≥ 2 ^ pow2Exp W + 3 ^ pow3Exp W := by
  obtain ⟨rest, hW⟩ := primitive_word_must_start_with_K1 W N hgt1 hne_red hres
  subst hW
  simp only [isBlueFreeWord] at hbf
  have hbase_res : resolveWordToNat [.black1] = some 5 := by decide
  have hbase_inv : 5 * 3 ^ pow3Exp [.black1] ≥ 2 ^ pow2Exp [.black1] + 3 ^ pow3Exp [.black1] := by decide
  have hcons : FreeOp.black1 :: rest = [.black1] ++ rest := rfl
  rw [hcons] at hres ⊢
  exact blueFree_tail_preserves_margin rest [.black1] 5 N hbf hbase_res hbase_inv hres

end CollatzRemake.p15__Graph12_PermutohedronOrder
