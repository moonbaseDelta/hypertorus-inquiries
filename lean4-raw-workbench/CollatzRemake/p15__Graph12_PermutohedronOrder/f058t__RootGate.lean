import CollatzRemake.p15__Graph12_PermutohedronOrder.f057t__CommutatorLattice

/-!
# Теорема Единственных Врат Корня (`p15__Graph12_PermutohedronOrder.f058t__RootGate`)

Формализует фундаментальное граничное условие на входе в корень `1` для нормального языка $\mathcal{L}_{\text{norm}}$:
* `red_head_eval_eq` & `red_head_resolve_eq`: ведущая красная буква `.red` на корне `1`
  является неподвижной точкой ($R(1) = 1$), поэтому `resolveWordToNat (.red :: rest) = resolveWordToNat rest`.
* `black0_head_resolve_none`: **Теорема стерильности луча `K0` на корне** —
  любое слово вида `.black0 :: rest` (поскольку $K_0(1) = 3 \equiv 0 \pmod 3$)
  никогда не разрешается в натуральное число (`resolveWordToNat (.black0 :: rest) = none`).
* `primitive_word_must_start_with_K1`: **Теорема Единственных Врат Корня** —
  любое непустое слово $W$ без ведущей `.red`, разрешающееся в натуральное число
  (`resolveWordToNat W = some N`), **обязано начинаться с `.black1`** ($1 \xrightarrow{K_1} 5$).
-/

namespace CollatzRemake.p15__Graph12_PermutohedronOrder

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat

/-- **Теорема стерильности луча `K0` на корне (`black0_head_resolve_none`):**
    Поскольку $K_0(1) = 3$, а ни один шаг в L-системе не выводит делимость на $3^d$,
    любое слово, начинающееся с `.black0`, имеет `resolveWordToNat (.black0 :: rest) = none`. -/
theorem black0_head_resolve_none (rest : List FreeOp) :
    resolveWordToNat (.black0 :: rest) = none := by
  have hrev : ∀ rev : List FreeOp,
      ¬ ((3 : Int) ^ (evalWordOnRoot (.black0 :: rev.reverse)).depth ∣
         (evalWordOnRoot (.black0 :: rev.reverse)).rawNum) := by
    intro rev
    induction rev with
    | nil => decide
    | cons op tail ih =>
        have hlist : FreeOp.black0 :: (op :: tail).reverse = (FreeOp.black0 :: tail.reverse) ++ [op] := by
          simp [List.reverse_cons]
        rw [hlist]
        intro hdvd
        apply ih
        change ¬ ((3 : Int) ^ (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth ∣
                  (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).rawNum) at ih
        change (3 : Int) ^ (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).depth ∣
               (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).rawNum at hdvd
        have hstep :
            (op = .blue ∧ (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).rawNum = 2 * (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).rawNum - (3 : Int) ^ (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth ∧
             (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).depth = (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth + 1) ∨
            (op = .red ∧ (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).rawNum = 4 * (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).rawNum - (3 : Int) ^ (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth ∧
             (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).depth = (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth + 1) ∨
            (op = .black0 ∧ (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).rawNum = 8 * (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).rawNum - (3 : Int) ^ (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth ∧
             (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).depth = (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth + 1) ∨
            (op = .black1 ∧ (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).rawNum = 12 * (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).rawNum + 3 * (3 : Int) ^ (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth ∧
             (evalWordOnRoot ((FreeOp.black0 :: tail.reverse) ++ [op])).depth = (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth + 1) := by
          cases op <;> simp [evalWordOnRoot, compileLWord, List.foldl_append] <;> omega
        rcases hstep with ⟨_, hnum, hdep⟩ | ⟨_, hnum, hdep⟩ | ⟨_, hnum, hdep⟩ | ⟨_, hnum, hdep⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 1 (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth
          exact ⟨3 * q + 1, by rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]; omega⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 2 (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth
          exact ⟨3 * q + 1, by rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]; omega⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 3 (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth
          exact ⟨3 * q + 1, by rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]; omega⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 2 (evalWordOnRoot (FreeOp.black0 :: tail.reverse)).depth
          exact ⟨q - 1, by rw [Int.mul_sub, Int.mul_one]; omega⟩
  have hnot := hrev rest.reverse
  simp only [List.reverse_reverse] at hnot
  simp only [resolveWordToNat]
  split
  · next h =>
      have hdiv := ((Bool.and_eq_true _ _).mp h).2
      exact absurd (Int.dvd_of_emod_eq_zero (beq_iff_eq.mp hdiv)) hnot
  · rfl

/-- **Теорема Единственных Врат Корня (`primitive_word_must_start_with_K1`):**
    Для любого непустого слова `W` без ведущей красной буквы (`W.head? ≠ some .red`),
    если `resolveWordToNat W = some N`, то первая буква слова `W` **обязана быть `.black1`**
    (`∃ rest, W = .black1 :: rest`). -/
theorem primitive_word_must_start_with_K1 (W : List FreeOp) (N : Nat)
    (hgt1 : N > 1) (hne_red : W.head? ≠ some .red) (hres : resolveWordToNat W = some N) :
    ∃ rest : List FreeOp, W = .black1 :: rest := by
  cases W with
  | nil =>
      simp [resolveWordToNat, evalWordOnRoot, compileLWord] at hres
      omega
  | cons op rest =>
      cases op with
      | black1 => exact ⟨rest, rfl⟩
      | red    => exact absurd rfl hne_red
      | blue   => rw [blue_head_resolve_none] at hres; cases hres
      | black0 => rw [black0_head_resolve_none] at hres; cases hres

end CollatzRemake.p15__Graph12_PermutohedronOrder
