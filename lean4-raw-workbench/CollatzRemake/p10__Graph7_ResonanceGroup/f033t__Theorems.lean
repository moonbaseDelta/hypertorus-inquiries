import CollatzRemake.p10__Graph7_ResonanceGroup.f031d__Defs
import CollatzRemake.p09__Graph6_Permutohedron.f030t__Theorems

/-!
# Теоремы действия кристаллографической группы резонансов (`p10__Graph7_ResonanceGroup.Theorems`)

Доказывает универсальную инвариантность целочисленного сечения $3^d \mid S(w)$
под действием произвольного валидного резонансного оператора $g \in \text{ResonanceOp}$:
* При замене подслова $P \mapsto Q$ на позиции `pos` числитель $S(w)$ сдвигается
  на величину $\text{jump} \cdot 3^{\text{pos} + L} \cdot A_{\text{tail}}$.
-/

namespace CollatzRemake.p10__Graph7_ResonanceGroup.f033t__Theorems

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p09__Graph6_Permutohedron
open CollatzRemake.p09__Graph6_Permutohedron.f030t__Theorems
open CollatzRemake.p10__Graph7_ResonanceGroup

/-- Лемма сдвига глубины для `explicitCoeffB`:
    $\text{explicitCoeffB } w\; d = 3^d \cdot \text{explicitCoeffB } w\; 0$. -/
theorem explicitCoeffB_shift_depth (w : List FreeOp) (d : Nat) :
    explicitCoeffB w d = ((3 ^ d : Nat) : Int) * explicitCoeffB w 0 := by
  induction w generalizing d with
  | nil => unfold explicitCoeffB; simp
  | cons op rest ih =>
      unfold explicitCoeffB
      dsimp only [Nat.zero_add]
      rw [ih (d + 1), ih 1]
      have hp0 : ((3 ^ 0 : Nat) : Int) = 1 := rfl
      have hp1 : ((3 ^ 1 : Nat) : Int) = 3 := rfl
      have hpd : ((3 ^ (d + 1) : Nat) : Int) = ((3 ^ d : Nat) : Int) * 3 := by
        rw [Nat.pow_succ]; push_cast; rfl
      rw [hp0, hp1, hpd]
      generalize ((3 ^ d : Nat) : Int) = p3d
      generalize (compileLWord rest).coeffA = A_r
      generalize explicitCoeffB rest 0 = B_r
      generalize opDelta op = del
      simp only [Int.mul_add, Int.mul_assoc, Int.one_mul]
      have hc : del * (p3d * A_r) = p3d * (del * A_r) := Int.mul_left_comm _ _ _
      omega

/-- Вспомогательная лемма глубины `(ws.foldl stepWordForm a).depth = a.depth + ws.length` -/
theorem foldl_stepWordForm_depth (ws : List FreeOp) (a : LWordForm) :
    (ws.foldl stepWordForm a).depth = a.depth + ws.length := by
  induction ws generalizing a with
  | nil => simp
  | cons op rs ih =>
      dsimp only [List.foldl_cons, List.length_cons]
      rw [ih]
      cases op <;> unfold stepWordForm <;> dsimp only <;> omega

/-- **Универсальная лемма замены блока в слове (`wordSumS_block_replace`).** -/
theorem wordSumS_block_replace (u p q v : List FreeOp) (len : Nat) (jump : Int)
    (hpq_len : p.length = q.length)
    (hA_eq : (compileLWord p).coeffA = (compileLWord q).coeffA)
    (hB_diff : (compileLWord q).coeffB - (compileLWord p).coeffB = jump * ((3 ^ len : Nat) : Int)) :
    wordSumS (u ++ q ++ v) - wordSumS (u ++ p ++ v) =
    jump * ((3 ^ (u.length + len) : Nat) : Int) * (compileLWord v).coeffA := by
  unfold wordSumS
  simp only [compileLWord_append]
  have h_res1 := foldl_stepWordForm_eq v (q.foldl stepWordForm (compileLWord u))
  have h_res2 := foldl_stepWordForm_eq v (p.foldl stepWordForm (compileLWord u))
  rw [h_res1.1, h_res1.2, h_res2.1, h_res2.2]
  rw [foldl_stepWordForm_depth q, foldl_stepWordForm_depth p, ← hpq_len]
  have h_uq := foldl_stepWordForm_eq q (compileLWord u)
  have h_up := foldl_stepWordForm_eq p (compileLWord u)
  rw [h_uq.1, h_uq.2, h_up.1, h_up.2]
  rw [← hA_eq]
  rw [explicitCoeffB_shift_depth q, explicitCoeffB_shift_depth p, compileLWord_depth_eq]
  rw [compileLWord_coeffB_eq_explicitB q, compileLWord_coeffB_eq_explicitB p] at hB_diff
  have hpow_split : ((3 ^ (u.length + len) : Nat) : Int) =
                    ((3 ^ u.length : Nat) : Int) * ((3 ^ len : Nat) : Int) := by
    rw [Nat.pow_add]; push_cast; rfl
  rw [hpow_split]
  generalize (compileLWord u).coeffA = Au at *
  generalize (compileLWord u).coeffB = Bu at *
  generalize (compileLWord p).coeffA = Ap at *
  generalize explicitCoeffB p 0 = Bp at *
  generalize explicitCoeffB q 0 = Bq at *
  generalize (compileLWord v).coeffA = Av at *
  generalize ((3 ^ u.length : Nat) : Int) = p3u at *
  generalize ((3 ^ len : Nat) : Int) = p3l at *
  have hBq_eq : Bq = Bp + jump * p3l := by omega
  rw [hBq_eq]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  have h_comm : p3u * (jump * (p3l * Av)) = jump * (p3u * (p3l * Av)) := Int.mul_left_comm _ _ _
  omega



/-- **ТЕОРЕМА УРОВНЯ 7 (`resonanceOp_step_formula`).**
Применение любого валидного резонансного оператора $g \in \text{ResonanceOp}$ к слову $w$
на корректной позиции `pos` (`pos + g.len ≤ w.length`, `rewriteAt w g.lhs g.rhs pos = some w'`)
сдвигает числитель $S(w)$ по точному закону:
$$S(w') - S(w) = g.\text{jump} \cdot 3^{\text{pos} + g.\text{len}} \cdot A_{w.\text{drop}(\text{pos} + g.\text{len})}$$ -/
theorem resonanceOp_step_formula (g : ResonanceOp) (hg : g.isValid = true)
    (w w' : List FreeOp) (pos : Nat) (hpos : pos + g.len ≤ w.length)
    (hrew : rewriteAt w g.lhs g.rhs pos = some w') :
    wordSumS w' - wordSumS w =
    g.jump * ((3 ^ (pos + g.len) : Nat) : Int) * (compileLWord (w.drop (pos + g.len))).coeffA := by
  unfold ResonanceOp.isValid at hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨⟨hlenL, hlenR⟩, hA_eq⟩, hB_diff⟩ := hg
  unfold rewriteAt at hrew
  dsimp only at hrew
  split at hrew
  · rename_i hmatch
    rw [beq_iff_eq] at hmatch
    split at hrew
    · injection hrew with hw'
      rw [← hw']
      have h_drop_eq : (w.drop pos).drop g.lhs.length = w.drop (pos + g.len) := by
        rw [List.drop_drop, hlenL]
      have hw_split : w = w.take pos ++ g.lhs ++ w.drop (pos + g.len) := by
        have h1 : w = w.take pos ++ w.drop pos := (List.take_append_drop pos w).symm
        have h2 : w.drop pos = (w.drop pos).take g.lhs.length ++ (w.drop pos).drop g.lhs.length :=
          (List.take_append_drop g.lhs.length (w.drop pos)).symm
        rw [hmatch, h_drop_eq] at h2
        rw [h2, ← List.append_assoc] at h1
        exact h1
      have h_take_len : (w.take pos).length = pos := List.length_take_of_le (by omega)
      rw [h_drop_eq]
      have h_goal := wordSumS_block_replace (w.take pos) g.lhs g.rhs (w.drop (pos + g.len)) g.len g.jump
        (hlenL.trans hlenR.symm) hA_eq hB_diff
      rw [h_take_len] at h_goal
      have h_lhs : wordSumS w = wordSumS (w.take pos ++ g.lhs ++ w.drop (pos + g.len)) :=
        congrArg wordSumS hw_split
      rw [h_lhs]
      exact h_goal
    · simp at hrew
  · simp at hrew



/-! ### Блок 2: Стерильность входных фасет (`B`, `K0`) и замкнутость под действием группы -/

/-- Вспомогательная лемма: `3^d % 2 = 1` -/
theorem pow3_mod2_eq_one (d : Nat) : (3 ^ d) % 2 = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
      have hstep : 3 ^ (n + 1) = 3 ^ n + 3 ^ n + 3 ^ n := by
        rw [Nat.pow_succ 3 n]; omega
      rw [hstep]; omega

/-- Вспомогательное свойство: `3^d` нечётное, поэтому `3^d ∣ 2 * y → 3^d ∣ y`. -/
theorem pow3_dvd_of_dvd_two_mul (d : Nat) (y : Int)
    (hdvd : ((3 ^ d : Nat) : Int) ∣ 2 * y) : ((3 ^ d : Nat) : Int) ∣ y := by
  have hnat_odd : (3 ^ d) % 2 = 1 := pow3_mod2_eq_one d
  have hp : ((3 ^ d : Nat) : Int) = 2 * ((3 ^ d / 2 : Nat) : Int) + 1 := by omega
  obtain ⟨q, hq⟩ := hdvd
  generalize ((3 ^ d : Nat) : Int) = p at hq hp ⊢
  generalize ((3 ^ d / 2 : Nat) : Int) = m at hp
  have h1 : 2 * y = 2 * (m * q) + q := by
    rw [hq, hp]; simp only [Int.add_mul, Int.mul_assoc]; omega
  have hq_even : q = 2 * (y - m * q) := by omega
  generalize (y - m * q) = r at hq_even ⊢
  refine ⟨r, ?_⟩
  calc y = m * q + r := by omega
    _ = m * (2 * r) + r := by rw [hq_even]
    _ = 2 * (m * r) + r := by rw [Int.mul_left_comm]
    _ = (2 * m + 1) * r := by simp only [Int.add_mul, Int.one_mul, Int.mul_assoc]
    _ = p * r := by rw [hp]



/-- **Инвариант дробности (`lSystemStepDown_preserves_not_dvd_pow3`).**
Если у узла `node` его числитель `node.rawNum` не делится на `3^node.depth`,
то после любого шага `lSystemStepDown op node` новый числитель не делится на `3^(node.depth + 1)`. -/
theorem lSystemStepDown_preserves_not_dvd_pow3 (node : LNode) (op : FreeOp)
    (hnd : ¬(((3 ^ node.depth : Nat) : Int) ∣ node.rawNum)) :
    ¬(((3 ^ (node.depth + 1) : Nat) : Int) ∣ (lSystemStepDown op node).rawNum) := by
  have hpow : ((3 ^ (node.depth + 1) : Nat) : Int) = 3 * ((3 ^ node.depth : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
  cases op <;> unfold lSystemStepDown <;> dsimp only <;> rw [hpow]
  · intro ⟨c, hc⟩
    apply hnd
    apply pow3_dvd_of_dvd_two_mul
    refine ⟨3 * c + 1, ?_⟩
    generalize ((3 ^ node.depth : Nat) : Int) = p at hc ⊢
    rw [Int.mul_assoc] at hc
    rw [Int.mul_add, Int.mul_one, ← Int.mul_left_comm 3 p c]
    generalize p * c = pc at hc ⊢
    omega
  · intro ⟨c, hc⟩
    apply hnd
    apply pow3_dvd_of_dvd_two_mul
    apply pow3_dvd_of_dvd_two_mul
    refine ⟨3 * c + 1, ?_⟩
    generalize ((3 ^ node.depth : Nat) : Int) = p at hc ⊢
    rw [Int.mul_assoc] at hc
    rw [Int.mul_add, Int.mul_one, ← Int.mul_left_comm 3 p c]
    generalize p * c = pc at hc ⊢
    omega
  · intro ⟨c, hc⟩
    apply hnd
    apply pow3_dvd_of_dvd_two_mul
    apply pow3_dvd_of_dvd_two_mul
    apply pow3_dvd_of_dvd_two_mul
    refine ⟨3 * c + 1, ?_⟩
    generalize ((3 ^ node.depth : Nat) : Int) = p at hc ⊢
    rw [Int.mul_assoc] at hc
    rw [Int.mul_add, Int.mul_one, ← Int.mul_left_comm 3 p c]
    generalize p * c = pc at hc ⊢
    omega
  · intro ⟨c, hc⟩
    apply hnd
    apply pow3_dvd_of_dvd_two_mul
    apply pow3_dvd_of_dvd_two_mul
    refine ⟨c - 1, ?_⟩
    generalize ((3 ^ node.depth : Nat) : Int) = p at hc ⊢
    rw [Int.mul_assoc] at hc
    rw [Int.mul_sub, Int.mul_one]
    generalize p * c = pc at hc ⊢
    omega




/-- Вспомогательное тождество: сумма `coeffA + coeffB` при шаге `stepWordForm`
    в точности повторяет формулу обновления числителя `lSystemStepDown`. -/
theorem stepWordForm_sum_eq_lSystem (a : LWordForm) (op : FreeOp) :
    (stepWordForm a op).coeffA + (stepWordForm a op).coeffB =
    (lSystemStepDown op { rawNum := a.coeffA + a.coeffB, depth := a.depth }).rawNum := by
  cases op <;> unfold stepWordForm lSystemStepDown <;> dsimp only <;>
    simp only [Int.mul_add] <;> omega


/-- **ТЕОРЕМА О СТЕРИЛЬНОСТИ ВХОДНЫХ ФАСЕТ (`non_K1_start_never_integer`).**
Любое непустое каноническое слово $w \in \mathcal{L}_{\text{norm}}$ ($w \neq []$), которое начинается
не с буквы `K1` (то есть с `B` или `K0`), никогда не попадает в целое натуральное число.
Геометрически: **100% нечётных натуральных чисел лежат на одной входной фасете `K1` пермутоэдра.** -/
theorem non_K1_start_never_integer (w : List FreeOp)
    (hne : w ≠ [])
    (hnorm : p08__Graph5_NormalWords.isNormalRootWord w = true)
    (hnotK1 : w.head? ≠ some .black1) :
    resolveWordToNat w = none := by
  cases w with
  | nil => contradiction
  | cons first rest =>
      dsimp only [List.head?] at hnotK1
      have hfirst : first = .blue ∨ first = .black0 := by
        cases first with
        | blue   => exact Or.inl rfl
        | black0 => exact Or.inr rfl
        | black1 => contradiction
        | red    =>
            unfold p08__Graph5_NormalWords.isNormalRootWord at hnorm
            simp at hnorm
      have h_step_form : ∀ (a : LWordForm) (op : FreeOp),
          ¬(((3 ^ a.depth : Nat) : Int) ∣ (a.coeffA + a.coeffB)) →
          ¬(((3 ^ (stepWordForm a op).depth : Nat) : Int) ∣
            ((stepWordForm a op).coeffA + (stepWordForm a op).coeffB)) := by
        intro a op hnd
        have hdepth_step : (stepWordForm a op).depth = a.depth + 1 := by
          cases op <;> unfold stepWordForm <;> rfl
        rw [hdepth_step, stepWordForm_sum_eq_lSystem]
        exact lSystemStepDown_preserves_not_dvd_pow3 { rawNum := a.coeffA + a.coeffB, depth := a.depth } op hnd
      let f0 : LWordForm := { coeffA := 1, coeffB := 0, depth := 0 }
      have h_step1 : ¬(((3 ^ (stepWordForm f0 first).depth : Nat) : Int) ∣
                       ((stepWordForm f0 first).coeffA + (stepWordForm f0 first).coeffB)) := by
        rcases hfirst with rfl | rfl <;>
          unfold stepWordForm <;> dsimp only [f0] <;>
          intro ⟨c, hc⟩ <;> omega
      have h_ind : ∀ (ws : List FreeOp) (st : LWordForm),
          ¬(((3 ^ st.depth : Nat) : Int) ∣ (st.coeffA + st.coeffB)) →
          ¬(((3 ^ (ws.foldl stepWordForm st).depth : Nat) : Int) ∣
            ((ws.foldl stepWordForm st).coeffA + (ws.foldl stepWordForm st).coeffB)) := by
        intro ws
        induction ws with
        | nil => intro st h; exact h
        | cons op rs ih =>
            intro st h
            dsimp only [List.foldl_cons]
            exact ih _ (h_step_form st op h)
      have h_end := h_ind rest (stepWordForm f0 first) h_step1
      have h_eq_compile : compileLWord (first :: rest) = rest.foldl stepWordForm (stepWordForm f0 first) := rfl
      rw [← h_eq_compile, compileLWord_depth_eq] at h_end
      unfold resolveWordToNat evalWordOnRoot
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        exfalso
        apply h_end
        rw [compileLWord_depth_eq] at hcond
        exact Int.dvd_of_emod_eq_zero hcond.2
      · rfl



/-- **ТЕОРЕМА О ЗАМКНУТОСТИ НАТУРАЛЬНЫХ ЧИСЕЛ ПОД ДЕЙСТВИЕМ РЕЗОНАНСНЫХ ОПЕРАТОРОВ
    (`resonanceOp_preserves_integer_divisibility`).** -/
theorem resonanceOp_preserves_integer_divisibility (g : ResonanceOp) (hg : g.isValid = true)
    (w w' : List FreeOp) (pos : Nat) (hpos : pos + g.len ≤ w.length)
    (hrew : rewriteAt w g.lhs g.rhs pos = some w')
    (htail3 : ((3 ^ (w.length - (pos + g.len)) : Nat) : Int) ∣ (compileLWord (w.drop (pos + g.len))).coeffA)
    (hdvd_w : ((3 ^ w.length : Nat) : Int) ∣ wordSumS w) :
    ((3 ^ w'.length : Nat) : Int) ∣ wordSumS w' := by
  have hlen_eq : w'.length = w.length := by
    unfold ResonanceOp.isValid at hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨⟨hlenL, hlenR⟩, _⟩, _⟩ := hg
    unfold rewriteAt at hrew
    dsimp only at hrew
    split at hrew
    · split at hrew
      · injection hrew with hw'
        rw [← hw']
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      · simp at hrew
    · simp at hrew
  rw [hlen_eq]
  have hdiff := resonanceOp_step_formula g hg w w' pos hpos hrew
  obtain ⟨c_tail, hc_tail⟩ := htail3
  have h_pow_total : ((3 ^ w.length : Nat) : Int) =
      ((3 ^ (pos + g.len) : Nat) : Int) * ((3 ^ (w.length - (pos + g.len)) : Nat) : Int) := by
    have hsum : (pos + g.len) + (w.length - (pos + g.len)) = w.length := by omega
    have h_eq : ((3 ^ ((pos + g.len) + (w.length - (pos + g.len))) : Nat) : Int) =
                ((3 ^ w.length : Nat) : Int) := by rw [hsum]
    rw [← h_eq, Nat.pow_add]
    push_cast
    rfl
  have hdvd_diff : ((3 ^ w.length : Nat) : Int) ∣ (wordSumS w' - wordSumS w) := by
    rw [hdiff, hc_tail, h_pow_total]
    refine ⟨g.jump * c_tail, ?_⟩
    simp only [Int.mul_assoc, Int.mul_left_comm]
  obtain ⟨cw, hcw⟩ := hdvd_w
  obtain ⟨cd, hcd⟩ := hdvd_diff
  refine ⟨cw + cd, ?_⟩
  rw [Int.mul_add]
  omega


/-! ### Блок 3: Дихотомия двух магистральных хребтов `[K1, K0]` и `[K1, K1]` для d ≥ 3 -/

/-- **ТЕОРЕМА О ДИХОТОМИИ ДВУХ МАГИСТРАЛЬНЫХ ХРЕБТОВ (`k1_edge_dichotomy`).**
Для любого канонического слова $w \in \mathcal{L}_{\text{norm}}$ длины $d \ge 3$,
попадающего в натуральное число (`resolveWordToNat w = some n`),
префикс слова длины 2 может быть ТОЛЬКО `[K1, K0]` (ветка числа 13)
или `[K1, K1]` (ветка числа 21).
Кромка `[K1, R]` полностью стерильна, а кромка `[K1, B]` обрывается на глубине `d = 2` (в числе 3). -/
theorem k1_edge_dichotomy (w : List FreeOp) (hlen : w.length ≥ 3)
    (hnorm : p08__Graph5_NormalWords.isNormalRootWord w = true)
    (n : Nat) (hres : resolveWordToNat w = some n) :
    (∃ rest, w = .black1 :: .black0 :: rest) ∨
    (∃ rest, w = .black1 :: .black1 :: rest) := by
  have hne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hheadK1 : w.head? = some .black1 := by
    cases h : w.head? with
    | none =>
        have hnone := non_K1_start_never_integer w hne hnorm (by rw [h]; simp)
        rw [hnone] at hres; contradiction
    | some op =>
        cases op with
        | black1 => rfl

        | blue | red | black0 =>
            have hnone := non_K1_start_never_integer w hne hnorm (by rw [h]; simp)
            rw [hnone] at hres; contradiction
  have h_step_form : ∀ (a : LWordForm) (op : FreeOp),
      ¬(((3 ^ a.depth : Nat) : Int) ∣ (a.coeffA + a.coeffB)) →
      ¬(((3 ^ (stepWordForm a op).depth : Nat) : Int) ∣
        ((stepWordForm a op).coeffA + (stepWordForm a op).coeffB)) := by
    intro a op hnd
    have hdepth_step : (stepWordForm a op).depth = a.depth + 1 := by
      cases op <;> unfold stepWordForm <;> rfl
    rw [hdepth_step, stepWordForm_sum_eq_lSystem]
    exact lSystemStepDown_preserves_not_dvd_pow3 { rawNum := a.coeffA + a.coeffB, depth := a.depth } op hnd
  have h_ind : ∀ (ws : List FreeOp) (st : LNode),
      ¬(((3 ^ st.depth : Nat) : Int) ∣ st.rawNum) →
      ¬(((3 ^ (ws.foldl (fun acc op => lSystemStepDown op acc) st).depth : Nat) : Int) ∣
        (ws.foldl (fun acc op => lSystemStepDown op acc) st).rawNum) := by
    intro ws; induction ws with
    | nil => intro st h; exact h
    | cons op rs ih =>
        intro st h; dsimp only [List.foldl_cons]
        exact ih _ (lSystemStepDown_preserves_not_dvd_pow3 st op h)
  cases w with
  | nil => contradiction
  | cons a tail =>
      dsimp only [List.head?] at hheadK1
      injection hheadK1 with ha
      rw [ha] at hnorm hres ⊢
      cases tail with
      | nil => simp at hlen
      | cons b rest =>
          cases b with
          | black0 => exact Or.inl ⟨rest, rfl⟩
          | black1 => exact Or.inr ⟨rest, rfl⟩
          | red =>
              exfalso
              let f2 := stepWordForm (stepWordForm { coeffA := 1, coeffB := 0, depth := 0 } .black1) .red
              have hf2 : ¬(((3 ^ f2.depth : Nat) : Int) ∣ (f2.coeffA + f2.coeffB)) := by
                unfold f2 stepWordForm; dsimp only; intro ⟨c, hc⟩; omega
              have h_ind_f : ∀ (ws : List FreeOp) (st : LWordForm),
                  ¬(((3 ^ st.depth : Nat) : Int) ∣ (st.coeffA + st.coeffB)) →
                  ¬(((3 ^ (ws.foldl stepWordForm st).depth : Nat) : Int) ∣
                    ((ws.foldl stepWordForm st).coeffA + (ws.foldl stepWordForm st).coeffB)) := by
                intro ws; induction ws with
                | nil => intro st h; exact h
                | cons op rs ih =>
                    intro st h; dsimp only [List.foldl_cons]
                    exact ih _ (h_step_form st op h)
              have h_end := h_ind_f rest f2 hf2
              have h_eq : compileLWord (.black1 :: .red :: rest) = rest.foldl stepWordForm f2 := rfl
              rw [← h_eq, compileLWord_depth_eq] at h_end
              unfold resolveWordToNat evalWordOnRoot at hres
              dsimp only at hres
              split at hres
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, compileLWord_depth_eq] at hcond
                exact h_end (Int.dvd_of_emod_eq_zero hcond.2)
              · contradiction
          | blue =>
              exfalso
              cases rest with
              | nil => simp at hlen
              | cons c rest' =>
                  have hc_not_K1 : c ≠ .black1 := by
                    intro hc_eq
                    rw [hc_eq] at hnorm
                    unfold p08__Graph5_NormalWords.isNormalRootWord at hnorm
                    dsimp only [List.head?] at hnorm
                    unfold p08__Graph5_NormalWords.isNormalWord at hnorm
                    contradiction
                  let f3 := stepWordForm (stepWordForm (stepWordForm { coeffA := 1, coeffB := 0, depth := 0 } .black1) .blue) c
                  have hf3 : ¬(((3 ^ f3.depth : Nat) : Int) ∣ (f3.coeffA + f3.coeffB)) := by
                    cases c with
                    | black1 => contradiction

                    | blue | red | black0 =>
                        unfold f3 stepWordForm; dsimp only; intro ⟨k, hk⟩; omega
                  have h_ind_f : ∀ (ws : List FreeOp) (st : LWordForm),
                      ¬(((3 ^ st.depth : Nat) : Int) ∣ (st.coeffA + st.coeffB)) →
                      ¬(((3 ^ (ws.foldl stepWordForm st).depth : Nat) : Int) ∣
                        ((ws.foldl stepWordForm st).coeffA + (ws.foldl stepWordForm st).coeffB)) := by
                    intro ws; induction ws with
                    | nil => intro st h; exact h
                    | cons op rs ih =>
                        intro st h; dsimp only [List.foldl_cons]
                        exact ih _ (h_step_form st op h)
                  have h_end := h_ind_f rest' f3 hf3
                  have h_eq : compileLWord (.black1 :: .blue :: c :: rest') = rest'.foldl stepWordForm f3 := rfl
                  rw [← h_eq, compileLWord_depth_eq] at h_end
                  unfold resolveWordToNat evalWordOnRoot at hres
                  dsimp only at hres
                  split at hres
                  · rename_i hcond
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, compileLWord_depth_eq] at hcond
                    exact h_end (Int.dvd_of_emod_eq_zero hcond.2)
                  · contradiction


/-! ### Блок 4: Закон абсолютного тупика (`3 ∣ n` и окончание на `B`) -/

/-- Вспомогательная лемма: если у слова `p` на конце стоит `.blue` (`p.getLast? = some .blue`),
    и конкатенация `p ++ op :: rest` является каноническим словом (`isNormalRootWord = true`),
    то `op ≠ .black1`. -/
theorem normal_append_after_blue_ne_K1 (p : List FreeOp) (op : FreeOp) (rest : List FreeOp)
    (hlast : p.getLast? = some .blue)
    (hnorm : p08__Graph5_NormalWords.isNormalRootWord (p ++ op :: rest) = true) :
    op ≠ .black1 := by
  intro hop
  rw [hop] at hnorm
  have hnormW : p08__Graph5_NormalWords.isNormalWord (p ++ .black1 :: rest) = true := by
    unfold p08__Graph5_NormalWords.isNormalRootWord at hnorm
    cases hp : p ++ .black1 :: rest with
    | nil => rfl
    | cons x xs =>
        rw [hp] at hnorm
        cases x <;> dsimp only at hnorm <;> first | contradiction | exact hnorm
  clear hnorm
  induction p with
  | nil => simp at hlast
  | cons a tail ih =>
      cases tail with
      | nil =>
          simp at hlast
          rw [hlast] at hnormW
          dsimp only [List.cons_append, List.nil_append] at hnormW
          unfold p08__Graph5_NormalWords.isNormalWord at hnormW
          contradiction
      | cons b tail' =>
          have hlast' : (b :: tail').getLast? = some .blue := hlast
          have hnormW' : p08__Graph5_NormalWords.isNormalWord ((b :: tail') ++ .black1 :: rest) = true := by
            dsimp only [List.cons_append] at hnormW ⊢
            unfold p08__Graph5_NormalWords.isNormalWord at hnormW
            cases a <;> cases b <;> dsimp only at hnormW <;> first | contradiction | exact hnormW
          exact ih hlast' hnormW'



/-- Вспомогательная арифметическая лемма: при `p3 ≥ 1` и `K ∈ {2, 4, 8}`
    выражение `K * (3 * (m * p3)) - p3` никогда не делится на `3 * p3`. -/
theorem not_three_mul_dvd_mod3_step (K m p3 : Int) (hp3 : p3 ≥ 1)
    (hK : K = 2 ∨ K = 4 ∨ K = 8) :
    ¬((3 * p3) ∣ (K * (3 * (m * p3)) - p3)) := by
  intro ⟨c, hc⟩
  have h1 : 3 * p3 * c = p3 * (3 * c) := by
    rw [Int.mul_assoc]; exact Int.mul_left_comm 3 p3 c
  have h2 : K * (3 * (m * p3)) = p3 * (K * (3 * m)) := by
    calc K * (3 * (m * p3))
      _ = K * (3 * (p3 * m)) := by rw [Int.mul_comm m p3]
      _ = K * (p3 * (3 * m)) := by rw [Int.mul_left_comm 3 p3 m]
      _ = p3 * (K * (3 * m)) := by rw [Int.mul_left_comm K p3 (3 * m)]
  have h_zero : p3 * (K * (3 * m) - 1 - 3 * c) = 0 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one, ← h2, ← h1]
    omega
  rcases Int.mul_eq_zero.mp h_zero with hp0 | hrem0
  · omega
  · rcases hK with rfl | rfl | rfl <;> omega

/-- **ТЕОРЕМА ОБ АБСОЛЮТНОМ ТУПИКЕ (`blue_leaf_mod3_dead_end`).**
Если префикс $P$ даёт натуральное число $n$ (`resolveWordToNat P = some n`),
делимое на 3 ($3 \mid n$), и оканчивается на букву `B` ($P.\text{getLast?} = \text{some } B$),
то **ни одно** непустое продолжение $P \mathbin{++} \text{tail}$ ($\text{tail} \neq []$)
в каноническом дереве не может попасть ни в одно натуральное число (`resolveWordToNat (P ++ tail) = none`). -/
theorem blue_leaf_mod3_dead_end (p tail : List FreeOp) (hne : tail ≠ [])
    (hlast : p.getLast? = some .blue)
    (n : Nat) (hresP : resolveWordToNat p = some n) (hdvd3 : 3 ∣ n)
    (hnorm : p08__Graph5_NormalWords.isNormalRootWord (p ++ tail) = true) :
    resolveWordToNat (p ++ tail) = none := by
  cases tail with
  | nil => contradiction
  | cons op rest =>
      have hop_ne_K1 : op ≠ .black1 := normal_append_after_blue_ne_K1 p op rest hlast hnorm
      unfold resolveWordToNat evalWordOnRoot at hresP
      dsimp only at hresP
      split at hresP
      · rename_i hcondP
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, compileLWord_depth_eq] at hcondP
        split at hresP <;> try contradiction
        injection hresP with hval
        rw [compileLWord_depth_eq] at hval
        -- Восстанавливаем (compileLWord p).coeffA + (compileLWord p).coeffB = n * 3^p.length
        have hS_eq : (compileLWord p).coeffA + (compileLWord p).coeffB = (n : Int) * ((3 ^ p.length : Nat) : Int) := by
          have hdvd_S : ((3 ^ p.length : Nat) : Int) ∣ ((compileLWord p).coeffA + (compileLWord p).coeffB) :=
            Int.dvd_of_emod_eq_zero hcondP.2
          obtain ⟨q, hq⟩ := hdvd_S
          have hp_pos : ((3 ^ p.length : Nat) : Int) ≥ 1 := by
            have : 3 ^ p.length ≥ 1 := Nat.one_le_pow _ 3 (by decide)
            omega
          have hq_nonneg : q ≥ 0 := by
            by_cases hq_lt : q < 0
            · have : ((3 ^ p.length : Nat) : Int) * q < 0 := Int.mul_neg_of_pos_of_neg (by omega) hq_lt
              omega
            · omega
          have hdiv : ((compileLWord p).coeffA + (compileLWord p).coeffB) / ((3 ^ p.length : Nat) : Int) = q := by
            rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
          rw [hdiv] at hval
          have hqn : q = (n : Int) := by
            have h1 : (q.toNat : Int) = q := Int.toNat_of_nonneg hq_nonneg
            omega
          rw [hq, hqn, Int.mul_comm]
        obtain ⟨m, hm⟩ := hdvd3
        -- После шага `op` сумма coeffA + coeffB не делится на 3^(p.length + 1)
        have h_after_op : ¬(((3 ^ (stepWordForm (compileLWord p) op).depth : Nat) : Int) ∣
                            ((stepWordForm (compileLWord p) op).coeffA + (stepWordForm (compileLWord p) op).coeffB)) := by
          have hd_step : (stepWordForm (compileLWord p) op).depth = p.length + 1 := by
            cases op <;> unfold stepWordForm <;> simp [compileLWord_depth_eq]
          rw [hd_step]
          have hpow : ((3 ^ (p.length + 1) : Nat) : Int) = 3 * ((3 ^ p.length : Nat) : Int) := by
            rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
          rw [hpow]
          have hS_m : (compileLWord p).coeffA + (compileLWord p).coeffB =
                      3 * ((m : Int) * ((3 ^ p.length : Nat) : Int)) := by
            rw [hS_eq, hm]; push_cast; simp only [Int.mul_assoc]
          have hp3_pos_nat : ((3 ^ p.length : Nat) : Int) ≥ 1 := by
            have : 3 ^ p.length ≥ 1 := Nat.one_le_pow _ 3 (by decide)
            omega
          cases op with
          | black1 => contradiction
          | blue =>
              unfold stepWordForm; dsimp only [compileLWord_depth_eq]
              intro hd
              rw [compileLWord_depth_eq] at hd
              apply not_three_mul_dvd_mod3_step 2 (m : Int) ((3 ^ p.length : Nat) : Int) hp3_pos_nat (Or.inl rfl)
              have heq : 2 * (3 * ((m : Int) * ((3 ^ p.length : Nat) : Int))) - ((3 ^ p.length : Nat) : Int) =
                         2 * (compileLWord p).coeffA + (2 * (compileLWord p).coeffB - ((3 ^ p.length : Nat) : Int)) := by omega
              rw [heq]; exact hd
          | red =>
              unfold stepWordForm; dsimp only [compileLWord_depth_eq]
              intro hd
              rw [compileLWord_depth_eq] at hd
              apply not_three_mul_dvd_mod3_step 4 (m : Int) ((3 ^ p.length : Nat) : Int) hp3_pos_nat (Or.inr (Or.inl rfl))
              have heq : 4 * (3 * ((m : Int) * ((3 ^ p.length : Nat) : Int))) - ((3 ^ p.length : Nat) : Int) =
                         4 * (compileLWord p).coeffA + (4 * (compileLWord p).coeffB - ((3 ^ p.length : Nat) : Int)) := by omega
              rw [heq]; exact hd
          | black0 =>
              unfold stepWordForm; dsimp only [compileLWord_depth_eq]
              intro hd
              rw [compileLWord_depth_eq] at hd
              apply not_three_mul_dvd_mod3_step 8 (m : Int) ((3 ^ p.length : Nat) : Int) hp3_pos_nat (Or.inr (Or.inr rfl))
              have heq : 8 * (3 * ((m : Int) * ((3 ^ p.length : Nat) : Int))) - ((3 ^ p.length : Nat) : Int) =
                         8 * (compileLWord p).coeffA + (8 * (compileLWord p).coeffB - ((3 ^ p.length : Nat) : Int)) := by omega
              rw [heq]; exact hd

        -- Прогоняем индукцию по `rest`
        have h_step_form : ∀ (a : LWordForm) (x : FreeOp),
            ¬(((3 ^ a.depth : Nat) : Int) ∣ (a.coeffA + a.coeffB)) →
            ¬(((3 ^ (stepWordForm a x).depth : Nat) : Int) ∣
              ((stepWordForm a x).coeffA + (stepWordForm a x).coeffB)) := by
          intro a x hnd
          have hdepth_step : (stepWordForm a x).depth = a.depth + 1 := by
            cases x <;> unfold stepWordForm <;> rfl
          rw [hdepth_step, stepWordForm_sum_eq_lSystem]
          exact lSystemStepDown_preserves_not_dvd_pow3 { rawNum := a.coeffA + a.coeffB, depth := a.depth } x hnd
        have h_end_form : ∀ (ws : List FreeOp) (st : LWordForm),
            ¬(((3 ^ st.depth : Nat) : Int) ∣ (st.coeffA + st.coeffB)) →
            ¬(((3 ^ (ws.foldl stepWordForm st).depth : Nat) : Int) ∣
              ((ws.foldl stepWordForm st).coeffA + (ws.foldl stepWordForm st).coeffB)) := by
          intro ws; induction ws with
          | nil => intro st h; exact h
          | cons x rs ih =>
              intro st h; dsimp only [List.foldl_cons]
              exact ih _ (h_step_form st x h)
        have h_end := h_end_form rest (stepWordForm (compileLWord p) op) h_after_op
        have h_comp_app : compileLWord (p ++ op :: rest) = rest.foldl stepWordForm (stepWordForm (compileLWord p) op) := by
          rw [compileLWord_append p (op :: rest)]; rfl
        rw [← h_comp_app, compileLWord_depth_eq] at h_end
        unfold resolveWordToNat evalWordOnRoot
        dsimp only
        split
        · rename_i hcond2
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, compileLWord_depth_eq] at hcond2
          exfalso
          exact h_end (Int.dvd_of_emod_eq_zero hcond2.2)
        · rfl
      · contradiction



end CollatzRemake.p10__Graph7_ResonanceGroup.f033t__Theorems
