import CollatzRemake.p05__Graph3_Mosaic.f015d__Defs

/-!
# Алгебра мозаики и фактор-автомат $\mathbb{Z}/(8 \cdot 3^{h+1})\mathbb{Z}$ (`p05__Graph3_Mosaic.Theorems`)

В этом модуле мы дедуктивно доказываем минимальный инвариант памяти
тернарного графа:
1. **Двоичная разделимость по `mod 8`:** Цвет входящего ребра и источник веера
   однозначно определяются остатком `m % 8` без знания истории траектории.
2. **Троичная редукция при спуске ($3^{h+1} \to 3^h$):** Спуск на один шаг вниз
   сохраняет сравнимость узлов с потерей ровно одной степени тройки.
3. **Теорема об отсутствии памяти глубины:** Если два узла имеют одинаковый
   тип тайла и лежат в одном классе вычетов по модулю `8 * 3 ^ (h + 1)`,
   то их `h`-шаговые макро-тайлы `extractMacro` полностью идентичны.
-/

namespace CollatzRemake.p05__Graph3_Mosaic.f017t__Theorems

open CollatzRemake.p04__Graph3_Ternary
open CollatzRemake.p05__Graph3_Mosaic

/-! ### Блок 1: Двоичная разделимость цветов по `mod 8` -/

/-- **Теорема 1 (Двоичная ортогональность порождённых узлов по `mod 4` и `mod 8`).** -/
theorem stepDown_mod8_signature {edge : TernaryEdge} {st nxt : TernaryState}
    (hm_odd : st.m % 2 = 1)
    (hstep : ternaryStepDown edge st = some nxt) :
    match edge with
    | .leftBlack => nxt.m % 8 = 3
    | .rightBlue => nxt.m % 2 = 0
    | .centerRed =>
        (st.m % 3 = 1 ∧ nxt.m % 4 = 1) ∨
        (st.m % 3 = 0 ∧ nxt.m % 8 = 7) := by
  cases st with | mk m cb =>
  unfold ternaryStepDown at hstep
  dsimp only at hm_odd hstep
  split at hstep
  · contradiction
  · rename_i hm_not_lt
    have hm1 : m ≥ 1 := by omega
    cases edge <;> dsimp only at hstep
    · split at hstep
      · simp only [Option.some.injEq] at hstep
        subst hstep; dsimp only; omega
      · contradiction
    · split at hstep
      · contradiction
      · split at hstep
        · rename_i _ hmod0
          simp only [beq_iff_eq] at hmod0
          simp only [Option.some.injEq] at hstep
          subst hstep; dsimp only
          right; exact ⟨hmod0, by omega⟩
        · split at hstep
          · rename_i _ _ hmod1
            simp only [beq_iff_eq] at hmod1
            simp only [Option.some.injEq] at hstep
            subst hstep; dsimp only
            left; exact ⟨hmod1, by omega⟩
          · contradiction
    · split at hstep
      · contradiction
      · rename_i hcond
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hcond
        simp only [Option.some.injEq] at hstep
        subst hstep; dsimp only
        have hmod0 : m % 3 = 0 := by omega
        omega

/-! ### Блок 2: Арифметика троичной редукции ($3^{h+1} \to 3^h$) -/


/-- Вспомогательная арифметическая лемма: если `a % (3 * M) = b % (3 * M)`,
    то `(a / 3) % M = (b / 3) % M`. -/
theorem div3_mod_of_mod_mul3 (a b M : Nat) (h : a % (3 * M) = b % (3 * M)) :
    (a / 3) % M = (b / 3) % M := by
  by_cases hM : M = 0
  · subst hM
    simp at h
    subst h
    rfl
  · have ha := Nat.div_add_mod a (3 * M)
    have hb := Nat.div_add_mod b (3 * M)
    have ha_assoc : 3 * M * (a / (3 * M)) = 3 * (M * (a / (3 * M))) := Nat.mul_assoc 3 M _
    have hb_assoc : 3 * M * (b / (3 * M)) = 3 * (M * (b / (3 * M))) := Nat.mul_assoc 3 M _
    have h1 : a / 3 = M * (a / (3 * M)) + (a % (3 * M)) / 3 := by omega
    have h2 : b / 3 = M * (b / (3 * M)) + (b % (3 * M)) / 3 := by omega
    rw [h1, h2, h]
    simp



/-- Вспомогательная лемма: сохранение сравнимости при умножении на константу `c` -/
theorem mul_mod_congr (c a b M : Nat) (h : a % M = b % M) :
    (c * a) % M = (c * b) % M := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

/-- Вспомогательная лемма: сдвиг `- d` сохраняет сравнимость по модулю `M`, если `a, b ≥ d` -/
theorem sub_mod_congr (a b d M : Nat) (ha : a ≥ d) (hb : b ≥ d) (h : a % M = b % M) :
    (a - d) % M = (b - d) % M := by
  by_cases hM : M = 0
  · subst hM; simp at h; omega
  · have ha_dm := Nat.div_add_mod a M
    have hb_dm := Nat.div_add_mod b M
    by_cases hle : a ≤ b
    · have hq_le : a / M ≤ b / M := Nat.div_le_div_right hle
      have hdist : M * (b / M - a / M) = M * (b / M) - M * (a / M) :=
        Nat.mul_sub_left_distrib M (b / M) (a / M)
      have hsub : b - d = M * (b / M - a / M) + (a - d) := by omega
      rw [hsub, Nat.mul_add_mod]
    · have hq_le : b / M ≤ a / M := Nat.div_le_div_right (by omega)
      have hdist : M * (a / M - b / M) = M * (a / M) - M * (b / M) :=
        Nat.mul_sub_left_distrib M (a / M) (b / M)
      have hsub : a - d = M * (a / M - b / M) + (b - d) := by omega
      rw [hsub, Nat.mul_add_mod]

/-- Предикат корректного узла тернарного графа: корень (`createdBy = none`) имеет `m = 1`,
    а любой порождённый узел имеет `m ≥ 2`. -/
def ValidMosaicState (st : TernaryState) (src : FanSource) : Prop :=
  (st.createdBy = none → st.m = 1 ∧ src = .src1) ∧ (st.createdBy ≠ none → st.m ≥ 2)

/-- Корректность сохраняется при любом шаге вниз `ternaryStepDown` -/
theorem ternaryStepDown_validState {edge : TernaryEdge} {st nxt : TernaryState} {src : FanSource}
    (hv : ValidMosaicState st src) (hstep : ternaryStepDown edge st = some nxt) :
    ValidMosaicState nxt (stepSource st.m edge src) := by
  have hm1 : st.m ≥ 1 := by
    by_cases hcb : st.createdBy = none
    · have := (hv.1 hcb).1; omega
    · have := hv.2 hcb; omega
  unfold ternaryStepDown at hstep
  dsimp only at hstep
  split at hstep
  · contradiction
  · cases edge <;> dsimp only at hstep
    · split at hstep
      · simp only [Option.some.injEq] at hstep; subst hstep
        refine ⟨by intro h; simp at h, by intro _; dsimp only; omega⟩
      · contradiction
    · split at hstep
      · contradiction
      · rename_i _ hne1
        simp only [beq_iff_eq] at hne1
        split at hstep
        · rename_i hmod0; simp only [beq_iff_eq] at hmod0
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨by intro h; simp at h, by intro _; dsimp only; omega⟩
        · split at hstep
          · rename_i _ hmod1; simp only [beq_iff_eq] at hmod1
            simp only [Option.some.injEq] at hstep; subst hstep
            refine ⟨by intro h; simp at h, by intro _; dsimp only; omega⟩
          · contradiction
    · split at hstep
      · contradiction
      · rename_i hcond
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        refine ⟨by intro h; simp at h, by intro _; dsimp only; omega⟩



/-- Общая преамбула для сравнения двух узлов мозаики -/
theorem mosaic_congr_aux {h : Nat} {st₁ st₂ : TernaryState} {src₁ src₂ : FanSource}
    (hv₁ : ValidMosaicState st₁ src₁) (hv₂ : ValidMosaicState st₂ src₂)
    (htile : tileOf st₁ src₁ = tileOf st₂ src₂)
    (hmod : st₁.m % (3 ^ (h + 2)) = st₂.m % (3 ^ (h + 2))) :
    st₁.m ≥ 1 ∧ st₂.m ≥ 1 ∧ st₁.m % 3 = st₂.m % 3 ∧
    st₁.createdBy = st₂.createdBy ∧ (st₁.m == 1) = (st₂.m == 1) ∧
    st₁.m % (3 ^ (h + 1)) = st₂.m % (3 ^ (h + 1)) ∧
    stepSource st₁.m .leftBlack src₁ = stepSource st₂.m .leftBlack src₂ := by
  have hm₁ : st₁.m ≥ 1 := by
    by_cases hcb : st₁.createdBy = none
    · have := (hv₁.1 hcb).1; omega
    · have := hv₁.2 hcb; omega
  have hm₂ : st₂.m ≥ 1 := by
    by_cases hcb : st₂.createdBy = none
    · have := (hv₂.1 hcb).1; omega
    · have := hv₂.2 hcb; omega
  have h3_div : 3 ∣ 3 ^ (h + 2) := ⟨3 ^ (h + 1), by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hmod3 : st₁.m % 3 = st₂.m % 3 := by
    rw [← Nat.mod_mod_of_dvd st₁.m h3_div, ← Nat.mod_mod_of_dvd st₂.m h3_div, hmod]
  have hcb : st₁.createdBy = st₂.createdBy := by
    unfold tileOf at htile
    cases hc₁ : st₁.createdBy with
    | none => cases hc₂ : st₂.createdBy with
      | none => rfl
      | some e₂ => rw [hc₁, hc₂] at htile; cases e₂ <;> simp at htile
    | some e₁ => cases hc₂ : st₂.createdBy with
      | none => rw [hc₁, hc₂] at htile; cases e₁ <;> simp at htile
      | some e₂ => rw [hc₁, hc₂] at htile; cases e₁ <;> cases e₂ <;> simp at htile <;> rfl
  have hm_eq1 : (st₁.m == 1) = (st₂.m == 1) := by
    by_cases hnone : st₁.createdBy = none
    · simp [(hv₁.1 hnone).1, (hv₂.1 (hcb ▸ hnone)).1]
    · have h1 := hv₁.2 hnone; have h2 := hv₂.2 (hcb ▸ hnone)
      have hn1 : (st₁.m == 1) = false := by simp; omega
      have hn2 : (st₂.m == 1) = false := by simp; omega
      rw [hn1, hn2]
  have hpow_div : 3 ^ (h + 1) ∣ 3 ^ (h + 2) := ⟨3, Nat.pow_succ 3 (h + 1)⟩
  have hmod_next : st₁.m % (3 ^ (h + 1)) = st₂.m % (3 ^ (h + 1)) := by
    rw [← Nat.mod_mod_of_dvd st₁.m hpow_div, ← Nat.mod_mod_of_dvd st₂.m hpow_div, hmod]
  have hsrc_lb : stepSource st₁.m .leftBlack src₁ = stepSource st₂.m .leftBlack src₂ := by
    unfold stepSource
    dsimp only
    cases hc : st₁.createdBy with
    | none =>
        have h1 := (hv₁.1 hc).2
        have h2 := (hv₂.1 (hcb ▸ hc)).2
        rw [h1, h2]
    | some e =>
        unfold tileOf at htile
        rw [hc, ← hcb, hc] at htile
        cases e <;> (simp at htile; exact htile.1)
  exact ⟨hm₁, hm₂, hmod3, hcb, hm_eq1, hmod_next, hsrc_lb⟩

/-- **Лемма 2а (Сохранение сравнимости по модулю $3^{h+1}$ для чёрного ребра `leftBlack`).** -/
theorem step_leftBlack_preserves_mod3 {h : Nat} {st₁ st₂ : TernaryState} {src₁ src₂ : FanSource}
    (hv₁ : ValidMosaicState st₁ src₁) (hv₂ : ValidMosaicState st₂ src₂)
    (htile : tileOf st₁ src₁ = tileOf st₂ src₂)
    (hmod : st₁.m % (3 ^ (h + 2)) = st₂.m % (3 ^ (h + 2))) :
    (ternaryStepDown .leftBlack st₁ = none ∧ ternaryStepDown .leftBlack st₂ = none) ∨
    (∃ nxt₁ nxt₂,
      ternaryStepDown .leftBlack st₁ = some nxt₁ ∧
      ternaryStepDown .leftBlack st₂ = some nxt₂ ∧
      tileOf nxt₁ (stepSource st₁.m .leftBlack src₁) = tileOf nxt₂ (stepSource st₂.m .leftBlack src₂) ∧
      nxt₁.m % (3 ^ (h + 1)) = nxt₂.m % (3 ^ (h + 1))) := by
  obtain ⟨hm₁, hm₂, hmod3, hcb, _, hmod_next, hsrc_lb⟩ := mosaic_congr_aux hv₁ hv₂ htile hmod
  have h3_div_next : 3 ∣ 3 ^ (h + 1) := ⟨3 ^ h, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hnot1 : ¬(st₁.m < 1) := by omega
  have hnot2 : ¬(st₂.m < 1) := by omega
  simp only [ternaryStepDown, hnot1, hnot2, ↓reduceIte]
  have hall_eq : ((st₁.createdBy == some .leftBlack) || (st₁.m % 3 != 2 && st₁.createdBy != some .rightBlue)) =
                 ((st₂.createdBy == some .leftBlack) || (st₂.m % 3 != 2 && st₂.createdBy != some .rightBlue)) := by
    rw [hcb, hmod3]
  rw [hall_eq]
  split
  · right
    have hnext_mod : (4 * st₁.m - 1) % (3 ^ (h + 1)) = (4 * st₂.m - 1) % (3 ^ (h + 1)) :=
      sub_mod_congr (4 * st₁.m) (4 * st₂.m) 1 (3 ^ (h + 1)) (by omega) (by omega)
        (mul_mod_congr 4 st₁.m st₂.m (3 ^ (h + 1)) hmod_next)
    refine ⟨{ m := 4 * st₁.m - 1, createdBy := some .leftBlack },
            { m := 4 * st₂.m - 1, createdBy := some .leftBlack }, rfl, rfl, ?_, hnext_mod⟩
    unfold tileOf; dsimp only; rw [hsrc_lb]; congr 1
    rw [← Nat.mod_mod_of_dvd (4 * st₁.m - 1) h3_div_next,
        ← Nat.mod_mod_of_dvd (4 * st₂.m - 1) h3_div_next, hnext_mod]
  · left; exact ⟨rfl, rfl⟩

/-- **Лемма 2б (Сохранение сравнимости по модулю $3^{h+1}$ для синего ребра `rightBlue`).** -/
theorem step_rightBlue_preserves_mod3 {h : Nat} {st₁ st₂ : TernaryState} {src₁ src₂ : FanSource}
    (hv₁ : ValidMosaicState st₁ src₁) (hv₂ : ValidMosaicState st₂ src₂)
    (htile : tileOf st₁ src₁ = tileOf st₂ src₂)
    (hmod : st₁.m % (3 ^ (h + 2)) = st₂.m % (3 ^ (h + 2))) :
    (ternaryStepDown .rightBlue st₁ = none ∧ ternaryStepDown .rightBlue st₂ = none) ∨
    (∃ nxt₁ nxt₂,
      ternaryStepDown .rightBlue st₁ = some nxt₁ ∧
      ternaryStepDown .rightBlue st₂ = some nxt₂ ∧
      tileOf nxt₁ (stepSource st₁.m .rightBlue src₁) = tileOf nxt₂ (stepSource st₂.m .rightBlue src₂) ∧
      nxt₁.m % (3 ^ (h + 1)) = nxt₂.m % (3 ^ (h + 1))) := by
  obtain ⟨hm₁, hm₂, hmod3, _, hm_eq1, _, _⟩ := mosaic_congr_aux hv₁ hv₂ htile hmod
  have h3pow_eq : 3 ^ (h + 2) = 3 * (3 ^ (h + 1)) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h3_div_next : 3 ∣ 3 ^ (h + 1) := ⟨3 ^ h, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hnot1 : ¬(st₁.m < 1) := by omega
  have hnot2 : ¬(st₂.m < 1) := by omega
  simp only [ternaryStepDown, hnot1, hnot2, ↓reduceIte]
  have hcond_eq : (st₁.m == 1 || st₁.m % 3 != 0) = (st₂.m == 1 || st₂.m % 3 != 0) := by
    rw [hm_eq1, hmod3]
  rw [hcond_eq]
  split
  · left; exact ⟨rfl, rfl⟩
  · right
    have hmul2 : (2 * st₁.m) % (3 * (3 ^ (h + 1))) = (2 * st₂.m) % (3 * (3 ^ (h + 1))) :=
      mul_mod_congr 2 st₁.m st₂.m (3 * (3 ^ (h + 1))) (h3pow_eq ▸ hmod)
    have hnext_mod := div3_mod_of_mod_mul3 (2 * st₁.m) (2 * st₂.m) (3 ^ (h + 1)) hmul2
    refine ⟨{ m := 2 * st₁.m / 3, createdBy := some .rightBlue },
            { m := 2 * st₂.m / 3, createdBy := some .rightBlue }, rfl, rfl, ?_, hnext_mod⟩
    unfold tileOf stepSource; dsimp only
    rw [hmod3]; congr 1
    rw [← Nat.mod_mod_of_dvd (2 * st₁.m / 3) h3_div_next,
        ← Nat.mod_mod_of_dvd (2 * st₂.m / 3) h3_div_next, hnext_mod]


/-- **Лемма 2в (Сохранение сравнимости по модулю $3^{h+1}$ для красного ребра `centerRed`).** -/
theorem step_centerRed_preserves_mod3 {h : Nat} {st₁ st₂ : TernaryState} {src₁ src₂ : FanSource}
    (hv₁ : ValidMosaicState st₁ src₁) (hv₂ : ValidMosaicState st₂ src₂)
    (htile : tileOf st₁ src₁ = tileOf st₂ src₂)
    (hmod : st₁.m % (3 ^ (h + 2)) = st₂.m % (3 ^ (h + 2))) :
    (ternaryStepDown .centerRed st₁ = none ∧ ternaryStepDown .centerRed st₂ = none) ∨
    (∃ nxt₁ nxt₂,
      ternaryStepDown .centerRed st₁ = some nxt₁ ∧
      ternaryStepDown .centerRed st₂ = some nxt₂ ∧
      tileOf nxt₁ (stepSource st₁.m .centerRed src₁) = tileOf nxt₂ (stepSource st₂.m .centerRed src₂) ∧
      nxt₁.m % (3 ^ (h + 1)) = nxt₂.m % (3 ^ (h + 1))) := by
  obtain ⟨hm₁, hm₂, hmod3, _, hm_eq1, _, _⟩ := mosaic_congr_aux hv₁ hv₂ htile hmod
  have h3pow_eq : 3 ^ (h + 2) = 3 * (3 ^ (h + 1)) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h3_div_next : 3 ∣ 3 ^ (h + 1) := ⟨3 ^ h, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hnot1 : ¬(st₁.m < 1) := by omega
  have hnot2 : ¬(st₂.m < 1) := by omega
  simp only [ternaryStepDown, hnot1, hnot2, ↓reduceIte]
  rw [hm_eq1]
  split
  · left; exact ⟨rfl, rfl⟩
  · have hmod0_eq : (st₁.m % 3 == 0) = (st₂.m % 3 == 0) := by rw [hmod3]
    rw [hmod0_eq]
    split
    · rename_i hmod0_2
      have hmod0_1 : st₁.m % 3 = 0 := by simp only [beq_iff_eq] at hmod0_2; omega
      simp only [beq_iff_eq] at hmod0_2
      right
      have hsub3 : (8 * st₁.m - 3) % (3 * (3 ^ (h + 1))) = (8 * st₂.m - 3) % (3 * (3 ^ (h + 1))) :=
        sub_mod_congr (8 * st₁.m) (8 * st₂.m) 3 (3 * (3 ^ (h + 1))) (by omega) (by omega)
          (mul_mod_congr 8 st₁.m st₂.m (3 * (3 ^ (h + 1))) (h3pow_eq ▸ hmod))
      have hnext_mod := div3_mod_of_mod_mul3 (8 * st₁.m - 3) (8 * st₂.m - 3) (3 ^ (h + 1)) hsub3
      refine ⟨{ m := (8 * st₁.m - 3) / 3, createdBy := some .centerRed },
              { m := (8 * st₂.m - 3) / 3, createdBy := some .centerRed }, rfl, rfl, ?_, hnext_mod⟩
      unfold tileOf stepSource; dsimp only
      rw [hmod3]; congr 1
      rw [← Nat.mod_mod_of_dvd ((8 * st₁.m - 3) / 3) h3_div_next,
          ← Nat.mod_mod_of_dvd ((8 * st₂.m - 3) / 3) h3_div_next, hnext_mod]
    · have hmod1_eq : (st₁.m % 3 == 1) = (st₂.m % 3 == 1) := by rw [hmod3]
      rw [hmod1_eq]
      split
      · rename_i hmod1_2
        have hmod1_1 : st₁.m % 3 = 1 := by simp only [beq_iff_eq] at hmod1_2; omega
        simp only [beq_iff_eq] at hmod1_2
        right
        have hsub1 : (4 * st₁.m - 1) % (3 * (3 ^ (h + 1))) = (4 * st₂.m - 1) % (3 * (3 ^ (h + 1))) :=
          sub_mod_congr (4 * st₁.m) (4 * st₂.m) 1 (3 * (3 ^ (h + 1))) (by omega) (by omega)
            (mul_mod_congr 4 st₁.m st₂.m (3 * (3 ^ (h + 1))) (h3pow_eq ▸ hmod))
        have hnext_mod := div3_mod_of_mod_mul3 (4 * st₁.m - 1) (4 * st₂.m - 1) (3 ^ (h + 1)) hsub1
        refine ⟨{ m := (4 * st₁.m - 1) / 3, createdBy := some .centerRed },
                { m := (4 * st₂.m - 1) / 3, createdBy := some .centerRed }, rfl, rfl, ?_, hnext_mod⟩
        unfold tileOf stepSource; dsimp only
        rw [hmod3]; congr 1
        rw [← Nat.mod_mod_of_dvd ((4 * st₁.m - 1) / 3) h3_div_next,
            ← Nat.mod_mod_of_dvd ((4 * st₂.m - 1) / 3) h3_div_next, hnext_mod]
      · left; exact ⟨rfl, rfl⟩

/-- **ТЕОРЕМА МОЗАИКИ (Теорема 3: Отсутствие памяти глубины).**
Если два корректных узла `st₁` и `st₂` на произвольных глубинах графа
имеют одинаковый тип тайла и лежат в одном классе вычетов по модулю `3 ^ (h + 1)`
(что автоматически следует из `m₁ % (8 * 3 ^ (h + 1)) = m₂ % (8 * 3 ^ (h + 1))`),
то их полные `h`-шаговые поддеревья `extractMacro` **абсолютно идентичны**. -/
theorem extractMacro_invariant (h : Nat) {st₁ st₂ : TernaryState} {src₁ src₂ : FanSource}
    (hv₁ : ValidMosaicState st₁ src₁) (hv₂ : ValidMosaicState st₂ src₂)
    (htile : tileOf st₁ src₁ = tileOf st₂ src₂)
    (hmod : st₁.m % (3 ^ (h + 1)) = st₂.m % (3 ^ (h + 1))) :
    extractMacro st₁ src₁ h = extractMacro st₂ src₂ h := by
  induction h generalizing st₁ st₂ src₁ src₂ with
  | zero =>
      unfold extractMacro
      rw [htile]
  | succ h ih =>
      unfold extractMacro
      rw [htile]
      congr 1
      have h_edge : ∀ e : TernaryEdge,
          (match ternaryStepDown e st₁ with
           | some nxt => some (extractMacro nxt (stepSource st₁.m e src₁) h)
           | none => none) =
          (match ternaryStepDown e st₂ with
           | some nxt => some (extractMacro nxt (stepSource st₂.m e src₂) h)
           | none => none) := by
        intro e
        cases e
        · rcases step_leftBlack_preserves_mod3 hv₁ hv₂ htile hmod with
            ⟨hn₁, hn₂⟩ | ⟨nxt₁, nxt₂, hs₁, hs₂, htile_nxt, hmod_nxt⟩
          · rw [hn₁, hn₂]
          · rw [hs₁, hs₂]; dsimp only; congr 1
            exact ih (ternaryStepDown_validState hv₁ hs₁) (ternaryStepDown_validState hv₂ hs₂)
                     htile_nxt hmod_nxt
        · rcases step_centerRed_preserves_mod3 hv₁ hv₂ htile hmod with
            ⟨hn₁, hn₂⟩ | ⟨nxt₁, nxt₂, hs₁, hs₂, htile_nxt, hmod_nxt⟩
          · rw [hn₁, hn₂]
          · rw [hs₁, hs₂]; dsimp only; congr 1
            exact ih (ternaryStepDown_validState hv₁ hs₁) (ternaryStepDown_validState hv₂ hs₂)
                     htile_nxt hmod_nxt
        · rcases step_rightBlue_preserves_mod3 hv₁ hv₂ htile hmod with
            ⟨hn₁, hn₂⟩ | ⟨nxt₁, nxt₂, hs₁, hs₂, htile_nxt, hmod_nxt⟩
          · rw [hn₁, hn₂]
          · rw [hs₁, hs₂]; dsimp only; congr 1
            exact ih (ternaryStepDown_validState hv₁ hs₁) (ternaryStepDown_validState hv₂ hs₂)
                     htile_nxt hmod_nxt
      -- Для каждого из 3 направлений разбираем cases на результат шага
      have hb := h_edge .leftBlack
      have hr := h_edge .centerRed
      have hbl := h_edge .rightBlue
      unfold ternaryChildren
      dsimp only [List.filterMap, List.map]
      cases h1 : ternaryStepDown .leftBlack st₁ <;> cases h2 : ternaryStepDown .leftBlack st₂ <;>
        cases h3 : ternaryStepDown .centerRed st₁ <;> cases h4 : ternaryStepDown .centerRed st₂ <;>
        cases h5 : ternaryStepDown .rightBlue st₁ <;> cases h6 : ternaryStepDown .rightBlue st₂ <;>
        simp_all




end CollatzRemake.p05__Graph3_Mosaic.f017t__Theorems
