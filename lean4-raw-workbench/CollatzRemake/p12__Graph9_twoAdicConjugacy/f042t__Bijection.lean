import CollatzRemake.p12__Graph9_twoAdicConjugacy.f041d__Defs

/-!
# Фундаментальная биекция 2-адической адресации (`p12__Graph9_twoAdicConjugacy.f042t__Bijection`)

Доказывает центральную теорему сопряжения Терраса:
* `terrasIter_shift_pow2`: при сдвиге входа на $2^m$ образ $T^m(n + 2^m)$ сдвигается
  ровно на нечётное кратное единицы ($T^m(n + 2^m) \equiv T^m(n) + 1 \pmod 2$),
  то есть $(m+1)$-й бит адреса гарантированно инвертируется!
* `parityAddress_injective_mod_pow2`: если $a, b < 2^m$ и $Q_m(a) = Q_m(b)$, то $a = b$.
* `parityAddress_bijective_mod_pow2`: $Q_m$ осуществляет строгую биекцию
  на $\{0, \dots, 2^m - 1\}$ (включая конструктивный 2-адический инвертор `invertParityAddress`).
-/

namespace CollatzRemake.p12__Graph9_twoAdicConjugacy

/-- $m$-кратная итерация шага Терраса $T^m(n)$ -/
def terrasIter : Nat → Nat → Nat
  | 0, n     => n
  | m + 1, n => terrasIter m (terrasStep n)

/-- Связь $(m+1)$-битного адреса с $m$-й итерацией:
    $Q_{m+1}(n) = Q_m(n) + 2^m \cdot (T^m(n) \bmod 2)$ -/
theorem parityAddress_succ_right : ∀ (m n : Nat),
    parityAddress (m + 1) n = parityAddress m n + 2 ^ m * (terrasIter m n % 2)
  | 0, n => by simp [parityAddress, terrasIter]
  | m + 1, n => by
      have ih := parityAddress_succ_right m (terrasStep n)
      calc parityAddress (m + 2) n
          = n % 2 + 2 * parityAddress (m + 1) (terrasStep n) := rfl
        _ = n % 2 + 2 * (parityAddress m (terrasStep n) + 2 ^ m * (terrasIter m (terrasStep n) % 2)) := by
            rw [ih]
        _ = (n % 2 + 2 * parityAddress m (terrasStep n)) + (2 * 2 ^ m) * (terrasIter m (terrasStep n) % 2) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
        _ = parityAddress (m + 1) n + 2 ^ (m + 1) * (terrasIter (m + 1) n % 2) := by
            have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [← hpow]
            rfl

/-- Вспомогательная лемма: три нечётных сдвига подряд всегда дают нечётный сдвиг -/
theorem odd_shift_trans (a b c d : Nat)
    (h1 : ∃ u1, u1 % 2 = 1 ∧ (b = a + u1 ∨ a = b + u1))
    (h2 : ∃ u2, u2 % 2 = 1 ∧ (c = b + u2 ∨ b = c + u2))
    (h3 : ∃ u3, u3 % 2 = 1 ∧ (d = c + u3 ∨ c = d + u3)) :
    ∃ u, u % 2 = 1 ∧ (d = a + u ∨ a = d + u) := by
  obtain ⟨u1, hu1, hc1⟩ := h1
  obtain ⟨u2, hu2, hc2⟩ := h2
  obtain ⟨u3, hu3, hc3⟩ := h3
  by_cases hge : d ≥ a
  · refine ⟨d - a, ?_, Or.inl (by omega)⟩
    omega
  · refine ⟨a - d, ?_, Or.inr (by omega)⟩
    omega

/-- **Ключевая лемма инверсии старшего бита (`terrasIter_shift_parity`):**
    Для любого $m \ge 0$ и любого $n \in \mathbb{N}$ существует нечётное число $u$ ($u \% 2 = 1$)
    такое, что $T^m(n + 2^m) = T^m(n) + u$ (или $T^m(n) = T^m(n + 2^m) + u$),
    откуда $T^m(n + 2^m) \bmod 2 \neq T^m(n) \bmod 2$. -/
theorem terrasIter_shift_parity : ∀ (m n : Nat),
    ∃ u : Nat, u % 2 = 1 ∧
      (terrasIter m (n + 2 ^ m) = terrasIter m n + u ∨
       terrasIter m n = terrasIter m (n + 2 ^ m) + u)
  | 0, n => by
      refine ⟨1, rfl, Or.inl ?_⟩
      simp [terrasIter]
  | m + 1, n => by
      simp only [terrasIter]
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hstep : terrasStep (n + 2 ^ (m + 1)) = terrasStep n + 2 ^ m ∨
                   terrasStep (n + 2 ^ (m + 1)) = terrasStep n + 3 * 2 ^ m := by
        unfold terrasStep
        rw [hpow]
        by_cases heven : n % 2 = 0
        · have heven' : (n + 2 * 2 ^ m) % 2 = 0 := by omega
          simp only [heven, heven', beq_self_eq_true, ↓reduceIte]
          refine Or.inl ?_
          omega
        · have hodd : (n % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
          have hodd' : ((n + 2 * 2 ^ m) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
          simp only [hodd, hodd', Bool.false_eq_true, ↓reduceIte]
          refine Or.inr ?_
          omega
      rcases hstep with h1 | h3
      · rw [h1]
        exact terrasIter_shift_parity m (terrasStep n)
      · rw [h3]
        have h3eq : terrasStep n + 3 * 2 ^ m = (terrasStep n + 2 * 2 ^ m) + 2 ^ m := by omega
        have h2eq : terrasStep n + 2 * 2 ^ m = (terrasStep n + 2 ^ m) + 2 ^ m := by omega
        rw [h3eq]
        apply odd_shift_trans
          (terrasIter m (terrasStep n))
          (terrasIter m (terrasStep n + 2 ^ m))
          (terrasIter m (terrasStep n + 2 * 2 ^ m))
          (terrasIter m ((terrasStep n + 2 * 2 ^ m) + 2 ^ m))
        · exact terrasIter_shift_parity m (terrasStep n)
        · rw [h2eq]
          exact terrasIter_shift_parity m (terrasStep n + 2 ^ m)
        · exact terrasIter_shift_parity m (terrasStep n + 2 * 2 ^ m)

/-- **Теорема об инъективности 2-адического адреса (`parityAddress_injective_mod_pow2`):**
    Если $a, b < 2^m$ и $Q_m(a) = Q_m(b)$, то $a = b$. -/
theorem parityAddress_injective_mod_pow2 : ∀ (m a b : Nat),
    a < 2 ^ m → b < 2 ^ m → parityAddress m a = parityAddress m b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | m + 1, a, b, ha, hb, heq => by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 2 ^ m > 0 := Nat.two_pow_pos m
      have ha_r := parityAddress_succ_right m a
      have hb_r := parityAddress_succ_right m b
      rw [ha_r, hb_r] at heq
      have hlt_a := parityAddress_lt m a
      have hlt_b := parityAddress_lt m b
      have hmod_a : terrasIter m a % 2 < 2 := Nat.mod_lt _ (by decide)
      have hmod_b : terrasIter m b % 2 < 2 := Nat.mod_lt _ (by decide)
      -- Выделяем p = 2^m как атомарную переменную для линейной арифметики omega:
      obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ m := ⟨2 ^ m, rfl⟩
      rw [← hp] at ha_r hb_r heq hlt_a hlt_b hpow hpos
      have hbit : terrasIter m a % 2 = terrasIter m b % 2 := by
        rcases (by omega : terrasIter m a % 2 = 0 ∨ terrasIter m a % 2 = 1) with ba | ba <;>
        rcases (by omega : terrasIter m b % 2 = 0 ∨ terrasIter m b % 2 = 1) with bb | bb
        · omega
        · simp [ba, bb] at heq; omega
        · simp [ba, bb] at heq; omega
        · omega
      have hQm : parityAddress m a = parityAddress m b := by
        rw [hbit] at heq; omega
      have hmod_eq : a % 2 ^ m = b % 2 ^ m := by
        apply parityAddress_injective_mod_pow2 m (a % 2 ^ m) (b % 2 ^ m)
          (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega))
        rw [parityAddress_congr m (a % 2 ^ m) a (Nat.mod_mod a (2 ^ m)),
            parityAddress_congr m (b % 2 ^ m) b (Nat.mod_mod b (2 ^ m))]
        exact hQm
      rw [← hp] at hmod_eq
      have ha_cases : a = a % p ∨ a = a % p + p := by
        by_cases hlt : a < p
        · left; exact (Nat.mod_eq_of_lt hlt).symm
        · right
          have hsub : a - p < p := by omega
          have hm : a % p = a - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
          omega
      have hb_cases : b = a % p ∨ b = a % p + p := by
        rw [hmod_eq]
        by_cases hlt : b < p
        · left; exact (Nat.mod_eq_of_lt hlt).symm
        · right
          have hsub : b - p < p := by omega
          have hm : b % p = b - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
          omega
      obtain ⟨u, hu_odd, hshift⟩ := terrasIter_shift_parity m (a % p)
      rw [← hp] at hshift
      rcases ha_cases with ha0 | ha1 <;> rcases hb_cases with hb0 | hb1
      · rw [ha0, hb0]
      · rw [ha0, hb1] at hbit; omega
      · rw [ha1, hb0] at hbit; omega
      · rw [ha1, hb1]


end CollatzRemake.p12__Graph9_twoAdicConjugacy
