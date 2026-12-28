import CollatzRemake.p15__Graph12_PermutohedronOrder.f062t__ScaleLowerBound
import CollatzRemake.p12__Graph9_twoAdicConjugacy.f041d__Defs

/-!
# Определения и измельчение аделических плиток (`p16__Graph13_TileMorphisms.f065t__Defs`)

Формально определяет:
* `AdelicTile`: двумерную ячейку $\tau = (m, h, r_2, r_3)$ в $\mathbb{Z}/2^m\mathbb{Z} \times \mathbb{Z}/3^h\mathbb{Z}$.
* `InTile N τ`: принадлежность натурального числа $N$ плитке $\tau$.
* `refineTile τ`: каноническое расщепление плитки $\tau$ на 6 дочерних подплиток
  горизонта $(m + 1, h + 1)$.
* `inTile_iff_exists_refined`: **Теорема точного замощения** — число $N$ лежит в плитке $\tau$
  тогда и только тогда, когда оно лежит ровно в одной из 6 дочерних плиток `refineTile τ`.
-/

namespace CollatzRemake.p16__Graph13_TileMorphisms

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p15__Graph12_PermutohedronOrder

/-- Аделическая мозаичная плитка в пространстве $\mathbb{Z}/2^m\mathbb{Z} \times \mathbb{Z}/3^h\mathbb{Z}$ -/
structure AdelicTile where
  exp2 : Nat
  exp3 : Nat
  res2 : Nat
  res3 : Nat
  deriving DecidableEq, Repr

/-- Принадлежность натурального числа $N$ аделической плитке $\tau$ -/
def InTile (N : Nat) (τ : AdelicTile) : Prop :=
  N % (2 ^ τ.exp2) = τ.res2 % (2 ^ τ.exp2) ∧
  N % (3 ^ τ.exp3) = τ.res3 % (3 ^ τ.exp3)

/-- Вычислимый предикат принадлежности для `decide` / проверок -/
def inTileBool (N : Nat) (τ : AdelicTile) : Bool :=
  (N % (2 ^ τ.exp2) == τ.res2 % (2 ^ τ.exp2)) &&
  (N % (3 ^ τ.exp3) == τ.res3 % (3 ^ τ.exp3))

/-- Каноническое расщепление плитки $(m, h)$ на $2 \times 3 = 6$ дочерних плиток $(m + 1, h + 1)$ -/
def refineTile (τ : AdelicTile) : List AdelicTile :=
  let m := τ.exp2
  let h := τ.exp3
  let b2 := τ.res2 % (2 ^ m)
  let b3 := τ.res3 % (3 ^ h)
  let child2 := [b2, b2 + 2 ^ m]
  let child3 := [b3, b3 + 3 ^ h, b3 + 2 * 3 ^ h]
  child2.flatMap fun r2' =>
    child3.map fun r3' =>
      { exp2 := m + 1, exp3 := h + 1, res2 := r2', res3 := r3' }

private theorem mod_pow2_succ_split (N m b2 : Nat) (hb2 : b2 < 2 ^ m) :
    N % (2 ^ m) = b2 ↔ (N % (2 ^ (m + 1)) = b2 ∨ N % (2 ^ (m + 1)) = b2 + 2 ^ m) := by
  have hp : 2 ^ m ≥ 1 := Nat.pow_pos (by decide)
  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  have hdiv : N % (2 ^ (m + 1)) % (2 ^ m) = N % (2 ^ m) := by
    rw [hpow]
    exact Nat.mod_mul_right_mod N (2 ^ m) 2
  constructor
  · intro hmod
    have hlt : N % (2 ^ (m + 1)) < 2 ^ m * 2 := by rw [← hpow]; exact Nat.mod_lt N (by omega)
    have hrem : N % (2 ^ (m + 1)) % (2 ^ m) = b2 := by rw [hdiv, hmod]
    let q := N % (2 ^ (m + 1)) / (2 ^ m)
    have heq : 2 ^ m * q + b2 = N % (2 ^ (m + 1)) := by
      dsimp only [q]; rw [← hrem]; exact Nat.div_add_mod (N % (2 ^ (m + 1))) (2 ^ m)
    have hq_lt : q < 2 := by
      have hmul : 2 ^ m * q < 2 ^ m * 2 := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    cases hq : q with
    | zero => left; rw [← heq, hq]; simp
    | succ q' =>
        cases q' with
        | zero => right; rw [← heq, hq, Nat.mul_one, Nat.add_comm]
        | succ _ => omega
  · intro hmod
    rcases hmod with h0 | h1
    · rw [← hdiv, h0]; exact Nat.mod_eq_of_lt hb2
    · rw [← hdiv, h1]
      have : (b2 + 2 ^ m) % (2 ^ m) = b2 % (2 ^ m) := Nat.add_mod_right b2 (2 ^ m)
      rw [this]
      exact Nat.mod_eq_of_lt hb2

private theorem mod_pow3_succ_split (N h b3 : Nat) (hb3 : b3 < 3 ^ h) :
    N % (3 ^ h) = b3 ↔
      (N % (3 ^ (h + 1)) = b3 ∨
       N % (3 ^ (h + 1)) = b3 + 3 ^ h ∨
       N % (3 ^ (h + 1)) = b3 + 2 * 3 ^ h) := by
  have hp : 3 ^ h ≥ 1 := Nat.pow_pos (by decide)
  have hpow : 3 ^ (h + 1) = 3 ^ h * 3 := Nat.pow_succ 3 h
  have hdiv : N % (3 ^ (h + 1)) % (3 ^ h) = N % (3 ^ h) := by
    rw [hpow]
    exact Nat.mod_mul_right_mod N (3 ^ h) 3
  constructor
  · intro hmod
    have hlt : N % (3 ^ (h + 1)) < 3 ^ h * 3 := by rw [← hpow]; exact Nat.mod_lt N (by omega)
    have hrem : N % (3 ^ (h + 1)) % (3 ^ h) = b3 := by rw [hdiv, hmod]
    let q := N % (3 ^ (h + 1)) / (3 ^ h)
    have heq : 3 ^ h * q + b3 = N % (3 ^ (h + 1)) := by
      dsimp only [q]; rw [← hrem]; exact Nat.div_add_mod (N % (3 ^ (h + 1))) (3 ^ h)
    have hq_lt : q < 3 := by
      have hmul : 3 ^ h * q < 3 ^ h * 3 := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    cases hq : q with
    | zero => left; rw [← heq, hq]; simp
    | succ q' =>
        cases q' with
        | zero => right; left; rw [← heq, hq, Nat.mul_one, Nat.add_comm]
        | succ q'' =>
            cases q'' with
            | zero => right; right; rw [← heq, hq, Nat.mul_comm (3 ^ h) 2, Nat.add_comm]
            | succ _ => omega
  · intro hmod
    rcases hmod with h0 | h1 | h2
    · rw [← hdiv, h0]; exact Nat.mod_eq_of_lt hb3
    · rw [← hdiv, h1]
      have : (b3 + 3 ^ h) % (3 ^ h) = b3 % (3 ^ h) := Nat.add_mod_right b3 (3 ^ h)
      rw [this]
      exact Nat.mod_eq_of_lt hb3
    · rw [← hdiv, h2]
      have : (b3 + 2 * 3 ^ h) % (3 ^ h) = b3 % (3 ^ h) := Nat.add_mul_mod_self_right b3 2 (3 ^ h)
      rw [this]
      exact Nat.mod_eq_of_lt hb3


/-- **Теорема точного замощения (`inTile_iff_exists_refined`):**
    Число $N$ принадлежит родительской плитке $\tau$ тогда и только тогда,
    когда оно принадлежит одной из 6 дочерних плиток `refineTile τ`. -/
theorem inTile_iff_exists_refined (N : Nat) (τ : AdelicTile) :
    InTile N τ ↔ ∃ τ' ∈ refineTile τ, InTile N τ' := by
  dsimp only [InTile, refineTile]
  have hb2_lt : τ.res2 % (2 ^ τ.exp2) < 2 ^ τ.exp2 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hb3_lt : τ.res3 % (3 ^ τ.exp3) < 3 ^ τ.exp3 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have h2_0_lt : τ.res2 % (2 ^ τ.exp2) < 2 ^ (τ.exp2 + 1) := by
    rw [Nat.pow_succ]; omega
  have h2_1_lt : τ.res2 % (2 ^ τ.exp2) + 2 ^ τ.exp2 < 2 ^ (τ.exp2 + 1) := by
    rw [Nat.pow_succ]; omega
  have h3_0_lt : τ.res3 % (3 ^ τ.exp3) < 3 ^ (τ.exp3 + 1) := by
    rw [Nat.pow_succ]; omega
  have h3_1_lt : τ.res3 % (3 ^ τ.exp3) + 3 ^ τ.exp3 < 3 ^ (τ.exp3 + 1) := by
    rw [Nat.pow_succ]; omega
  have h3_2_lt : τ.res3 % (3 ^ τ.exp3) + 2 * 3 ^ τ.exp3 < 3 ^ (τ.exp3 + 1) := by
    rw [Nat.pow_succ]; omega
  rw [mod_pow2_succ_split N τ.exp2 _ hb2_lt, mod_pow3_succ_split N τ.exp3 _ hb3_lt]
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h2, h3⟩
    rcases h2 with h2a | h2b <;> rcases h3 with h3a | h3b | h3c
    · refine ⟨{ exp2 := τ.exp2 + 1, exp3 := τ.exp3 + 1, res2 := τ.res2 % 2 ^ τ.exp2, res3 := τ.res3 % 3 ^ τ.exp3 }, ?_, ?_⟩
      · exact ⟨_, Or.inl rfl, _, Or.inl rfl, rfl⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt h2_0_lt]; exact h2a, by rw [Nat.mod_eq_of_lt h3_0_lt]; exact h3a⟩
    · refine ⟨{ exp2 := τ.exp2 + 1, exp3 := τ.exp3 + 1, res2 := τ.res2 % 2 ^ τ.exp2, res3 := τ.res3 % 3 ^ τ.exp3 + 3 ^ τ.exp3 }, ?_, ?_⟩
      · exact ⟨_, Or.inl rfl, _, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt h2_0_lt]; exact h2a, by rw [Nat.mod_eq_of_lt h3_1_lt]; exact h3b⟩
    · refine ⟨{ exp2 := τ.exp2 + 1, exp3 := τ.exp3 + 1, res2 := τ.res2 % 2 ^ τ.exp2, res3 := τ.res3 % 3 ^ τ.exp3 + 2 * 3 ^ τ.exp3 }, ?_, ?_⟩
      · exact ⟨_, Or.inl rfl, _, Or.inr (Or.inr rfl), rfl⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt h2_0_lt]; exact h2a, by rw [Nat.mod_eq_of_lt h3_2_lt]; exact h3c⟩
    · refine ⟨{ exp2 := τ.exp2 + 1, exp3 := τ.exp3 + 1, res2 := τ.res2 % 2 ^ τ.exp2 + 2 ^ τ.exp2, res3 := τ.res3 % 3 ^ τ.exp3 }, ?_, ?_⟩
      · exact ⟨_, Or.inr rfl, _, Or.inl rfl, rfl⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt h2_1_lt]; exact h2b, by rw [Nat.mod_eq_of_lt h3_0_lt]; exact h3a⟩
    · refine ⟨{ exp2 := τ.exp2 + 1, exp3 := τ.exp3 + 1, res2 := τ.res2 % 2 ^ τ.exp2 + 2 ^ τ.exp2, res3 := τ.res3 % 3 ^ τ.exp3 + 3 ^ τ.exp3 }, ?_, ?_⟩
      · exact ⟨_, Or.inr rfl, _, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt h2_1_lt]; exact h2b, by rw [Nat.mod_eq_of_lt h3_1_lt]; exact h3b⟩
    · refine ⟨{ exp2 := τ.exp2 + 1, exp3 := τ.exp3 + 1, res2 := τ.res2 % 2 ^ τ.exp2 + 2 ^ τ.exp2, res3 := τ.res3 % 3 ^ τ.exp3 + 2 * 3 ^ τ.exp3 }, ?_, ?_⟩
      · exact ⟨_, Or.inr rfl, _, Or.inr (Or.inr rfl), rfl⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt h2_1_lt]; exact h2b, by rw [Nat.mod_eq_of_lt h3_2_lt]; exact h3c⟩
  · rintro ⟨τ', ⟨r2', hr2', r3', hr3', rfl⟩, h2', h3'⟩
    dsimp only at h2' h3'
    rcases hr2' with rfl | rfl <;> rcases hr3' with rfl | rfl | rfl
    · rw [Nat.mod_eq_of_lt h2_0_lt] at h2'; rw [Nat.mod_eq_of_lt h3_0_lt] at h3'; exact ⟨Or.inl h2', Or.inl h3'⟩
    · rw [Nat.mod_eq_of_lt h2_0_lt] at h2'; rw [Nat.mod_eq_of_lt h3_1_lt] at h3'; exact ⟨Or.inl h2', Or.inr (Or.inl h3')⟩
    · rw [Nat.mod_eq_of_lt h2_0_lt] at h2'; rw [Nat.mod_eq_of_lt h3_2_lt] at h3'; exact ⟨Or.inl h2', Or.inr (Or.inr h3')⟩
    · rw [Nat.mod_eq_of_lt h2_1_lt] at h2'; rw [Nat.mod_eq_of_lt h3_0_lt] at h3'; exact ⟨Or.inr h2', Or.inl h3'⟩
    · rw [Nat.mod_eq_of_lt h2_1_lt] at h2'; rw [Nat.mod_eq_of_lt h3_1_lt] at h3'; exact ⟨Or.inr h2', Or.inr (Or.inl h3')⟩
    · rw [Nat.mod_eq_of_lt h2_1_lt] at h2'; rw [Nat.mod_eq_of_lt h3_2_lt] at h3'; exact ⟨Or.inr h2', Or.inr (Or.inr h3')⟩

end CollatzRemake.p16__Graph13_TileMorphisms
