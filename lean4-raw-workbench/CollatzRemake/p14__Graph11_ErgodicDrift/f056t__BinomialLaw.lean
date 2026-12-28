import CollatzRemake.p14__Graph11_ErgodicDrift.f055t__Defs

/-!
# Аналитический биномиальный закон 2-адических весов (`p14__Graph11_ErgodicDrift.f056t__BinomialLaw`)

Доказывает для ПРОИЗВОЛЬНОГО $K \in \mathbb{N}$ (без ограничения на глубину окна):
* `oddStepsCount_succ_right`: разложение $(K+1)$-шагового веса
  $\text{oddStepsCount}(K+1, a) = \text{oddStepsCount}(K, a) + (T^K(a) \bmod 2)$.
* `oddStepsCount_pair_split`: **Лемма расщепления Паскаля** — на каждой паре $\{a, a + 2^K\}$
  веса $\text{oddStepsCount}(K+1, \cdot)$ принимают значения $\{w, w + 1\}$, где $w = \text{oddStepsCount}(K, a)$.
* `countCylindersWithWeight_eq_choose`: **Теорема биномиального распределения** —
  для любых $K, s \in \mathbb{N}$ количество цилиндров $a < 2^K$ с ровно $s$ нечётными
  шагами строго равно биномиальному коэффициенту $\binom{K}{s}$ (`Nat.choose K s`).
-/

namespace CollatzRemake.p14__Graph11_ErgodicDrift

open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.p13__Graph10_MergeUltrametric

/-- Разложение $(K+1)$-шагового веса через $K$-ю итерацию Терраса:
    $\text{oddStepsCount}(K+1, a) = \text{oddStepsCount}(K, a) + (T^K(a) \bmod 2)$ -/
theorem oddStepsCount_succ_right : ∀ (K a : Nat),
    oddStepsCount (K + 1) a = oddStepsCount K a + (terrasIter K a % 2)
  | 0, a => by simp [oddStepsCount, terrasIter]
  | K + 1, a => by
      have ih := oddStepsCount_succ_right K (terrasStep a)
      calc oddStepsCount (K + 2) a
          = a % 2 + oddStepsCount (K + 1) (terrasStep a) := rfl
        _ = a % 2 + (oddStepsCount K (terrasStep a) + terrasIter K (terrasStep a) % 2) := by
            rw [ih]
        _ = (a % 2 + oddStepsCount K (terrasStep a)) + terrasIter K (terrasStep a) % 2 := by
            rw [Nat.add_assoc]
        _ = oddStepsCount (K + 1) a + terrasIter (K + 1) a % 2 := rfl


/-- **Лемма расщепления Паскаля (`oddStepsCount_pair_split`):**
    Для любых $K, a \in \mathbb{N}$ пара чисел $(a, a + 2^K)$ имеет на $(K+1)$ тактах
    веса $(w, w + 1)$ или $(w + 1, w)$, где $w = \text{oddStepsCount}(K, a)$. -/
theorem oddStepsCount_pair_split (K a : Nat) :
    let w := oddStepsCount K a
    (oddStepsCount (K + 1) a = w ∧ oddStepsCount (K + 1) (a + 2 ^ K) = w + 1) ∨
    (oddStepsCount (K + 1) a = w + 1 ∧ oddStepsCount (K + 1) (a + 2 ^ K) = w) := by
  dsimp only
  have hw_shift : oddStepsCount K (a + 2 ^ K) = oddStepsCount K a := by
    have h0 := (adelic_transduction_invariance K a 1).2
    rwa [Nat.mul_one] at h0
  rw [oddStepsCount_succ_right K a, oddStepsCount_succ_right K (a + 2 ^ K), hw_shift]
  obtain ⟨u, hu_odd, hshift⟩ := terrasIter_shift_parity K a
  have hmod_a : terrasIter K a % 2 < 2 := Nat.mod_lt _ (by decide)
  have hmod_b : terrasIter K (a + 2 ^ K) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : terrasIter K a % 2 = 0 ∨ terrasIter K a % 2 = 1) with ha0 | ha1
  · left
    have hb1 : terrasIter K (a + 2 ^ K) % 2 = 1 := by omega
    omega
  · right
    have hb0 : terrasIter K (a + 2 ^ K) % 2 = 0 := by omega
    omega

/-- Вспомогательная лемма: разбиение суммы по диапазону `2^(K+1) = 2^K + 2^K` на две половины -/
theorem countP_range_two_pow_succ (K : Nat) (p : Nat → Bool) :
    (List.range (2 ^ (K + 1))).countP p =
    (List.range (2 ^ K)).countP (fun a => p a) +
    (List.range (2 ^ K)).countP (fun a => p (a + 2 ^ K)) := by
  have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by
    rw [Nat.pow_succ, Nat.mul_two]
  rw [hpow, List.range_add, List.countP_append, List.countP_map]
  congr 1
  congr 1
  funext a
  simp [Nat.add_comm]

/-- Вспомогательная лемма: подсчёт попаданий в `s` по парам `(f a, g a)`,
    расщепляющимся по правилу Паскаля -/
theorem countP_pascal_pair (l : List Nat) (f g : Nat → Nat) (w : Nat → Nat)
    (hsplit : ∀ a ∈ l, (f a = w a ∧ g a = w a + 1) ∨ (f a = w a + 1 ∧ g a = w a)) :
    ∀ s : Nat,
      l.countP (fun a => f a == s) + l.countP (fun a => g a == s) =
      l.countP (fun a => w a == s) +
      (match s with | 0 => 0 | s' + 1 => l.countP (fun a => w a == s')) := by
  have ind : ∀ (u v : Nat), (if (u == v) = true then 1 else 0) = (if u = v then 1 else 0) := by
    intro u v
    by_cases huv : u = v
    · simp [huv]
    · have hne : (u == v) = false := beq_eq_false_iff_ne.mpr huv
      simp [huv, hne]
  induction l with
  | nil =>
      intro s
      cases s <;> simp
  | cons x xs ih =>
      intro s
      simp only [List.countP_cons, ind]
      have hx := hsplit x (by simp)
      have ih_s := ih (fun a ha => hsplit a (by simp [ha])) s
      cases s with
      | zero =>
          dsimp only at ih_s ⊢
          rcases hx with ⟨hf, hg⟩ | ⟨hf, hg⟩ <;> split <;> split <;> split <;> omega
      | succ s' =>
          dsimp only at ih_s ⊢
          rcases hx with ⟨hf, hg⟩ | ⟨hf, hg⟩ <;> split <;> split <;> split <;> split <;> omega


/-- Биномиальный коэффициент $\binom{n}{k}$, определённый через рекурренту Паскаля -/
def binom : Nat → Nat → Nat
  | _, 0         => 1
  | 0, _ + 1     => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k

/-- **теорема биномиального распределения весов (`countCylindersWithWeight_eq_choose`):**
    Для ЛЮБОГО размера окна $K \in \mathbb{N}$ и любого числа нечётных шагов $s \in \mathbb{N}$
    число 2-адических цилиндров $a \in \{0, \dots, 2^K - 1\}$ с $\text{oddStepsCount } K\ a = s$
    строго равно биномиальному коэффициенту $\binom{K}{s}$ (`binom K s`). -/
theorem countCylindersWithWeight_eq_choose : ∀ (K s : Nat),
    countCylindersWithWeight K s = binom K s
  | 0, 0 => rfl
  | 0, s + 1 => rfl
  | K + 1, s => by
      unfold countCylindersWithWeight
      rw [countP_range_two_pow_succ]
      rw [countP_pascal_pair (List.range (2 ^ K))
            (fun a => oddStepsCount (K + 1) a)
            (fun a => oddStepsCount (K + 1) (a + 2 ^ K))
            (fun a => oddStepsCount K a)
            (fun a _ => oddStepsCount_pair_split K a) s]
      cases s with
      | zero =>
          have ih0 := countCylindersWithWeight_eq_choose K 0
          unfold countCylindersWithWeight at ih0
          simp [ih0, binom]
      | succ s' =>
          dsimp only
          have ih1 := countCylindersWithWeight_eq_choose K (s' + 1)
          have ih2 := countCylindersWithWeight_eq_choose K s'
          unfold countCylindersWithWeight at ih1 ih2
          rw [ih1, ih2]
          rfl


end CollatzRemake.p14__Graph11_ErgodicDrift
