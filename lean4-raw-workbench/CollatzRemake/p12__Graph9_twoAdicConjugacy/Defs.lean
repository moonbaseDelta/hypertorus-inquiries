import CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent

/-!
# 2-адическое сопряжение и адресация траекторий (`Graph9_2AdicConjugacy.Defs`)

Уровень 9: переводит кристаллографическую и макро-древесную структуру (`Graph5`–`Graph8`)
на двойственный язык 2-адических цилиндров $\mathbb{Z}_2$ и отображения Терраса:
* `terrasStep`: шаг Терраса $T(n) = n/2$ (чёт.) или $(3n+1)/2$ (нечёт.).
* `parityAddress m n`: $m$-битный 2-адический адрес траектории $Q_m(n) \in \{0, \dots, 2^m - 1\}$.
* `wordToParityBits`: точный морфизм из нормального языка $\mathcal{L}_{\text{norm}}$
  в битовый поток чётностей спуска (`B ↦ [1]`, `R ↦ [1,0]`, `K0 ↦ [1,0,0]`, `K1 ↦ [0,0]`).
-/

namespace CollatzRemake.p12__Graph9_twoAdicConjugacy

open CollatzRemake.p06__Graph4_Unrestricted

/-- Ускоренный шаг Терраса $T : \mathbb{N} \to \mathbb{N}$ -/
def terrasStep (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else (3 * n + 1) / 2

/-- $m$-битный 2-адический адрес чётностей $Q_m(n) = \sum_{i=0}^{m-1} (T^i(n) \bmod 2) \cdot 2^i$ -/
def parityAddress : Nat → Nat → Nat
  | 0, _     => 0
  | m + 1, n => (n % 2) + 2 * parityAddress m (terrasStep n)

/-- Локальный битовый блок одной операции при спуске вниз:
    * `B` ($2^1$) $\mapsto$ `[1]`
    * `R` ($2^2$) $\mapsto$ `[1, 0]`
    * `K0` ($2^3$) $\mapsto$ `[1, 0, 0]`
    * `K1` ($2^2$ внутри деления) $\mapsto$ `[0, 0]` -/
def opToParityBits : FreeOp → List Nat
  | .blue   => [1]
  | .red    => [1, 0]
  | .black0 => [1, 0, 0]
  | .black1 => [0, 0]

/-- Разбивает слово $W$ (путь $1 \to N$) на фрагменты вида `op :: K1^m` (с сохранением
    ведущей нечётной операции `op ∈ {B, R, K0}` в начале каждого фрагмента)
    и переводит траекторию спуска $N \to 1$ в точный битовый поток чётностей Терраса. -/
def wordToDescentBits (W : List FreeOp) : List Nat :=
  let rec go : List FreeOp → List FreeOp → List (List FreeOp) → List (List FreeOp)
    | [], cur, acc => if cur.isEmpty then acc else cur.reverse :: acc
    | .black1 :: rest, cur, acc => go rest (.black1 :: cur) acc
    | op :: rest, cur, acc =>
        let acc' := if cur.isEmpty then acc else cur.reverse :: acc
        go rest [op] acc'
  (go W [] []).flatten.flatMap opToParityBits


/-- Упаковывает список битов `[b₀, b₁, ..., b_{m-1}]` в натуральное число $\sum b_i 2^i$ -/
def bitsToNat : List Nat → Nat
  | []      => 0
  | b :: bs => b + 2 * bitsToNat bs

/-- **Теорема об ограниченности $m$-битного адреса (`parityAddress_lt`):**
    Для любых $m, n \in \mathbb{N}$ выполняется $0 \le Q_m(n) < 2^m$. -/
theorem parityAddress_lt : ∀ (m n : Nat), parityAddress m n < 2 ^ m
  | 0, _     => by simp [parityAddress]
  | m + 1, n => by
      simp only [parityAddress]
      have ih := parityAddress_lt m (terrasStep n)
      have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega


/-- **Лемма о 2-адической непрерывности шага Терраса (`terrasStep_mod_pow2`):**
    Если $a \equiv b \pmod{2^{m+1}}$, то $T(a) \equiv T(b) \pmod{2^m}$. -/
theorem terrasStep_mod_pow2 (m a b : Nat) (h : a % 2 ^ (m + 1) = b % 2 ^ (m + 1)) :
    terrasStep a % 2 ^ m = terrasStep b % 2 ^ m := by
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have ha_eq : a = 2 * 2 ^ m * (a / (2 * 2 ^ m)) + a % (2 * 2 ^ m) := by
    have h0 := (Nat.div_add_mod a (2 ^ (m + 1))).symm
    rwa [hpow] at h0
  have hb_eq : b = 2 * 2 ^ m * (b / (2 * 2 ^ m)) + a % (2 * 2 ^ m) := by
    have h0 := (Nat.div_add_mod b (2 ^ (m + 1))).symm
    rw [← h, hpow] at h0
    exact h0
  unfold terrasStep
  rw [ha_eq, hb_eq]
  by_cases heven : (a % (2 * 2 ^ m)) % 2 = 0
  · have ha_even : (2 * 2 ^ m * (a / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) % 2 = 0 := by
      rw [Nat.mul_assoc, Nat.mul_add_mod, heven]
    have hb_even : (2 * 2 ^ m * (b / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) % 2 = 0 := by
      rw [Nat.mul_assoc, Nat.mul_add_mod, heven]
    simp only [ha_even, hb_even, beq_self_eq_true, ↓reduceIte]
    have hdiv_a : (2 * 2 ^ m * (a / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) / 2 =
                  2 ^ m * (a / (2 * 2 ^ m)) + (a % (2 * 2 ^ m)) / 2 := by
      rw [Nat.mul_assoc, Nat.mul_add_div (by decide)]
    have hdiv_b : (2 * 2 ^ m * (b / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) / 2 =
                  2 ^ m * (b / (2 * 2 ^ m)) + (a % (2 * 2 ^ m)) / 2 := by
      rw [Nat.mul_assoc, Nat.mul_add_div (by decide)]
    rw [hdiv_a, hdiv_b, Nat.mul_add_mod, Nat.mul_add_mod]
  · have ha_odd : ((2 * 2 ^ m * (a / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) % 2 == 0) = false := by
      rw [beq_eq_false_iff_ne, Nat.mul_assoc, Nat.mul_add_mod]; omega
    have hb_odd : ((2 * 2 ^ m * (b / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) % 2 == 0) = false := by
      rw [beq_eq_false_iff_ne, Nat.mul_assoc, Nat.mul_add_mod]; omega
    simp only [ha_odd, hb_odd, Bool.false_eq_true, ↓reduceIte]
    have hc : 3 * (2 * 2 ^ m) = 2 * (2 ^ m * 3) := by
      rw [Nat.mul_left_comm 3 2 (2 ^ m), Nat.mul_comm 3 (2 ^ m)]
    have hdiv_a : (3 * (2 * 2 ^ m * (a / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) + 1) / 2 =
                  2 ^ m * (3 * (a / (2 * 2 ^ m))) + (3 * (a % (2 * 2 ^ m)) + 1) / 2 := by
      have hlin : 3 * (2 * 2 ^ m * (a / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) + 1 =
                  2 * (2 ^ m * (3 * (a / (2 * 2 ^ m)))) + (3 * (a % (2 * 2 ^ m)) + 1) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, hc, Nat.mul_assoc, Nat.mul_assoc, Nat.add_assoc]
      rw [hlin, Nat.mul_add_div (by decide)]
    have hdiv_b : (3 * (2 * 2 ^ m * (b / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) + 1) / 2 =
                  2 ^ m * (3 * (b / (2 * 2 ^ m))) + (3 * (a % (2 * 2 ^ m)) + 1) / 2 := by
      have hlin : 3 * (2 * 2 ^ m * (b / (2 * 2 ^ m)) + a % (2 * 2 ^ m)) + 1 =
                  2 * (2 ^ m * (3 * (b / (2 * 2 ^ m)))) + (3 * (a % (2 * 2 ^ m)) + 1) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, hc, Nat.mul_assoc, Nat.mul_assoc, Nat.add_assoc]
      rw [hlin, Nat.mul_add_div (by decide)]
    rw [hdiv_a, hdiv_b, Nat.mul_add_mod, Nat.mul_add_mod]


/-- **Теорема 2-адической локальности адреса (`parityAddress_congr`):**
    Если $a \equiv b \pmod{2^m}$, то их $m$-битные 2-адические адреса совпадают:
    $Q_m(a) = Q_m(b)$. -/
theorem parityAddress_congr : ∀ (m a b : Nat),
    a % 2 ^ m = b % 2 ^ m → parityAddress m a = parityAddress m b
  | 0, _, _, _ => rfl
  | m + 1, a, b, h => by
      simp only [parityAddress]
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      have hmod2 : a % 2 = b % 2 := by
        have h1 : (a % 2 ^ (m + 1)) % 2 = (b % 2 ^ (m + 1)) % 2 := congrArg (· % 2) h
        rw [hpow, Nat.mod_mul_left_mod, Nat.mod_mul_left_mod] at h1
        exact h1
      have hstep : terrasStep a % 2 ^ m = terrasStep b % 2 ^ m := terrasStep_mod_pow2 m a b h
      rw [hmod2, parityAddress_congr m (terrasStep a) (terrasStep b) hstep]



end CollatzRemake.p12__Graph9_twoAdicConjugacy
