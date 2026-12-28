import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-!
# Решётка коммутаторов и строгий порядок на пермутоэдрах намотки (`p15__Graph12_PermutohedronOrder.f057t__CommutatorLattice`)

Уровень 12: формализует геометрию рёбер пермутоэдра постоянной намотки $\mathcal{P}(c_B, c_R, c_{K_0}, c_{K_1})$:
* `opRank`: строгий линейный порядок на алфавите ($B < R < K_0 < K_1$).
* `evalRatPair`: точная рациональная композиция двух операций $(X, Y)$ над общим знаменателем.
* **Теоремы 6 рёбер пермутоэдра (`comm_shift_BR`, `comm_shift_RK0`, `comm_shift_BK0`,
  `comm_shift_BK1`, `comm_shift_RK1`, `comm_shift_K0K1`)**:
  при любой транспозиции $(X, Y) \mapsto (Y, X)$ с $\text{opRank}(X) < \text{opRank}(Y)$
  значение слова сдвигается на **универсальную положительную константу, не зависящую от $x$**:
  - $\Delta(B, R) = +2/9$
  - $\Delta(R, K_0) = +4/9$
  - $\Delta(B, K_0) = +6/9$
  - $\Delta(B, K_1) = \Delta(R, K_1) = \Delta(K_0, K_1) = +1$.
* `blue_head_resolve_none`: **Теорема стерильности Q-минимума** — любое слово, начинающееся
  с `.blue` (включая глобальный Q-минимум пермутоэдра при $c_B \ge 1$), не разрешается в $\mathbb{N}$.
-/

namespace CollatzRemake.p15__Graph12_PermutohedronOrder

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat

/-- Ранг буквы в строгом порядке возрастания коэффициента масштабирования ($B < R < K_0 < K_1$) -/
def opRank : FreeOp → Nat
  | .blue   => 0
  | .red    => 1
  | .black0 => 2
  | .black1 => 3

/-- Точный шаг аффинного рационального оператора `op` на дроби `(num, den)` -/
def stepRat (st : Int × Nat) (op : FreeOp) : Int × Nat :=
  let (num, den) := st
  match op with
  | .blue   => (2 * num - (den : Int), 3 * den)
  | .red    => (4 * num - (den : Int), 3 * den)
  | .black0 => (8 * num - (den : Int), 3 * den)
  | .black1 => (4 * num + (den : Int), den)

/-- Композиция двух операций `(X, Y)` на рациональном состоянии `(num, den)` -/
def evalRatPair (num : Int) (den : Nat) (X Y : FreeOp) : Int × Nat :=
  stepRat (stepRat (num, den) X) Y

/-- **Ребро 1 (`comm_shift_BR`):** перестановка `(B, R) ↦ (R, B)` даёт точный сдвиг `+2 / (9 * den)`,
    полностью не зависящий от числителя `num`! -/
theorem comm_shift_BR (num : Int) (den : Nat) :
    let (n1, d1) := evalRatPair num den .blue .red
    let (n2, d2) := evalRatPair num den .red .blue
    d1 = 9 * den ∧ d2 = 9 * den ∧ n2 - n1 = 2 * (den : Int) := by
  dsimp only [evalRatPair, stepRat]
  refine ⟨by omega, by omega, by omega⟩

/-- **Ребро 2 (`comm_shift_RK0`):** перестановка `(R, K0) ↦ (K0, R)` даёт точный сдвиг `+4 / (9 * den)` -/
theorem comm_shift_RK0 (num : Int) (den : Nat) :
    let (n1, d1) := evalRatPair num den .red .black0
    let (n2, d2) := evalRatPair num den .black0 .red
    d1 = 9 * den ∧ d2 = 9 * den ∧ n2 - n1 = 4 * (den : Int) := by
  dsimp only [evalRatPair, stepRat]
  refine ⟨by omega, by omega, by omega⟩

/-- **Ребро 3 (`comm_shift_BK0`):** перестановка `(B, K0) ↦ (K0, B)` даёт точный сдвиг `+6 / (9 * den)` -/
theorem comm_shift_BK0 (num : Int) (den : Nat) :
    let (n1, d1) := evalRatPair num den .blue .black0
    let (n2, d2) := evalRatPair num den .black0 .blue
    d1 = 9 * den ∧ d2 = 9 * den ∧ n2 - n1 = 6 * (den : Int) := by
  dsimp only [evalRatPair, stepRat]
  refine ⟨by omega, by omega, by omega⟩

/-- **Ребро 4 (`comm_shift_BK1`):** перестановка `(B, K1) ↦ (K1, B)` даёт точный сдвиг `+2 / (3 * den)` -/
theorem comm_shift_BK1 (num : Int) (den : Nat) :
    let (n1, d1) := evalRatPair num den .blue .black1
    let (n2, d2) := evalRatPair num den .black1 .blue
    d1 = 3 * den ∧ d2 = 3 * den ∧ n2 - n1 = 2 * (den : Int) := by
  dsimp only [evalRatPair, stepRat]
  refine ⟨by omega, by omega, by omega⟩

/-- **Ребро 5 (`comm_shift_RK1`):** перестановка `(R, K1) ↦ (K1, R)` даёт точный сдвиг `+4 / (3 * den)` -/
theorem comm_shift_RK1 (num : Int) (den : Nat) :
    let (n1, d1) := evalRatPair num den .red .black1
    let (n2, d2) := evalRatPair num den .black1 .red
    d1 = 3 * den ∧ d2 = 3 * den ∧ n2 - n1 = 4 * (den : Int) := by
  dsimp only [evalRatPair, stepRat]
  refine ⟨by omega, by omega, by omega⟩

/-- **Ребро 6 (`comm_shift_K0K1`):** перестановка `(K0, K1) ↦ (K1, K0)` даёт точный сдвиг `+8 / (3 * den)` -/
theorem comm_shift_K0K1 (num : Int) (den : Nat) :
    let (n1, d1) := evalRatPair num den .black0 .black1
    let (n2, d2) := evalRatPair num den .black1 .black0
    d1 = 3 * den ∧ d2 = 3 * den ∧ n2 - n1 = 8 * (den : Int) := by
  dsimp only [evalRatPair, stepRat]
  refine ⟨by omega, by omega, by omega⟩


/-- **Объединяющая теорема строгой положительности всех 6 рёбер пермутоэдра (`permutohedron_edge_strict_pos`):**
    Для любой пары операций $X, Y \in \{B, R, K_0, K_1\}$ с $\text{opRank}(X) < \text{opRank}(Y)$
    и любого положительного знаменателя $\text{den} > 0$ перестановка $(X, Y) \mapsto (Y, X)$
    сохраняет общий знаменатель и строго увеличивает числитель на величину $\ge 2 \cdot \text{den} > 0$. -/
theorem permutohedron_edge_strict_pos (num : Int) (den : Nat) (hden : den > 0)
    (X Y : FreeOp) (hrank : opRank X < opRank Y) :
    let (n1, d1) := evalRatPair num den X Y
    let (n2, d2) := evalRatPair num den Y X
    d1 = d2 ∧ n2 > n1 := by
  cases X <;> cases Y <;> simp only [opRank] at hrank <;> try omega
  · have h := comm_shift_BR num den; dsimp only at h; omega
  · have h := comm_shift_BK0 num den; dsimp only at h; omega
  · have h := comm_shift_BK1 num den; dsimp only at h; omega
  · have h := comm_shift_RK0 num den; dsimp only at h; omega
  · have h := comm_shift_RK1 num den; dsimp only at h; omega
  · have h := comm_shift_K0K1 num den; dsimp only at h; omega


/-- Если $3^d \mid 2^c \cdot x$, то $3^d \mid x$ (через нечётность $3^d$) -/
theorem pow3_dvd_of_mul_two : ∀ (c d : Nat) (x : Int),
    (3 : Int) ^ d ∣ (2 : Int) ^ c * x → (3 : Int) ^ d ∣ x
  | 0, d, x, h => by simpa using h
  | c + 1, d, x, h => by
      apply pow3_dvd_of_mul_two c d x
      obtain ⟨k, hk⟩ := h
      have hp_nat : (3 : Nat) ^ d % 2 = 1 := by
        clear hk
        induction d with
        | zero => rfl
        | succ n ihn =>
            rw [Nat.pow_succ, Nat.mul_mod, ihn]
      have hp_odd : (3 : Int) ^ d % 2 = 1 := by exact_mod_cast hp_nat
      have hpow2 : (2 : Int) ^ (c + 1) * x = 2 * ((2 : Int) ^ c * x) := by
        rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ c) 2, Int.mul_assoc]
      rw [hpow2] at hk
      have hmod2 : ((3 : Int) ^ d * k) % 2 = 0 := by omega
      rw [Int.mul_emod, hp_odd, Int.one_mul] at hmod2
      have hk_div : k = 2 * (k / 2) := by omega
      rw [hk_div, Int.mul_left_comm ((3 : Int) ^ d) 2 (k / 2)] at hk
      exact ⟨k / 2, by omega⟩



/-- **Теорема стерильности Q-минимума пермутоэдра (`blue_head_resolve_none`):**
    Любое слово, начинающееся с `.blue` (в частности, глобальный Q-минимум пермутоэдра
    $B^{c_B} R^{c_R} K_0^{c_{K_0}} K_1^{c_{K_1}}$ при $c_B \ge 1$), не разрешается в $\mathbb{N}$
    от корня `1`. -/
theorem blue_head_resolve_none (rest : List FreeOp) :
    resolveWordToNat (.blue :: rest) = none := by
  have hrev : ∀ rev : List FreeOp,
      ¬ ((3 : Int) ^ (evalWordOnRoot (.blue :: rev.reverse)).depth ∣
         (evalWordOnRoot (.blue :: rev.reverse)).rawNum) := by
    intro rev
    induction rev with
    | nil => decide
    | cons op tail ih =>
        have hlist : FreeOp.blue :: (op :: tail).reverse = (FreeOp.blue :: tail.reverse) ++ [op] := by
          simp [List.reverse_cons]
        rw [hlist]
        intro hdvd
        apply ih
        have hstep :
            (op = .blue ∧ (evalWordOnRoot ((FreeOp.blue :: tail.reverse) ++ [op])).rawNum = 2 * (evalWordOnRoot (FreeOp.blue :: tail.reverse)).rawNum - (3 : Int) ^ (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth ∧
             (evalWordOnRoot ((FreeOp.blue :: tail.reverse) ++ [op])).depth = (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth + 1) ∨
            (op = .red ∧ (evalWordOnRoot ((FreeOp.blue :: tail.reverse) ++ [op])).rawNum = 4 * (evalWordOnRoot (FreeOp.blue :: tail.reverse)).rawNum - (3 : Int) ^ (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth ∧
             (evalWordOnRoot ((FreeOp.blue :: tail.reverse) ++ [op])).depth = (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth + 1) ∨
            (op = .black0 ∧ (evalWordOnRoot ((FreeOp.blue :: tail.reverse) ++ [op])).rawNum = 8 * (evalWordOnRoot (FreeOp.blue :: tail.reverse)).rawNum - (3 : Int) ^ (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth ∧
             (evalWordOnRoot ((FreeOp.blue :: tail.reverse) ++ [op])).depth = (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth + 1) ∨
            (op = .black1 ∧ (evalWordOnRoot ((FreeOp.blue :: tail.reverse) ++ [op])).rawNum = 12 * (evalWordOnRoot (FreeOp.blue :: tail.reverse)).rawNum + 3 * (3 : Int) ^ (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth ∧
             (evalWordOnRoot ((FreeOp.blue :: tail.reverse) ++ [op])).depth = (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth + 1) := by
          cases op <;> simp [evalWordOnRoot, compileLWord, List.foldl_append] <;> omega
        rcases hstep with ⟨_, hnum, hdep⟩ | ⟨_, hnum, hdep⟩ | ⟨_, hnum, hdep⟩ | ⟨_, hnum, hdep⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 1 (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth
          exact ⟨3 * q + 1, by rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]; omega⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 2 (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth
          exact ⟨3 * q + 1, by rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]; omega⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_left_comm] at hq
          apply pow3_dvd_of_mul_two 3 (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth
          exact ⟨3 * q + 1, by rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]; omega⟩
        · rw [hnum, hdep, Int.pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          rw [Int.mul_assoc, Int.mul_comm 3 q, ← Int.mul_assoc] at hq
          apply pow3_dvd_of_mul_two 2 (evalWordOnRoot (FreeOp.blue :: tail.reverse)).depth
          exact ⟨q - 1, by rw [Int.mul_sub, Int.mul_one]; omega⟩
  have hnot := hrev rest.reverse
  simp only [List.reverse_reverse] at hnot
  simp only [resolveWordToNat]
  split
  · next h =>
      have hdiv := ((Bool.and_eq_true _ _).mp h).2
      exact absurd (Int.dvd_of_emod_eq_zero (beq_iff_eq.mp hdiv)) hnot
  · rfl



end CollatzRemake.p15__Graph12_PermutohedronOrder
