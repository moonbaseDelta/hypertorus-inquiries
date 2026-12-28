import CollatzRemake.p15__Graph12_PermutohedronOrder.f062t__ScaleLowerBound
import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-!
# Единая диагонализация однобуквенных каскадов `{B, R, K0, K1}` (`p15__Graph12_PermutohedronOrder.f063t__OperatorCascades`)

Формально доказывает точные замкнутые формулы $k$-кратной итерации каждого из 4 операторов
относительно его 3-адической неподвижной точки $x_\alpha^* \in \{-1, +1, +1/5, -1/3\}$:
* `blue_cascade_exact`:   $B^k(x) = \frac{2^k(x + 1)}{3^k} - 1$ при $3^k \mid (x + 1)$ (и $x \ge 2$ при $k \ge 1$).
* `red_cascade_exact`:    $R^k(x) = \frac{4^k(x - 1)}{3^k} + 1$ при $3^k \mid (x - 1)$ (и $x \ge 1$).
* `black0_cascade_exact`: $5 \cdot K_0^k(x) - 1 = \frac{8^k(5x - 1)}{3^k}$ при $3^k \mid (5x - 1)$ (и $x \ge 1$).
* `black1_cascade_exact`: $3 \cdot K_1^k(x) + 1 = 4^k(3x + 1)$ безусловно для любого $x \ge 1$.
-/

namespace CollatzRemake.p15__Graph12_PermutohedronOrder

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p13__Graph10_MergeUltrametric
open CollatzRemake.p11__Graph8_MacroTree

/-- **1. Безусловный каскад `K1^k` (`black1_cascade_exact`):**
    Для любого узла $x$ с `resolveWordToNat P = some x` и любого $k \ge 0$ слово `P ++ List.replicate k .black1`
    разрешается в натуральное число $y$, удовлетворяющее $3y + 1 = 4^k (3x + 1)$. -/
theorem black1_cascade_exact : ∀ (k : Nat) (P : List FreeOp) (x : Nat),
    resolveWordToNat P = some x →
    ∃ y : Nat, resolveWordToNat (P ++ List.replicate k .black1) = some y ∧
      3 * y + 1 = 4 ^ k * (3 * x + 1)
  | 0, P, x, hP => by
      refine ⟨x, by simpa using hP, by simp⟩
  | k + 1, P, x, hP => by
      have h1 : resolveWordToNat (P ++ [.black1]) = some (4 * x + 1) :=
        resolveWordToNat_append_K1 P x hP
      obtain ⟨y, hy, heq⟩ := black1_cascade_exact k (P ++ [.black1]) (4 * x + 1) h1
      have hlist : P ++ List.replicate (k + 1) .black1 = (P ++ [.black1]) ++ List.replicate k .black1 := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hlist]
      refine ⟨y, hy, ?_⟩
      rw [heq, Nat.pow_succ]
      have hlin : 3 * (4 * x + 1) + 1 = 4 * (3 * x + 1) := by omega
      rw [hlin, Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc]

/-- **2. Синий каскад `B^k` (`blue_cascade_exact`):**
    Если $3^k \mid (x + 1)$ и при $k \ge 1$ выполнено $x \ge 2$, то $k$ синих шагов подряд
    разрешаются в $y$ с точным тождеством $3^k (y + 1) = 2^k (x + 1)$ (то есть $B^k(x) = \frac{2^k(x+1)}{3^k} - 1$). -/
theorem blue_cascade_exact : ∀ (k : Nat) (P : List FreeOp) (x : Nat),
    resolveWordToNat P = some x →
    (k ≥ 1 → x ≥ 2) →
    3 ^ k ∣ (x + 1) →
    ∃ y : Nat, resolveWordToNat (P ++ List.replicate k .blue) = some y ∧
      3 ^ k * (y + 1) = 2 ^ k * (x + 1)
  | 0, P, x, hP, _, _ => by
      refine ⟨x, by simpa using hP, by simp⟩
  | k + 1, P, x, hP, hx2, hdvd => by
      have hx_ge2 : x ≥ 2 := hx2 (by omega)
      have h3_dvd : 3 ∣ (x + 1) := Nat.dvd_trans ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩ hdvd
      have hmod3 : x % 3 = 2 := by omega
      have h1 : resolveWordToNat (P ++ [.blue]) = some ((2 * x - 1) / 3) :=
        resolveWordToNat_append_B P x hP hmod3
      have hstep_eq : 3 * ((2 * x - 1) / 3 + 1) = 2 * (x + 1) := by omega
      obtain ⟨m, hm⟩ := hdvd
      have hm_pos : m ≥ 1 := by
        have hp3 : 3 ^ (k + 1) ≥ 1 := Nat.pow_pos (by decide)
        cases m with
        | zero => simp at hm; omega
        | succ _ => omega
      have hnext_dvd : 3 ^ k ∣ ((2 * x - 1) / 3 + 1) := by
        refine ⟨2 * m, ?_⟩
        have h3eq : 3 * ((2 * x - 1) / 3 + 1) = 3 * (3 ^ k * (2 * m)) := by
          rw [hstep_eq, hm, Nat.pow_succ]
          have : 3 ^ k * 3 * m = 3 * (3 ^ k * m) := by
            rw [Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
          rw [this, ← Nat.mul_assoc 2 3, Nat.mul_comm 2 3, Nat.mul_assoc 3, Nat.mul_left_comm (3 ^ k) 2 m]
        omega
      have hnext_ge2 : k ≥ 1 → (2 * x - 1) / 3 ≥ 2 := by
        intro hk1
        have hp3k : 3 ^ k ≥ 3 := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have hpj : 3 ^ j ≥ 1 := Nat.pow_pos (by decide)
          rw [Nat.pow_succ]; omega
        have : x + 1 ≥ 3 ^ (k + 1) := by rw [hm]; exact Nat.le_mul_of_pos_right _ hm_pos
        rw [Nat.pow_succ] at this
        omega
      obtain ⟨y, hy, heq⟩ := blue_cascade_exact k (P ++ [.blue]) ((2 * x - 1) / 3) h1 hnext_ge2 hnext_dvd
      have hlist : P ++ List.replicate (k + 1) .blue = (P ++ [.blue]) ++ List.replicate k .blue := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hlist]
      refine ⟨y, hy, ?_⟩
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc, heq,
          Nat.mul_left_comm (2 ^ k) 3 _, hstep_eq, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

/-- **3. Красный каскад `R^k` (`red_cascade_exact`):**
    Если $x \ge 1$ и $3^k \mid (x - 1)$, то $k$ красных шагов подряд разрешаются в $y$
    с точным тождеством $3^k (y - 1) = 4^k (x - 1)$ (то есть $R^k(x) = \frac{4^k(x-1)}{3^k} + 1$). -/
theorem red_cascade_exact : ∀ (k : Nat) (P : List FreeOp) (x : Nat),
    resolveWordToNat P = some x →
    x ≥ 1 →
    3 ^ k ∣ (x - 1) →
    ∃ y : Nat, resolveWordToNat (P ++ List.replicate k .red) = some y ∧
      y ≥ 1 ∧ 3 ^ k * (y - 1) = 4 ^ k * (x - 1)
  | 0, P, x, hP, hx1, _ => by
      refine ⟨x, by simpa using hP, hx1, by simp⟩
  | k + 1, P, x, hP, hx1, hdvd => by
      have h3_dvd : 3 ∣ (x - 1) := Nat.dvd_trans ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩ hdvd
      have hmod3 : x % 3 = 1 := by omega
      have h1 : resolveWordToNat (P ++ [.red]) = some ((4 * x - 1) / 3) :=
        resolveWordToNat_append_R P x hP hmod3
      have hnext_ge1 : (4 * x - 1) / 3 ≥ 1 := by omega
      have hstep_eq : 3 * ((4 * x - 1) / 3 - 1) = 4 * (x - 1) := by omega
      obtain ⟨m, hm⟩ := hdvd
      have hnext_dvd : 3 ^ k ∣ ((4 * x - 1) / 3 - 1) := by
        refine ⟨4 * m, ?_⟩
        have h3eq : 3 * ((4 * x - 1) / 3 - 1) = 3 * (3 ^ k * (4 * m)) := by
          rw [hstep_eq, hm, Nat.pow_succ]
          have : 3 ^ k * 3 * m = 3 * (3 ^ k * m) := by
            rw [Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
          rw [this, ← Nat.mul_assoc 4 3, Nat.mul_comm 4 3, Nat.mul_assoc 3, Nat.mul_left_comm (3 ^ k) 4 m]
        omega
      obtain ⟨y, hy, hy1, heq⟩ := red_cascade_exact k (P ++ [.red]) ((4 * x - 1) / 3) h1 hnext_ge1 hnext_dvd
      have hlist : P ++ List.replicate (k + 1) .red = (P ++ [.red]) ++ List.replicate k .red := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hlist]
      refine ⟨y, hy, hy1, ?_⟩
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc, heq,
          Nat.mul_left_comm (4 ^ k) 3 _, hstep_eq, Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc]

/-- **4. Чёрный каскад `K0^k` (`black0_cascade_exact`):**
    Если $x \ge 1$ и $3^k \mid (5x - 1)$, то $k$ шагов `.black0` подряд разрешаются в $y$
    с точным тождеством $3^k (5y - 1) = 8^k (5x - 1)$. -/
theorem black0_cascade_exact : ∀ (k : Nat) (P : List FreeOp) (x : Nat),
    resolveWordToNat P = some x →
    x ≥ 1 →
    3 ^ k ∣ (5 * x - 1) →
    ∃ y : Nat, resolveWordToNat (P ++ List.replicate k .black0) = some y ∧
      y ≥ 1 ∧ 3 ^ k * (5 * y - 1) = 8 ^ k * (5 * x - 1)
  | 0, P, x, hP, hx1, _ => by
      refine ⟨x, by simpa using hP, hx1, by simp⟩
  | k + 1, P, x, hP, hx1, hdvd => by
      have h3_dvd : 3 ∣ (5 * x - 1) := Nat.dvd_trans ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩ hdvd
      have hmod3 : x % 3 = 2 := by omega
      have h1 : resolveWordToNat (P ++ [.black0]) = some ((8 * x - 1) / 3) :=
        resolveWordToNat_append_K0 P x hP hmod3
      have hnext_ge1 : (8 * x - 1) / 3 ≥ 1 := by omega
      have hstep_eq : 3 * (5 * ((8 * x - 1) / 3) - 1) = 8 * (5 * x - 1) := by omega
      obtain ⟨m, hm⟩ := hdvd
      have hnext_dvd : 3 ^ k ∣ (5 * ((8 * x - 1) / 3) - 1) := by
        refine ⟨8 * m, ?_⟩
        have h3eq : 3 * (5 * ((8 * x - 1) / 3) - 1) = 3 * (3 ^ k * (8 * m)) := by
          rw [hstep_eq, hm, Nat.pow_succ]
          have : 3 ^ k * 3 * m = 3 * (3 ^ k * m) := by
            rw [Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
          rw [this, ← Nat.mul_assoc 8 3, Nat.mul_comm 8 3, Nat.mul_assoc 3, Nat.mul_left_comm (3 ^ k) 8 m]
        omega
      obtain ⟨y, hy, hy1, heq⟩ := black0_cascade_exact k (P ++ [.black0]) ((8 * x - 1) / 3) h1 hnext_ge1 hnext_dvd
      have hlist : P ++ List.replicate (k + 1) .black0 = (P ++ [.black0]) ++ List.replicate k .black0 := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hlist]
      refine ⟨y, hy, hy1, ?_⟩
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc, heq,
          Nat.mul_left_comm (8 ^ k) 3 _, hstep_eq, Nat.mul_comm (8 ^ k) 8, Nat.mul_assoc]

end CollatzRemake.p15__Graph12_PermutohedronOrder
