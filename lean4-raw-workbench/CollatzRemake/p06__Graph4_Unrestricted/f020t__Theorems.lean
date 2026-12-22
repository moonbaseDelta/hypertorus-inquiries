import CollatzRemake.p06__Graph4_Unrestricted.f018d__Defs
import CollatzRemake.p04__Graph3_Ternary.f010d__Defs

/-!
# Теоремы свободного рационального графа и L-системы (`p06__Graph4_Unrestricted.Theorems`)

В этом модуле мы исследуем внутреннюю симметрию 4-арного свободного дерева:
1. **Масштабирование L-системы (`lSystem_preserves_scaling`):** Умножение числителя
   и знаменателя на 3 коммутирует со всеми 4 операциями `lSystemStepDown` —
   это строго объясняет появление изоморфных вложенных поддеревьев на глубине.
2. **Самоподобие корня (`lSystem_root_red_self_loop`):** Шаг `red` из корня `1`
   переводит узел в `3/3`, запуская точную копию всего 4-арного дерева с масштабом 3.
3. **Граница отрицательной области (`blue_negative_threshold`):** Точный критерий
   выхода ветки `blue` в отрицательные рациональные числа ($q < 1/2$).
-/

namespace CollatzRemake.p06__Graph4_Unrestricted.f020t__Theorems

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p04__Graph3_Ternary

/-! ### Блок 1: Масштабирование, вложенность и отрицательный порог L-системы -/

/-- Масштабирование узла L-системы на одну ступень вглубь (умножение на `3/3`) -/
def scaleLNode3 (node : LNode) : LNode :=
  { rawNum := 3 * node.rawNum, depth := node.depth + 1 }

/-- **Теорема 1 (Коммутативность масштабирования и шага L-системы).**
Если узел масштабирован на `3/3` (`scaleLNode3 node`), то любой шаг `lSystemStepDown op`
даёт результат, в точности равный масштабированию обычного шага `scaleLNode3 (lSystemStepDown op node)`.
Именно эта теорема порождает повторяющиеся вложенные поддеревья на каждом уровне глубины. -/
theorem lSystem_preserves_scaling (op : FreeOp) (node : LNode) :
    lSystemStepDown op (scaleLNode3 node) = scaleLNode3 (lSystemStepDown op node) := by
  unfold lSystemStepDown scaleLNode3
  dsimp only
  congr 1
  have hpow : ((3 ^ (node.depth + 1) : Nat) : Int) = 3 * ((3 ^ node.depth : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    push_cast
    rfl
  rw [hpow]
  cases op <;> dsimp only <;> omega

/-- **Теорема 2 (Самовоспроизведение корня по ветке `red`).**
Первый красный шаг из корня `1` даёт несокращённый узел `3/3 = scaleLNode3 root`,
откуда по Теореме 1 следует, что ветка `red` от корня содержит точную
масштабированную копию всего бесконечного 4-арного дерева. -/
theorem lSystem_root_red_self_loop :
    lSystemStepDown .red { rawNum := 1, depth := 0 } =
    scaleLNode3 { rawNum := 1, depth := 0 } := by
  decide

/-- **Теорема 3 (Точный порог ухода в отрицательные дроби по ветке `blue`).**
Ветка `blue` ($q \mapsto \frac{2q - 1}{3}$) выводит число из положительной области
в строго отрицательную тогда и только тогда, когда $2 \cdot \text{num} < \text{den}$
(то есть $q < 1/2$, как в случае $q = 1/3 \mapsto -1/9$). -/
theorem blue_negative_threshold (q : QNum) (hneg : 2 * q.num < (q.den : Int)) :
    (freeStepDown .blue q).num < 0 := by
  unfold freeStepDown QNum.mkNorm
  dsimp only
  split
  · rename_i hg
    have hnum_neg : 2 * q.num - (q.den : Int) < 0 := by omega
    have hg_pos : (Nat.gcd (2 * q.num - (q.den : Int)).natAbs (3 * q.den) : Int) ≥ 1 := by omega
    exact Int.ediv_neg_of_neg_of_pos hnum_neg (by omega)
  · dsimp only
    omega


/-! ### Блок 2: Вложение тернарного графа в целочисленный скелет 4-арной L-системы -/

/-- Вспомогательная лемма: дробь `(3 * k) / 3` для `k : Nat` сокращается до целого `QNum.ofNat k`. -/
theorem mkNorm_three_mul (k : Nat) :
    QNum.mkNorm (3 * (k : Int)) 3 (by decide) = QNum.ofNat k := by
  unfold QNum.mkNorm QNum.ofNat
  dsimp only
  have hgcd : Nat.gcd (3 * (k : Int)).natAbs 3 = 3 := by
    have habs : (3 * (k : Int)).natAbs = 3 * k := by omega
    rw [habs]
    exact Nat.gcd_eq_right ⟨k, rfl⟩
  split
  · simp only [hgcd]
    congr 1
    omega
  · omega

/-- Для `den = 1` сокращение `QNum.mkNorm k 1` даёт `QNum.ofNat k`. -/
theorem mkNorm_one (k : Nat) :
    QNum.mkNorm (k : Int) 1 (by decide) = QNum.ofNat k := by
  unfold QNum.mkNorm QNum.ofNat
  dsimp only
  have hgcd : Nat.gcd (k : Int).natAbs 1 = 1 := Nat.gcd_one_right _
  split
  · simp only [hgcd]
    congr 1
    omega
  · omega

/-- **Теорема 4 (Вложение шага `p04__Graph3_Ternary` в 4-арный свободный граф).** -/
theorem ternary_embeds_in_freeRational {edge : TernaryEdge} {st nxt : TernaryState}
    (hstep : ternaryStepDown edge st = some nxt) :
    ∃ op : FreeOp,
      freeStepDown op (QNum.ofNat (2 * st.m - 1)) = QNum.ofNat (2 * nxt.m - 1) := by
  cases st with | mk m cb =>
  unfold ternaryStepDown at hstep
  dsimp only at hstep
  split at hstep
  · contradiction
  · rename_i hm_not_lt
    have hm1 : m ≥ 1 := by omega
    cases edge <;> dsimp only at hstep
    · split at hstep
      · simp only [Option.some.injEq] at hstep
        subst hstep
        refine ⟨.black1, ?_⟩
        unfold freeStepDown QNum.ofNat
        dsimp only [Int.ofNat_one]
        have heq : 4 * ((2 * m - 1 : Nat) : Int) + 1 = ((2 * (4 * m - 1) - 1 : Nat) : Int) := by omega
        rw [heq]
        exact mkNorm_one (2 * (4 * m - 1) - 1)
      · contradiction
    · split at hstep
      · contradiction
      · split at hstep
        · rename_i _ hmod0
          simp only [beq_iff_eq] at hmod0
          simp only [Option.some.injEq] at hstep
          subst hstep
          refine ⟨.black0, ?_⟩
          unfold freeStepDown QNum.ofNat
          dsimp only [Int.ofNat_one, Nat.mul_one]
          have heq : 8 * ((2 * m - 1 : Nat) : Int) - 1 = 3 * (((2 * ((8 * m - 3) / 3) - 1 : Nat) : Int)) := by omega
          rw [heq]
          exact mkNorm_three_mul (2 * ((8 * m - 3) / 3) - 1)
        · split at hstep
          · rename_i _ _ hmod1
            simp only [beq_iff_eq] at hmod1
            simp only [Option.some.injEq] at hstep
            subst hstep
            refine ⟨.red, ?_⟩
            unfold freeStepDown QNum.ofNat
            dsimp only [Int.ofNat_one, Nat.mul_one]
            have heq : 4 * ((2 * m - 1 : Nat) : Int) - 1 = 3 * (((2 * ((4 * m - 1) / 3) - 1 : Nat) : Int)) := by omega
            rw [heq]
            exact mkNorm_three_mul (2 * ((4 * m - 1) / 3) - 1)
          · contradiction
    · split at hstep
      · contradiction
      · rename_i hcond
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hcond
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hmod0 : m % 3 = 0 := by omega
        refine ⟨.blue, ?_⟩
        unfold freeStepDown QNum.ofNat
        dsimp only [Int.ofNat_one, Nat.mul_one]
        have heq : 2 * ((2 * m - 1 : Nat) : Int) - 1 = 3 * (((2 * (2 * m / 3) - 1 : Nat) : Int)) := by omega
        rw [heq]
        exact mkNorm_three_mul (2 * (2 * m / 3) - 1)


/-! ### Блок 3: Алгебра телепортаций и узлы стяжения в ℚ -/


/-- **Теорема 5 (Универсальное тождество телепортации `[B, K1] ≡ [K0]` в L-системе).**
В любой точке 4-арного дерева цепочка `blue -> black1` (длины 2) попадает в тот же
рациональный узел, что и один шаг `black0` (длины 1), с масштабированием на `3/3`. -/
theorem lSystem_teleportation_B_K1_eq_K0 (node : LNode) :
    lSystemStepDown .black1 (lSystemStepDown .blue node) =
    scaleLNode3 (lSystemStepDown .black0 node) := by
  unfold lSystemStepDown scaleLNode3
  dsimp only
  congr 1
  have hpow : ((3 ^ (node.depth + 1) : Nat) : Int) = 3 * ((3 ^ node.depth : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    push_cast
    rfl
  rw [hpow]
  omega

/-- **Теорема 6 (Четыре узла стяжения / неподвижные точки свободного графа в ℚ).**
Каждая из 4 операций имеет свой собственный «корень» (неподвижную точку $f(q) = q$):
* `red` стягивает в `+1` (натуральный корень);
* `blue` стягивает в `-1` (отрицательный корень);
* `black0` стягивает в `1/5` (рациональный узел);
* `black1` стягивает в `-1/3` (отрицательный рациональный узел). -/
theorem fixed_points_of_freeOps :
    freeStepDown .red (QNum.mkNorm 1 1) = QNum.mkNorm 1 1 ∧
    freeStepDown .blue (QNum.mkNorm (-1) 1) = QNum.mkNorm (-1) 1 ∧
    freeStepDown .black0 (QNum.mkNorm 1 5) = QNum.mkNorm 1 5 ∧
    freeStepDown .black1 (QNum.mkNorm (-1) 3) = QNum.mkNorm (-1) 3 := by
  decide


end CollatzRemake.p06__Graph4_Unrestricted.f020t__Theorems
