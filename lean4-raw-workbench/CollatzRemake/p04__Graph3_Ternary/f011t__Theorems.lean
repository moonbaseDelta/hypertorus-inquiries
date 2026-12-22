import CollatzRemake.p04__Graph3_Ternary.f010d__Defs
import CollatzRemake.p03__Graph2_Towers.f009t__Theorems

/-!
# Вложение тернарного графа нечётных чисел в граф башен (`p04__Graph3_Ternary.Theorems`)

Финальный аккорд верификации: здесь мы доказываем, что каждое из трёх рёбер
тернарного графа (`rightBlue`, `centerRed`, `leftBlack`) точно моделируется
прыжками в `Graph2_Towers`, а значит **любое нечётное число `2m - 1`, достижимое
в тернарном графе от корня `1`, гарантированно сходится в `1` при классическом
процессе Коллатца**.
-/

namespace CollatzRemake.p04__Graph3_Ternary.f011t__Theorems

open CollatzRemake.p00__Core
open CollatzRemake.p01__Graph1_Binary
open CollatzRemake.p03__Graph2_Towers
open CollatzRemake.p03__Graph2_Towers.f009t__Theorems
open CollatzRemake.p04__Graph3_Ternary
open CollatzRemake.p02__Bridges

/-! ### Блок 1: Вложение каждого из 3 типов рёбер в `Graph2_Towers` -/


/-- **Теорема 1 (Вложение синего ребра `rightBlue`).**
Шаг вниз по `rightBlue` (`m ↦ 2m / 3`) в точности равен нулевому прыжку
`towerStepDown 0 m` в `Graph2_Towers`. -/
theorem rightBlue_embeds_in_towers {st nxt : TernaryState}
    (hstep : ternaryStepDown .rightBlue st = some nxt) :
    towerStepDown 0 st.m = some nxt.m := by
  unfold ternaryStepDown at hstep
  dsimp only at hstep
  split at hstep
  · contradiction
  · split at hstep
    · contradiction
    · rename_i hm_ge1 hcond
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      dsimp only
      have hge3 : st.m ≥ 3 := by omega
      have hmod0 : st.m % 3 = 0 := by omega
      exact (tower_fan_generators_mod3_eq0 st.m hge3 hmod0).1

/-- **Теорема 2 (Вложение красного ребра `centerRed`).**
Шаг вниз по `centerRed` в точности равен прыжку со ствола башни
на высоте `k = 2` (для `m % 3 = 0`) или `k = 1` (для `m % 3 = 1`) в `Graph2_Towers`. -/
theorem centerRed_embeds_in_towers {st nxt : TernaryState}
    (hstep : ternaryStepDown .centerRed st = some nxt) :
    ∃ k : Nat, towerStepDown k st.m = some nxt.m := by
  unfold ternaryStepDown at hstep
  dsimp only at hstep
  split at hstep
  · contradiction
  · split at hstep
    · contradiction
    · split at hstep
      · rename_i hm_ge1 hm_ne1 hmod0
        simp only [beq_iff_eq] at hm_ne1 hmod0
        simp only [Option.some.injEq] at hstep
        subst hstep
        dsimp only
        have hge3 : st.m ≥ 3 := by omega
        exact ⟨2, (tower_fan_generators_mod3_eq0 st.m hge3 hmod0).2⟩
      · split at hstep
        · rename_i hm_ge1 hm_ne1 _ hmod1
          simp only [beq_iff_eq] at hm_ne1 hmod1
          simp only [Option.some.injEq] at hstep
          subst hstep
          dsimp only
          have hgt1 : st.m > 1 := by omega
          exact ⟨1, tower_fan_generator_mod3_eq1 st.m hgt1 hmod1⟩
        · contradiction

/-- **Теорема 3 (Вложение чёрного ребра `leftBlack`).**
Если вершина `st.m` сама была порождена прыжком на высоте `k` из некоторого
родительского основания `parentBase` в `Graph2_Towers`, то шаг `leftBlack`
(`m ↦ 4m - 1`) в точности соответствует прыжку из того же `parentBase`
на высоте `k + 2` (соседний луч того же веера!). -/
theorem leftBlack_embeds_in_towers {st nxt : TernaryState} {k parentBase : Nat}
    (hparent : towerStepDown k parentBase = some st.m)
    (hstep : ternaryStepDown .leftBlack st = some nxt) :
    towerStepDown (k + 2) parentBase = some nxt.m := by
  unfold ternaryStepDown at hstep
  dsimp only at hstep
  split at hstep
  · contradiction
  · split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      dsimp only
      exact tower_fan_recurrence hparent
    · contradiction

/-! ### Блок 2: Сквозная теорема достижимости и сходимости Коллатца -/

/-- Индуктивный предикат достижимости состояния в тернарном графе от корня `1`. -/
inductive ReachableInTernary : TernaryState → Prop where
  | root : ReachableInTernary { m := 1, createdBy := none }
  | step {edge : TernaryEdge} {st nxt : TernaryState} :
      ReachableInTernary st → ternaryStepDown edge st = some nxt → ReachableInTernary nxt

/-- **Теорема 4 (Сквозное вложение `p04__Graph3_Ternary` в `Graph2_Towers`).**
Каждая вершина `st.m`, достижимая в тернарном графе от корня `1`, достижима
в графе башен `Graph2_Towers` (`ReachableInTowers st.m`) и имеет ровно одного
родителя-основание в веере. -/
theorem reachableInTernary_implies_towers {st : TernaryState}
    (h : ReachableInTernary st) :
    ReachableInTowers st.m ∧
    (st.m = 1 ∨ ∃ k parentBase, ReachableInTowers parentBase ∧ towerStepDown k parentBase = some st.m) := by
  induction h with
  | root =>
      exact ⟨ReachableInTowers.root, Or.inl rfl⟩
  | @step edge st nxt _ hstep ih =>
      obtain ⟨h_st_tow, h_st_fan⟩ := ih
      cases edge with
      | rightBlue =>
          have hj := rightBlue_embeds_in_towers hstep
          exact ⟨ReachableInTowers.step h_st_tow hj, Or.inr ⟨0, st.m, h_st_tow, hj⟩⟩
      | centerRed =>
          obtain ⟨k, hj⟩ := centerRed_embeds_in_towers hstep
          exact ⟨ReachableInTowers.step h_st_tow hj, Or.inr ⟨k, st.m, h_st_tow, hj⟩⟩
      | leftBlack =>
          rcases h_st_fan with hm1 | ⟨k, pBase, hp_tow, hp_jump⟩
          · -- Случай корня `st.m = 1`: `leftBlack` даёт `m = 3`, который в `Graph2` достигается из `1` за `k = 3`
            unfold ternaryStepDown at hstep
            dsimp only at hstep
            simp only [hm1] at hstep
            simp at hstep
            obtain ⟨_, hnxt⟩ := hstep
            subst hnxt
            dsimp only
            have hj13 : towerStepDown 3 1 = some 3 := by decide
            exact ⟨ReachableInTowers.step ReachableInTowers.root hj13,
                   Or.inr ⟨3, 1, ReachableInTowers.root, hj13⟩⟩
          · -- Общий случай: шаг вдоль существующего веера из `pBase` (`k ↦ k + 2`)
            have hj := leftBlack_embeds_in_towers hp_jump hstep
            exact ⟨ReachableInTowers.step hp_tow hj, Or.inr ⟨k + 2, pBase, hp_tow, hj⟩⟩


/-- Вспомогательная лемма: любое основание, достижимое в `Graph2_Towers`, положительно (`m ≥ 1`). -/
theorem reachableInTowers_ge1 {m : Nat} (h : ReachableInTowers m) : m ≥ 1 := by
  induction h with
  | root => decide
  | step _ hjump =>
      rw [towerStepDown_iff] at hjump
      obtain ⟨_, hu2, _, _, hm_eq⟩ := hjump
      omega

/-- **Теорема 5.**
Если состояние `st` достижимо в финальном тернарном графе нечётных чисел `p04__Graph3_Ternary`,
то для соответствующего нечётного натурального числа `n = 2 * st.m - 1`
существует число шагов `k`, за которое классическая функция Коллатца `cltzStep`
гарантированно приводит `n` в `1`. -/
theorem ternaryReachable_implies_collatz_converges {st : TernaryState}
    (h : ReachableInTernary st) :
    ∃ k : Nat, cltzIter k (2 * st.m - 1) = 1 := by
  have h_tow := (reachableInTernary_implies_towers h).1
  have h_bin := reachableInTowers_implies_inRootTree h_tow
  have hm_pos := reachableInTowers_ge1 h_tow
  have heq_idx : OrdIdx.fromCollatzNum (2 * st.m - 1) = OrdIdx.ofNat st.m := by
    unfold OrdIdx.fromCollatzNum OrdIdx.ofNat
    congr 1
    omega
  rw [← heq_idx] at h_bin
  exact inRootTree_implies_reaches_one (2 * st.m - 1) h_bin


end CollatzRemake.p04__Graph3_Ternary.f011t__Theorems
