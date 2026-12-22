import CollatzRemake.p03__Graph2_Towers.f007d__Defs
import CollatzRemake.p02__Bridges.f006t__NatToBinary

/-!
# Вложенность графа башен в бинарный граф (`Graph2_Towers.Theorems`)

В этом модуле мы формально доказываем, что `Graph2_Towers` является корректным
сжатием (редукцией) бинарного графа `p01__Graph1_Binary`, при котором:
* вершины `[N]` вкладываются в чётные индексы `Graph1`;
* все промежуточные `k` шагов внутри башни проходят строго по полуцелым вершинам `[X.5]`
  и «выпадают» при переходе на уровень оснований;
* достижимость из корня `1` в `Graph2` автоматически влечёт достижимость в `Graph1`
  и сходимость соответствующего нечётного числа в классической задаче Коллатца.
-/

namespace CollatzRemake.p03__Graph2_Towers.f009t__Theorems

open CollatzRemake.p00__Core
open CollatzRemake.p01__Graph1_Binary
open CollatzRemake.p03__Graph2_Towers
open CollatzRemake.p02__Bridges

/-! ### Блок 1: Вложение вершин и «выпадение» полуцелых `[X.5]`-этажей -/

/-- **Теорема 1 (Инъективность вложения оснований).**
Разным натуральным основаниям `N₁ ≠ N₂` соответствуют разные вершины в `p01__Graph1_Binary`. -/
theorem base_embedding_injective {N₁ N₂ : Nat}
    (h : OrdIdx.ofNat N₁ = OrdIdx.ofNat N₂) : N₁ = N₂ := by
  unfold OrdIdx.ofNat at h
  injection h with hd
  omega

/-- Вспомогательная лемма: при подъёме по башне удвоенный индекс остаётся `≥ 2`. -/
theorem leftStepN_ge2 (idx : OrdIdx) (k : Nat) (hu : idx.doubled ≥ 2) :
    (leftStepN k idx).doubled ≥ 2 := by
  induction k with
  | zero => exact hu
  | succ k ih =>
      unfold leftStepN
      dsimp only
      omega

/-- **Теорема 2 (Теорема о «выпадении» `[X.5]`-вершин).**
Если мы стартуем из целого основания `[N]` (`N ≥ 1`) и поднимаемся по башне
на любое ненулевое число шагов `j ≥ 1`, то мы гарантированно находимся
в полуцелой вершине вида `[X.5]` (удвоенный индекс нечётен: `doubled % 2 = 1`).
Таким образом, внутри башни нет ни одного целого основания `[M]`. -/
theorem tower_intermediate_floors_are_half (N j : Nat) (hN : N ≥ 1) (hj : j ≥ 1) :
    (leftStepN j (OrdIdx.ofNat N)).doubled % 2 = 1 := by
  cases j with
  | zero => omega
  | succ j' =>
      have hge : (leftStepN j' (OrdIdx.ofNat N)).doubled ≥ 2 :=
        leftStepN_ge2 (OrdIdx.ofNat N) j' (by unfold OrdIdx.ofNat; dsimp only; omega)
      unfold leftStepN
      dsimp only
      omega

/-! ### Блок 2: Симуляция прыжка `Graph2` цепочкой шагов `Graph1` -/

/-- Вспомогательная лемма: склейка двух последовательных маршрутов `ReachesBy` в `Graph1`. -/
theorem reachesBy_append {a b c : OrdIdx} {p₁ p₂ : List BinaryDir}
    (h₁ : ReachesBy a p₁ b) (h₂ : ReachesBy b p₂ c) :
    ReachesBy a (p₁ ++ p₂) c := by
  induction p₁ generalizing a with
  | nil =>
      unfold ReachesBy at h₁
      subst h₁
      exact h₂
  | cons d ds ih =>
      unfold ReachesBy at h₁ ⊢
      obtain ⟨mid, hstep, hrest⟩ := h₁
      exact ⟨mid, hstep, ih hrest⟩

/-- Вспомогательная лемма: `k` шагов функции `leftStepN` в точности соответствуют
    цепочке из `k` левых рёбер `List.replicate k .left` в `p01__Graph1_Binary`. -/
theorem leftStepN_reachesBy (idx : OrdIdx) (k : Nat) (hu : idx.doubled ≥ 2) :
    ReachesBy idx (List.replicate k .left) (leftStepN k idx) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hge := leftStepN_ge2 idx k hu
      have hstep : stepDown .left (leftStepN k idx) = some (leftStepN (k + 1) idx) := by
        unfold stepDown
        simp only [leftStepN]
        split
        · omega
        · rfl
      have hlast : ReachesBy (leftStepN k idx) [.left] (leftStepN (k + 1) idx) :=
        ⟨leftStepN (k + 1) idx, hstep, rfl⟩
      rw [List.replicate_succ']
      exact reachesBy_append ih hlast

/-- **Теорема 3 (теорема симуляции / вложения ребра).**
Если в `Graph2_Towers` существует прыжок из основания `N` в основание `M`
с подъёмом на высоту `k` (`towerStepDown k N = some M`), то в `p01__Graph1_Binary`
существует точный маршрут из `[N]` в `[M]`, состоящий из `k` левых шагов
по башне и одного правого бокового прыжка (`List.replicate k .left ++ [.right]`). -/
theorem towerStepDown_simulates_graph1 {k N M : Nat}
    (hjump : towerStepDown k N = some M) :
    ReachesBy (OrdIdx.ofNat N) (List.replicate k .left ++ [.right]) (OrdIdx.ofNat M) := by
  unfold towerStepDown at hjump
  dsimp only at hjump
  split at hjump
  · contradiction
  · rename_i hN_not_lt
    have hN : N ≥ 1 := by omega
    cases hright : stepDown .right (leftStepN k (OrdIdx.ofNat N)) with
    | none => rw [hright] at hjump; contradiction
    | some target =>
        rw [hright] at hjump
        simp only [Option.some.injEq] at hjump
        have htarget_eq : OrdIdx.ofNat M = target := by
          subst hjump
          unfold stepDown at hright
          dsimp only at hright
          split at hright
          · contradiction
          · split at hright
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              simp only [Option.some.injEq] at hright
              cases target with | mk td =>
              injection hright with htd
              unfold OrdIdx.ofNat
              dsimp only
              congr 1
              omega
            · contradiction
        rw [htarget_eq]
        have h_climb := leftStepN_reachesBy (OrdIdx.ofNat N) k (by unfold OrdIdx.ofNat; dsimp only; omega)
        have h_side : ReachesBy (leftStepN k (OrdIdx.ofNat N)) [.right] target :=
          ⟨target, hright, rfl⟩
        exact reachesBy_append h_climb h_side

/-! ### Блок 3: Наследование достижимости из корня -/

/-- Предикат достижимости основания `M` в `Graph2_Towers` из корня `1`. -/
def InTowerTree (M : Nat) : Prop :=
  ∃ heights : List Nat, towerGraph.trace 1 heights ≠ none ∧
    ∃ path : List Nat, towerGraph.trace 1 heights = some path ∧ path.getLast? = some M

/-- Упрощённый индуктивный предикат достижимости в `Graph2_Towers` (удобнее для индукции). -/
inductive ReachableInTowers : Nat → Prop where
  | root : ReachableInTowers 1
  | step {k N M : Nat} : ReachableInTowers N → towerStepDown k N = some M → ReachableInTowers M

/-- **Теорема 4 (Трансляция достижимости и сходимость Коллатца).**
Любое основание `M`, достижимое в `Graph2_Towers` из корня `1`, автоматически
лежит в дереве корня `InRootTree` первого графа — а следовательно, для нечётного
числа `2 * M - 1` классическая последовательность Коллатца гарантированно приходит в `1`. -/
theorem reachableInTowers_implies_inRootTree {M : Nat} (h : ReachableInTowers M) :
    InRootTree (OrdIdx.ofNat M) := by
  induction h with
  | root =>
      exact ⟨[], rfl⟩
  | @step k N M _ hjump ih =>
      obtain ⟨p₁, hp₁⟩ := ih
      have hp₂ := towerStepDown_simulates_graph1 hjump
      exact ⟨p₁ ++ (List.replicate k .left ++ [.right]), reachesBy_append hp₁ hp₂⟩





/-! ### Блок 4: Теорема о веере `M₂ = 4M₁ - 1` (мост к тернарному графу) -/



/-- **Вспомогательная лемма (арифметическая расшифровка прыжка `towerStepDown`).**
Прыжок на высоте `k` из основания `N` попадает в основание `M` тогда и только тогда,
когда `N ≥ 1`, удвоенный индекс этажа `u = (leftStepN k (OrdIdx.ofNat N)).doubled`
удовлетворяет `u ≥ 2`, `u % 3 = 0`, `u ≠ 3`, и при этом `M = u / 3`. -/
theorem towerStepDown_iff (k N M : Nat) :
    towerStepDown k N = some M ↔
      N ≥ 1 ∧
      let u := (leftStepN k (OrdIdx.ofNat N)).doubled
      u ≥ 2 ∧ u % 3 = 0 ∧ u ≠ 3 ∧ M = u / 3 := by
  unfold towerStepDown stepDown
  dsimp only
  constructor
  · intro h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i hN _ target heq
        simp only [Option.some.injEq] at h
        split at heq
        · contradiction
        · split at heq
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
            simp only [Option.some.injEq] at heq
            subst heq h
            dsimp only
            refine ⟨by omega, by omega, hcond.1, hcond.2, by omega⟩
          · contradiction
  · rintro ⟨hN, hu2, hmod, hne, hM⟩
    split
    · omega
    · have hcond : ((leftStepN k (OrdIdx.ofNat N)).doubled % 3 == 0 &&
                    (leftStepN k (OrdIdx.ofNat N)).doubled != 3) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
        exact ⟨hmod, hne⟩
      have hif : (if (leftStepN k (OrdIdx.ofNat N)).doubled < 2 then none
        else if ((leftStepN k (OrdIdx.ofNat N)).doubled % 3 == 0 &&
                 (leftStepN k (OrdIdx.ofNat N)).doubled != 3) = true then
          some (OrdIdx.mk (2 * (leftStepN k (OrdIdx.ofNat N)).doubled / 3))
        else none) = some (OrdIdx.mk (2 * (leftStepN k (OrdIdx.ofNat N)).doubled / 3)) := by
        split
        · omega
        · rfl
      rw [hif]
      dsimp only
      congr 1
      generalize (leftStepN k (OrdIdx.ofNat N)).doubled = u at hu2 hmod hne hM ⊢
      omega

/-- **Теорема 5 (Закон соседних лучей веера: `M₂ = 4M₁ - 1`).**
Если из основания `N` на высоте `k` существует боковой выход в основание `M₁`
(`towerStepDown k N = some M₁`), то через два этажа вверх (на высоте `k + 2`)
гарантированно существует выход в основание `M₂ = 4 * M₁ - 1`. -/
theorem tower_fan_recurrence {k N M₁ : Nat}
    (h₁ : towerStepDown k N = some M₁) :
    towerStepDown (k + 2) N = some (4 * M₁ - 1) := by
  rw [towerStepDown_iff] at h₁ ⊢
  obtain ⟨hN, hu2, hmod, hne, hM⟩ := h₁
  have h_u2 : (leftStepN (k + 2) (OrdIdx.ofNat N)).doubled =
      4 * (leftStepN k (OrdIdx.ofNat N)).doubled - 3 := by
    simp only [leftStepN]
    omega
  refine ⟨hN, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Теорема 6 (Стартовые лучи веера из п. «Заход на исключительно нечётные числа»).**
Показывает точные формулы первых генерирующих выходов из основания `N`:
1. При `N % 3 = 0` и `N ≥ 3`: выход прямо из основания (`k = 0`) даёт `2 * N / 3`,
   а первый выход со ствола башни (`k = 2`) даёт `(8 * N - 3) / 3`. -/
theorem tower_fan_generators_mod3_eq0 (N : Nat) (hN : N ≥ 3) (hmod : N % 3 = 0) :
    towerStepDown 0 N = some (2 * N / 3) ∧
    towerStepDown 2 N = some ((8 * N - 3) / 3) := by
  constructor
  · rw [towerStepDown_iff]
    simp only [leftStepN, OrdIdx.ofNat]
    refine ⟨by omega, by omega, by omega, by omega, trivial⟩
  · rw [towerStepDown_iff]
    simp only [leftStepN, OrdIdx.ofNat]
    have h_eq2 : 2 * (2 * (2 * N) - 1) - 1 = 8 * N - 3 := by omega
    rw [h_eq2]
    refine ⟨by omega, by omega, by omega, by omega, rfl⟩

/-- 2. При `N % 3 = 1` и `N > 1`: первый выход со ствола башни (`k = 1`) даёт `(4 * N - 1) / 3`. -/
theorem tower_fan_generator_mod3_eq1 (N : Nat) (hN : N > 1) (hmod : N % 3 = 1) :
    towerStepDown 1 N = some ((4 * N - 1) / 3) := by
  rw [towerStepDown_iff]
  simp only [leftStepN, OrdIdx.ofNat]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩




end CollatzRemake.p03__Graph2_Towers.f009t__Theorems
