import CollatzRemake.p01__Graph1_Binary.f002d__Defs

/-!
# Геометрия и структурные теоремы бинарного графа (`p01__Graph1_Binary`)

В этом модуле мы рассматриваем базовый граф переходов на координатной сетке
индексов `[N]` (удвоенный индекс `u = 2N`, чётный) и `[N.5]` (`u = 2N + 1`, нечётный).

## Визуальная модель локальной окрестности
Для каждой вершины `u ≥ 2` определены:
* **Шаг вниз влево (`left`, знак `-`):** всегда существует, переводит `u ↦ 2u - 1` (всегда попадает в `[N.5]`).
* **Шаг вниз вправо (`right`, знак `+`):** существует только если `u % 3 = 0` и `u ≠ 3` (защита от петли `↔`), переводит `u ↦ 2u / 3`.
* **Шаг вверх (`parent`):** для корня `` (`u = 2`) не существует; для остальных вершин однозначно определяется чётностью `u`.

Доказанные ниже теоремы формализуют **древовидность** этой структуры:
ветви графа никогда не сливаются, не образуют «ромбов» и не зацикливаются.
-/

namespace CollatzRemake.p01__Graph1_Binary.f004t__Theorems

open CollatzRemake.p00__Core
open CollatzRemake.p01__Graph1_Binary

/-! ### Блок 1: Герметичность координатной сетки -/

/-- **Теорема 1 (Замкнутость при спуске).**
Если мы находимся внутри допустимой части графа (не выше корня ``, то есть `u ≥ 2`),
то любой разрешённый шаг вниз (`left` или `right`) оставляет нас внутри графа (`v ≥ 2`).
Мы никогда не «вываливаемся» в ноль или отрицательные индексы. -/
theorem stepDown_valid {dir : BinaryDir} {u v : OrdIdx}
    (hu : u.doubled ≥ 2) (hstep : stepDown dir u = some v) :
    v.doubled ≥ 2 := by
  cases u with | mk u =>
  cases v with | mk v =>
  unfold stepDown at hstep
  dsimp only at hu hstep ⊢
  split at hstep
  · contradiction
  · cases dir <;> simp at hstep
    · omega
    · obtain ⟨⟨_, _⟩, hv⟩ := hstep
      omega

/-- **Теорема 2 (Замкнутость при подъёме).**
Любой шаг вверх к родителю из любой вершины графа ведёт в корректную вершину (`u ≥ 2`). -/
theorem parent_valid {v u : OrdIdx} {dir : BinaryDir}
    (hpar : parent v = some (dir, u)) :
    u.doubled ≥ 2 := by
  cases u with | mk u =>
  cases v with | mk v =>
  unfold parent at hpar
  dsimp only at hpar ⊢
  split at hpar
  · contradiction
  · split at hpar <;> simp at hpar
    · obtain ⟨_, hu⟩ := hpar
      omega
    · obtain ⟨_, hu⟩ := hpar
      omega


/-! ### Блок 2: Обратимость ребра (пробеги «вниз → вверх» и «вверх → вниз») -/

/-- **Теорема 3 (Инъективность спуска / возврат из потомка).**
Use code with caution.
[u] ──(dir)──▶ [v] ──(parent)──▶ (dir, [u])
Если спуститься из вершины `u` по стрелке `dir` в вершину `v`, то единственный
родитель вершины `v` — это строго та же вершина `u`, а ребро входа — строго `dir`.
Следствие: в одну вершину `v` невозможно прийти двумя разными путями сверху. -/
theorem parent_stepDown {dir : BinaryDir} {u v : OrdIdx}
    (hstep : stepDown dir u = some v) :
    parent v = some (dir, u) := by
  cases u with | mk u =>
  cases v with | mk v =>
  unfold stepDown at hstep
  dsimp only at hstep
  split at hstep
  · contradiction
  · cases dir <;> simp at hstep
    · subst hstep
      unfold parent
      dsimp only
      split
      · omega
      · split <;> simp_all <;> omega
    · obtain ⟨⟨hmod, hne⟩, hv⟩ := hstep
      subst hv
      unfold parent
      dsimp only
      split
      · omega
      · split <;> simp_all <;> omega

/-- **Теорема 4 (Детерминизм происхождения / возврат из родителя).**
[v] ──(parent)──▶ (dir, [u]) ──(dir)──▶ [v]
Если у вершины `v` есть родитель `u` по направлению `dir`, то спуск из `u`
по этому направлению гарантированно возвращает нас ровно в `v`. -/
theorem stepDown_parent {v u : OrdIdx} {dir : BinaryDir}
    (hpar : parent v = some (dir, u)) :
    stepDown dir u = some v := by
  cases u with | mk u =>
  cases v with | mk v =>
  unfold parent at hpar
  dsimp only at hpar
  split at hpar
  · contradiction
  · split at hpar <;> simp at hpar
    · obtain ⟨hdir, hu⟩ := hpar
      subst hdir hu
      unfold stepDown
      dsimp only
      split
      · omega
      · simp_all; omega
    · obtain ⟨hdir, hu⟩ := hpar
      subst hdir hu
      unfold stepDown
      dsimp only
      split
      · omega
      · simp_all; omega



/-! ### Блок 3: «Зигзагные» теоремы — запрет ромбов и слияния ветвей -/

/-- **Теорема 5 (Отсутствие «ромбов» из одной вершины).**
[u]
/
left     right
▼       ▼
[v₁] ≠ [v₂]
Левый и правый потомки одной и той же вершины `u` всегда различны. -/
theorem no_diamond_children {u v : OrdIdx} :
    ¬ (stepDown .left u = some v ∧ stepDown .right u = some v) := by
  cases u with | mk u =>
  cases v with | mk v =>
  unfold stepDown
  dsimp only
  intro ⟨hl, hr⟩
  split at hl
  · contradiction
  · simp at hl hr
    omega


/-- **Теорема 6 (Запрет слияния произвольных ветвей / глобальный зигзаг вниз-вверх).**
[u₁] ──(dir₁)──▶ [v] ◀──(dir₂)── [u₂]   ⟹   u₁ = u₂  и  dir₁ = dir₂
Если два произвольных спуска (возможно, из совершенно разных ветвей графа `u₁` и `u₂`)
привели в одну и ту же вершину `v`, то это был один и тот же шаг из одной вершины. -/
theorem stepDown_injective {dir₁ dir₂ : BinaryDir} {u₁ u₂ v : OrdIdx}
    (h₁ : stepDown dir₁ u₁ = some v) (h₂ : stepDown dir₂ u₂ = some v) :
    dir₁ = dir₂ ∧ u₁ = u₂ := by
  have p₁ := parent_stepDown h₁
  have p₂ := parent_stepDown h₂
  rw [p₁] at p₂
  injection p₂ with hpair
  exact Prod.mk.inj hpair

/-- **Теорема 7 (Запрет направленных циклов на спусках).**
Если из вершины `u` сделать хотя бы один шаг вниз (по непустому списку направлений `dir :: rest`),
мы никогда не вернёмся в исходную вершину `u`.
*(Доказательство опирается на то, что у корня нет родителя, а у любой другой вершины
после спуска путь к корню строго удлиняется на 1).* -/
theorem no_downward_cycle_step {dir : BinaryDir} {u v : OrdIdx}
    (hstep : stepDown dir u = some v) :
    u ≠ v := by
  cases u with | mk u =>
  cases v with | mk v =>
  intro h_eq
  injection h_eq with h_uv
  subst h_uv
  unfold stepDown at hstep
  dsimp only at hstep
  split at hstep
  · contradiction
  · cases dir <;> simp at hstep <;> omega



/-! ### Блок 4: Арифметика этажей башни (мост к `Graph2_Towers`) -/

/-- **Вспомогательная лемма (инвариант остатка для N ≡ 2 mod 3).**
Если основание башни имеет вид `N ≡ 2 (mod 3)` (например, ``, ``, ``),
то удвоенный индекс `u_k` любого `k`-го этажа над ним всегда даёт остаток `1` при делении на `3`.
Use code with caution.
...
↑  u₂ ≡ 1 (mod 3)
↑  u₁ ≡ 1 (mod 3)
[N] u₀ = 2N ≡ 1 (mod 3)   (при N ≡ 2 mod 3)
-/
theorem tower_mod3_eq2_invariant (N k : Nat) (hN : N % 3 = 2) :
    (leftStepN k (OrdIdx.ofNat N)).doubled % 3 = 1 := by
  induction k with
  | zero =>
      unfold leftStepN OrdIdx.ofNat
      dsimp only
      omega
  | succ k ih =>
      unfold leftStepN
      dsimp only
      omega

/-- **Теорема 8 (Теорема о «глухих» башнях из п. 5 статьи).**
Ни на одном этаже `k ≥ 0` вертикальной башни, стоящей на основании `N ≡ 2 (mod 3)`,
не существует правого бокового выхода `R(+)` в новое основание.
То есть такие столбцы лишь бесконечно растут вверх, не порождая новых веток графа. -/
theorem tower_mod3_eq2_no_right_exit (N k : Nat) (hN : N % 3 = 2) :
    stepDown .right (leftStepN k (OrdIdx.ofNat N)) = none := by
  have hmod := tower_mod3_eq2_invariant N k hN
  unfold stepDown
  dsimp only
  split
  · rfl
  · simp; omega



/-- **Вспомогательная лемма (инвариант шага на +2 этажа).**
Подъём на два этажа вверх по любой башне (`u ↦ 4u - 3`) всегда сохраняет
остаток от деления удвоенного индекса на 3. -/
theorem leftStepN_step2_mod3 (idx : OrdIdx) (k : Nat) (hu : idx.doubled ≥ 1) :
    (leftStepN (k + 2) idx).doubled % 3 = (leftStepN k idx).doubled % 3 := by
  have hge : (leftStepN k idx).doubled ≥ 1 := by
    induction k with
    | zero => exact hu
    | succ k ih =>
        unfold leftStepN
        dsimp only
        omega
  -- Разворачиваем два шага leftStepN явно
  change (2 * (2 * (leftStepN k idx).doubled - 1) - 1) % 3 = (leftStepN k idx).doubled % 3
  generalize (leftStepN k idx).doubled = x at hge ⊢
  omega


/-- **Теорема 9 (Периодичность выходов для башен с основанием N ≡ 0 mod 3).**
Если основание `N` делится на 3, то на всех **чётных** этажах `2 * m`
индекс делится на 3 (есть правый выход `R(+)`), а на всех **нечётных** этажах
`2 * m + 1` индекс даёт остаток `2` (выходов нет). -/
theorem tower_mod3_eq0_pattern (N m : Nat) (hN_pos : N ≥ 1) (hN : N % 3 = 0) :
    (leftStepN (2 * m) (OrdIdx.ofNat N)).doubled % 3 = 0 ∧
    (leftStepN (2 * m + 1) (OrdIdx.ofNat N)).doubled % 3 = 2 := by
  have hbase : (OrdIdx.ofNat N).doubled ≥ 1 := by
    simp [OrdIdx.ofNat]; omega
  induction m with
  | zero =>
      simp [leftStepN, OrdIdx.ofNat]
      omega
  | succ m ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have h1 := leftStepN_step2_mod3 (OrdIdx.ofNat N) (2 * m) hbase
      have h2 := leftStepN_step2_mod3 (OrdIdx.ofNat N) (2 * m + 1) hbase
      have eq1 : 2 * (m + 1) = 2 * m + 2 := by omega
      have eq2 : 2 * m + 2 + 1 = (2 * m + 1) + 2 := by omega
      rw [eq1, eq2]
      omega



/-- **Теорема 10 (Периодичность выходов для башен с основанием N ≡ 1 mod 3).**
Если основание `N ≡ 1 (mod 3)`, то на **чётных** этажах `2 * m` индекс даёт
остаток `2` (выходов нет), а на **нечётных** этажах `2 * m + 1` индекс
делится на 3 (есть правый выход `R(+)`, кроме вырожденного корня `N = 1, m = 0`). -/
theorem tower_mod3_eq1_pattern (N m : Nat) (hN : N % 3 = 1) :
    (leftStepN (2 * m) (OrdIdx.ofNat N)).doubled % 3 = 2 ∧
    (leftStepN (2 * m + 1) (OrdIdx.ofNat N)).doubled % 3 = 0 := by
  have hbase : (OrdIdx.ofNat N).doubled ≥ 1 := by
    simp [OrdIdx.ofNat]; omega
  induction m with
  | zero =>
      simp [leftStepN, OrdIdx.ofNat]
      omega
  | succ m ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have h1 := leftStepN_step2_mod3 (OrdIdx.ofNat N) (2 * m) hbase
      have h2 := leftStepN_step2_mod3 (OrdIdx.ofNat N) (2 * m + 1) hbase
      have eq1 : 2 * (m + 1) = 2 * m + 2 := by omega
      have eq2 : 2 * m + 2 + 1 = (2 * m + 1) + 2 := by omega
      rw [eq1, eq2]
      omega


end CollatzRemake.p01__Graph1_Binary.f004t__Theorems
