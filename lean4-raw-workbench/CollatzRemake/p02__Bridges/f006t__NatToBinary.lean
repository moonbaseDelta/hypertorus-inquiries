import CollatzRemake.p01__Graph1_Binary.f002d__Defs
import CollatzRemake.p01__Graph1_Binary.f004t__Theorems

/-!
# Мост к классической гипотезе Коллатца (`NatToBinary`)

В этом модуле мы связываем чисто графовые операции из `p01__Graph1_Binary`
с классической функцией Коллатца $cltz(n)$ на натуральных числах $\mathbb{N}^+$.

## Что здесь доказано строго:
1. **Биекция пространств:** Отображение $n \mapsto [(n+1)/2]$ (`OrdIdx.fromCollatzNum`)
   задаёт взаимно-однозначное соответствие между $\mathbb{N}^+$ и вершинами графа $\{u \ge 2\}$.
2. **Тождественность шага:** Один шаг функции $cltz(n)$ в точности совпадает с переходом
   `parent` в бинарном графе.
3. **Алгебраическая единственность корня:** В множестве всех натуральных чисел $n \ge 1$
   не существует ни одного другого «тупика» или альтернативного корня — `parent` обрывается
   строго при $n = 1$ (индекс ``).
4. **Достаточность достижимости:** Если вершина достижима спуском из корня ``, то классическая
   последовательность Коллатца для соответствующего числа $n$ гарантированно приходит в $1$.
-/

namespace CollatzRemake.p02__Bridges

open CollatzRemake.p00__Core
open CollatzRemake.p01__Graph1_Binary
open CollatzRemake.p01__Graph1_Binary.f004t__Theorems

/-- Классическая модифицированная функция Коллатца из п. 1 статьи:
    * для нечётных: `1.5n + 0.5 = (3n + 1) / 2`
    * для чётных: `n / 2` -/
def cltzStep (n : Nat) : Nat :=
  if n % 2 == 1 then (3 * n + 1) / 2 else n / 2

/-- `k`-кратное применение шага Коллатца -/
def cltzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => cltzIter k (cltzStep n)

/-- **Теорема-мост 1 (Взаимная однозначность кодирования).**
Перевод числа в индекс и обратно всегда возвращает исходное число. -/
theorem to_from_collatzNum (n : Nat) :
    (OrdIdx.fromCollatzNum n).toCollatzNum = n := by
  unfold OrdIdx.fromCollatzNum OrdIdx.toCollatzNum
  dsimp only
  omega

/-- Обратное тождество: перевод индекса `u ≥ 1` в число и обратно возвращает `u`. -/
theorem from_to_collatzNum (u : OrdIdx) (hu : u.doubled ≥ 1) :
    OrdIdx.fromCollatzNum u.toCollatzNum = u := by
  cases u with | mk u =>
  unfold OrdIdx.fromCollatzNum OrdIdx.toCollatzNum
  dsimp only at hu ⊢
  congr 1
  omega

/-- **Теорема-мост 2 (Единственность корня в натуральных числах).**
Среди всех натуральных чисел `n ≥ 1` функция `parent` не имеет предка (`none`)
**тогда и только тогда**, когда `n = 1` (индекс ``).
Никаких других изолированных «оснований» в `Nat` алгебраически не существует. -/
theorem unique_root_in_nat (n : Nat) (hn : n ≥ 1) :
    parent (OrdIdx.fromCollatzNum n) = none ↔ n = 1 := by
  unfold parent OrdIdx.fromCollatzNum
  dsimp only
  constructor
  · intro h
    split at h
    · omega
    · split at h <;> simp at h
  · intro h
    subst h
    simp

/-- **Теорема-мост 3 (Изоморфизм шага Коллатца и графа).**
Для любого числа `n > 1` переход к родителю в `p01__Graph1_Binary` в точности
вычисляет классический шаг `cltzStep n`. -/
theorem parent_matches_cltzStep (n : Nat) (hn : n > 1) :
    ∃ dir p, parent (OrdIdx.fromCollatzNum n) = some (dir, p) ∧
             p.toCollatzNum = cltzStep n := by
  unfold parent OrdIdx.fromCollatzNum OrdIdx.toCollatzNum cltzStep
  dsimp only
  split
  · omega
  · split
    · refine ⟨.left, ⟨(n + 1 + 1) / 2⟩, rfl, ?_⟩
      dsimp only
      split <;> simp_all <;> omega
    · refine ⟨.right, ⟨3 * (n + 1) / 2⟩, rfl, ?_⟩
      dsimp only
      split <;> simp_all <;> omega

/-- Предикат достижимости спуском из стартовой вершины `start` в конечную `target`
    по цепочке направлений `path`. -/
def ReachesBy : OrdIdx → List BinaryDir → OrdIdx → Prop
  | start, [], target => start = target
  | start, dir :: rest, target =>
      ∃ mid, stepDown dir start = some mid ∧ ReachesBy mid rest target

/-- Вершина `u` принадлежит дереву корня ``, если до неё можно спуститься от ``. -/
def InRootTree (u : OrdIdx) : Prop :=
  ∃ path : List BinaryDir, ReachesBy (OrdIdx.ofNat 1) path u



/-- Вспомогательная теорема: если от вершины `s` можно спуститься до `t`
    по цепочке `path`, то за `path.length` шагов функции `cltzStep`
    число `t.toCollatzNum` поднимается ровно в `s.toCollatzNum`. -/
theorem reachesBy_implies_cltzIter (s t : OrdIdx) (path : List BinaryDir)
    (hp : ReachesBy s path t) :
    cltzIter path.length t.toCollatzNum = s.toCollatzNum := by
  induction path generalizing s with
  | nil =>
      unfold ReachesBy at hp
      subst hp
      rfl
  | cons d ps ih =>
      unfold ReachesBy at hp
      obtain ⟨mid, hstep, hrest⟩ := hp
      have hpar := parent_stepDown hstep
      have hmid_gt1 : mid.toCollatzNum > 1 := by
        unfold parent at hpar
        dsimp only at hpar
        split at hpar
        · contradiction
        · unfold OrdIdx.toCollatzNum; omega
      obtain ⟨dir', p', hpar', hcltz⟩ := parent_matches_cltzStep mid.toCollatzNum hmid_gt1
      have hmid_pos : mid.doubled ≥ 1 := by unfold OrdIdx.toCollatzNum at hmid_gt1; omega
      rw [from_to_collatzNum mid hmid_pos] at hpar'
      rw [hpar] at hpar'
      injection hpar' with hpair
      have hp_eq : p' = s := (Prod.mk.inj hpair).2.symm
      subst hp_eq
      have h_ih := ih mid hrest
      -- Разворачиваем cltzIter (k + 1) x = cltzStep (cltzIter k x)
      have h_outer : ∀ (k x : Nat), cltzIter (k + 1) x = cltzStep (cltzIter k x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ihk => intro x; exact ihk (cltzStep x)
      simp only [List.length_cons]
      rw [h_outer, h_ih, ← hcltz]


/-- **Теорема-мост 4 (Сведение гипотезы к покрытию дерева).**
Если для некоторого `n ≥ 1` его индекс лежит в дереве корня (`InRootTree`),
то классическая функция `cltzStep` гарантированно приводит `n` в `1`
ровно за длину пути в дереве (`path.length` шагов). -/
theorem inRootTree_implies_reaches_one (n : Nat)
    (hreach : InRootTree (OrdIdx.fromCollatzNum n)) :
    ∃ k : Nat, cltzIter k n = 1 := by
  obtain ⟨path, hpath⟩ := hreach
  have h := reachesBy_implies_cltzIter (OrdIdx.ofNat 1) (OrdIdx.fromCollatzNum n) path hpath
  rw [to_from_collatzNum] at h
  simp [OrdIdx.ofNat, OrdIdx.toCollatzNum] at h
  exact ⟨path.length, h⟩

end CollatzRemake.p02__Bridges
