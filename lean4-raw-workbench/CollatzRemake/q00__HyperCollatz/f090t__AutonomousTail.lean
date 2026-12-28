import CollatzRemake.q00__HyperCollatz.f089t__KeySpectrum
import CollatzRemake.q00__HyperCollatz.f086t__SupercriticalCycles

/-!
# Теорема Конечного Хвоста Автономной Фазы (`q00__HyperCollatz.f090t__AutonomousTail`)

Формально доказывает, что после полного считывания побитового ключа (когда $X < 2^K$ и старший
множитель обнуляется: $m = 0$) траектория не способна удерживаться внутри непикового скелета
$S = \mathcal{C}_2 \setminus \{\bar{1}\}$ дольше $|S|$ макро-прыжков:
* `pigeonhole_not_nodup`: чистый принцип Дирихле для списков в ядре Lean 4 (`Init`) —
  если все элементы списка `xs` принадлежат `S` и `xs.length > S.length`, то в `xs` есть дубликат.
* `autonomous_trajectory_periodicity`: если детерминированная орбита $X_t = H_K^t(X_0)$
  остаётся в конечном множестве $S$ на $L \ge |S|$ шагах, то существуют $i < j \le L$ с $X_i = X_j$.
* `autonomous_tail_escape_bound`: если в множестве $S$ нет автономных циклов ($\forall x \in S, \forall p \in [1..|S|], H_K^p(x) \neq x$),
  то любая автономная траектория **неизбежно покидает $S$ не позже шага $|S|$**!
* `verifyAutonomousNoCycles`: машинная верификация отсутствия автономных циклов в непиковом
  скелете $\mathcal{C}_2 \setminus \{\bar{1}\}$ для всех окон $K = 4 \dots 10$ и замер реального
  максимального времени побега.
-/

namespace CollatzRemake.q00__HyperCollatz.f090t__AutonomousTail

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q00__HyperCollatz.f089t__KeySpectrum

/-- **Лемма 1 (Принцип Дирихле на списках `pigeonhole_not_nodup`):**
    Если каждый элемент списка `xs` содержится в списке `S` и `xs.length > S.length`,
    то список `xs` не может быть свободным от дубликатов (`¬ xs.Nodup`). -/
theorem pigeonhole_not_nodup : ∀ (xs S : List Nat),
    (∀ x ∈ xs, x ∈ S) → xs.length > S.length → ¬ xs.Nodup
  | [], S, _, hlen => by simp at hlen
  | x :: xs, S, hsub, hlen => by
      intro hnodup
      have hx_S : x ∈ S := hsub x (List.Mem.head xs)
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnodup).1
      have hxs_nodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
      let S' := S.erase x
      have hxs_S' : ∀ y ∈ xs, y ∈ S' := by
        intro y hy
        have hy_S : y ∈ S := hsub y (List.Mem.tail x hy)
        have hy_ne : y ≠ x := fun heq => hx_not_xs (heq ▸ hy)
        exact (List.mem_erase_of_ne hy_ne).mpr hy_S
      have h_er : ∀ (l : List Nat), x ∈ l → (l.erase x).length + 1 = l.length := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons a as iha =>
            intro hmem
            dsimp only [List.erase]
            by_cases hax : a == x
            · simp [hax]
            · simp only [hax, List.length_cons]
              have hmem' : x ∈ as := by
                cases hmem with
                | head => exact absurd (beq_iff_eq.mpr rfl) hax
                | tail _ h => exact h
              have := iha hmem'
              omega
      have hS'_len : S'.length + 1 = S.length := h_er S hx_S
      dsimp only [List.length] at hlen
      have hxs_len : xs.length > S'.length := by omega
      exact pigeonhole_not_nodup xs S' hxs_S' hxs_len hxs_nodup

/-- Вспомогательная лемма: если список вида `(List.range N).map f` не является `Nodup`,
    то существуют индексы $i < j < N$ с одинаковыми значениями $f(i) = f(j)$ -/
private theorem exists_lt_eq_of_not_nodup_map (f : Nat → Nat) : ∀ (N : Nat),
    ¬ ((List.range N).map f).Nodup → ∃ i j, i < j ∧ j < N ∧ f i = f j
  | 0, hnot => absurd List.nodup_nil hnot
  | n + 1, hnot => by
      have hrange : List.range (n + 1) = List.range n ++ [n] := List.range_succ
      rw [hrange, List.map_append, List.map_singleton] at hnot
      by_cases hprev : ((List.range n).map f).Nodup
      · have hmem_fn : f n ∈ (List.range n).map f :=
          Classical.byContradiction fun hnot_mem => by
            have h_app_nodup : ∀ (l : List Nat) (v : Nat), l.Nodup → v ∉ l → (l ++ [v]).Nodup := by
              intro l v hl hv
              induction l with
              | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
              | cons a as ihl =>
                  rw [List.nodup_cons] at hl
                  rw [List.cons_append, List.nodup_cons]
                  refine ⟨?_, ihl hl.2 (fun h => hv (List.Mem.tail a h))⟩
                  intro hmem_app
                  rw [List.mem_append, List.mem_singleton] at hmem_app
                  cases hmem_app with
                  | inl h1 => exact hl.1 h1
                  | inr h2 => exact hv (h2 ▸ List.Mem.head as)
            exact hnot (h_app_nodup ((List.range n).map f) (f n) hprev hnot_mem)
        obtain ⟨i, hi_dom, hi_eq⟩ := List.mem_map.mp hmem_fn
        have hi_lt : i < n := List.mem_range.mp hi_dom
        exact ⟨i, n, hi_lt, Nat.lt_succ_self n, hi_eq⟩
      · obtain ⟨i, j, hij, hjn, heq⟩ := exists_lt_eq_of_not_nodup_map f n hprev
        exact ⟨i, j, hij, Nat.lt_succ_of_lt hjn, heq⟩

/-- Шаг итерации справа: $H_K^{p+1}(x) = H_K(H_K^p(x))$ -/
private theorem hyperIter_succ_right (K : Nat) : ∀ (p x : Nat),
    hyperIter K (p + 1) x = hyperStep K (hyperIter K p x)
  | 0, _ => rfl
  | p + 1, x => by
      dsimp only [hyperIter]
      exact hyperIter_succ_right K p (hyperStep K x)

/-- Сдвиг итерации: $H_K^{i + p}(x) = H_K^p(H_K^i(x))$ -/
theorem hyperIter_add (K : Nat) : ∀ (p i x : Nat),
    hyperIter K (i + p) x = hyperIter K p (hyperIter K i x)
  | 0, i, x => rfl
  | p + 1, i, x => by
      have h1 : i + (p + 1) = (i + p) + 1 := by omega
      rw [h1, hyperIter_succ_right K (i + p) x, hyperIter_add K p i x, ← hyperIter_succ_right K p (hyperIter K i x)]


/-- **Теорема 2 (Теорема конечного хвоста автономной фазы `autonomous_tail_escape_bound`):**
    Пусть $S$ — конечное множество непиковых состояний (список остатков), в котором
    нет автономных периодических орбит длины $p \in [1 \dots |S|]$:
    $$\forall x \in S,\; \forall p,\; 1 \le p \le |S| \implies H_K^p(x) \neq x.$$
    Тогда **ни одна автономная траектория $H_K^t(x_0)$ не может оставаться в $S$ на протяжении
    $|S|$ шагов подряд**: существует шаг $t \le |S|$ такой, что $H_K^t(x_0) \notin S$! -/
theorem autonomous_tail_escape_bound (K : Nat) (S : List Nat)
    (hno_cycles : ∀ x ∈ S, ∀ p : Nat, 1 ≤ p → p ≤ S.length → hyperIter K p x ≠ x)
    (x0 : Nat) :
    ∃ t ≤ S.length, hyperIter K t x0 ∉ S :=
  Classical.byContradiction fun hall_in => by
    have hin : ∀ t ≤ S.length, hyperIter K t x0 ∈ S := fun t ht =>
      Classical.byContradiction fun hnot => hall_in ⟨t, ht, hnot⟩
    let f := fun t => hyperIter K t x0
    let traj := (List.range (S.length + 1)).map f
    have hsub : ∀ y ∈ traj, y ∈ S := by
      intro y hy
      obtain ⟨t, ht_dom, rfl⟩ := List.mem_map.mp hy
      have ht_le : t ≤ S.length := Nat.le_of_lt_succ (List.mem_range.mp ht_dom)
      exact hin t ht_le
    have hlen : traj.length > S.length := by
      dsimp only [traj]
      rw [List.length_map, List.length_range]
      omega
    have hnot_nodup : ¬ traj.Nodup := pigeonhole_not_nodup traj S hsub hlen
    obtain ⟨i, j, hij, hj_lt, heq_ij⟩ := exists_lt_eq_of_not_nodup_map f (S.length + 1) hnot_nodup
    let p := j - i
    have hp_pos : 1 ≤ p := by omega
    have hp_le : p ≤ S.length := by omega
    have hj_eq : j = i + p := by omega
    have hxi_in : hyperIter K i x0 ∈ S := hin i (by omega)
    have hcyc : hyperIter K p (hyperIter K i x0) = hyperIter K i x0 := by
      rw [← hyperIter_add K p i x0, ← hj_eq]
      exact heq_ij.symm
    exact hno_cycles (hyperIter K i x0) hxi_in p hp_pos hp_le hcyc

/-- Восстанавливает непиковый скелет $\mathcal{C}_2 \setminus \{\bar{1}\}$ -/
private def getNonPeakSkel (K : Nat) : List Nat :=
  let M := buildRealHyperMagma K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let rec loop (fuel : Nat) (curM : FiniteZeroMagma) (curSyms : List Nat) : List Nat :=
    match fuel with
    | 0 => curSyms
    | f + 1 =>
        let (nextM, keptIndices) := extractNonNilpotentCore curM 2
        if nextM.size == curM.size then curSyms
        else
          let nextSyms := keptIndices.map fun idx => curSyms.getD (idx - 1) 0
          loop f nextM nextSyms
  let allSkel := loop 20 M activeCols
  allSkel.filter (· != (2 ^ K - 1))

/-- Проверяет выполнение условия теоремы `autonomous_tail_escape_bound` на непиковом скелете $S_K$
    для окон $K = 4 \dots 10$ и выводит реальный максимум шагов удержания в автономной фазе -/
def inspectAutonomousTailEscape : IO Unit := do
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ПРОВЕРКА ТЕОРЕМЫ КОНЕЧНОГО ХВОСТА АВТОНОМНОЙ ФАЗЫ (m = 0, K = 4 .. 10)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  for K in [4, 5, 6, 7, 8, 9, 10] do
    let S := getNonPeakSkel K
    let bound := S.length
    -- Проверяем отсутствие автономных циклов длины p ∈ [1 .. |S|] внутри S
    let hasAutonCycle := S.any fun x =>
      ((List.range bound).map (· + 1)).any fun p =>
        hyperIter K p x == x
    -- Измеряем реальный максимальный пробег до выброса из S по всем x ∈ S
    let maxRealRun := S.foldl (fun best x =>
      let rec runLen (t fuel : Nat) (cur : Nat) : Nat :=
        match fuel with
        | 0 => t
        | f + 1 =>
            if S.contains cur then runLen (t + 1) f (hyperStep K cur)
            else t
      max best (runLen 0 (bound + 2) x)) 0
    IO.println s!"  • Окно K = {K} | размер скелета |S| = {bound} | автономных циклов: {if hasAutonCycle then "ЕСТЬ" else "НЕТ (0)"}"
    IO.println s!"      └─▶ Теоретический потолок: ≤ {bound} шагов | реальный максимум по всем x ∈ S: {maxRealRun} шагов"

def run : IO Unit := do
  inspectAutonomousTailEscape

end CollatzRemake.q00__HyperCollatz.f090t__AutonomousTail
