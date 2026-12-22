import CollatzRemake.p08__Graph5_NormalWords.f025d__Defs
import CollatzRemake.p06__Graph4_Unrestricted.f020t__Theorems

/-!
# Теоремы бесклизионного дерева нормальных L-слов (`p08__Graph5_NormalWords.Theorems`)

В этом модуле мы доказываем корректность канонической редукции слов в $\mathbb{Q}$:
1. **Инвариантность шага редукции (`reducePairsOnce_preserves_qnum`):**
   Свёртка любого подслова `[.blue, .black1]` в `[.black0]` сохраняет рациональное
   значение узла `LNode.toQNum` на любой глубине.
2. **Инвариантность полной нормализации (`normalizeRootWord_preserves_qnum`):**
   Приведение произвольного слова к нормальной форме `normalizeRootWord w`
   (без начальных `.red` и без подслов `[.blue, .black1]`) попадает в то же
   самое рациональное число $\mathbb{Q}$, что и исходное слово `w`.
-/

namespace CollatzRemake.p08__Graph5_NormalWords.f027t__Theorems

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p06__Graph4_Unrestricted.f020t__Theorems
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p08__Graph5_NormalWords

/-- Вспомогательная лемма: масштабирование `scaleLNode3 node` сохраняет
    приведённую рациональную дробь `toQNum` (`(3 * n) / (3 * d) = n / d`). -/
theorem scaleLNode3_toQNum (node : LNode) :
    (scaleLNode3 node).toQNum = node.toQNum := by
  unfold scaleLNode3 LNode.toQNum QNum.mkNorm
  dsimp only
  have hpow : 3 ^ (node.depth + 1) = 3 * (3 ^ node.depth) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hd_pos : 3 ^ node.depth ≥ 1 := Nat.one_le_pow node.depth 3 (by decide)
  have hg1 : Nat.gcd node.rawNum.natAbs (3 ^ node.depth) ≥ 1 :=
    Nat.gcd_pos_of_pos_right _ hd_pos
  have hgcd : Nat.gcd (3 * node.rawNum).natAbs (3 ^ (node.depth + 1)) =
              3 * Nat.gcd node.rawNum.natAbs (3 ^ node.depth) := by
    have habs : (3 * node.rawNum).natAbs = 3 * node.rawNum.natAbs := by omega
    rw [habs, hpow, Nat.gcd_mul_left]
  rw [hpow] at hgcd
  split
  · simp only [hgcd, hpow]
    congr 1
    · have hcast : ((3 * Nat.gcd node.rawNum.natAbs (3 ^ node.depth) : Nat) : Int) =
                   3 * ((Nat.gcd node.rawNum.natAbs (3 ^ node.depth) : Nat) : Int) := by
        push_cast; rfl
      rw [hcast]
      exact Int.mul_ediv_mul_of_pos _ _ (by decide)
    · exact Nat.mul_div_mul_left _ _ (by decide)
  · rename_i h_false
    rw [hpow] at h_false
    omega

/-- Применение произвольного суффикса `rest` сохраняет равенство `toQNum`
    между масштабированным узлом `scaleLNode3 node` и обычным `node`. -/
theorem foldl_scaleLNode3_toQNum (rest : List FreeOp) (node : LNode) :
    (rest.foldl (fun acc op => lSystemStepDown op acc) (scaleLNode3 node)).toQNum =
    (rest.foldl (fun acc op => lSystemStepDown op acc) node).toQNum := by
  induction rest generalizing node with
  | nil => exact scaleLNode3_toQNum node
  | cons op rs ih =>
      dsimp only [List.foldl_cons]
      rw [lSystem_preserves_scaling]
      exact ih (lSystemStepDown op node)

/-- **Теорема 1 (Инвариантность `reducePairsOnce` в $\mathbb{Q}$).**
Однопроходная замена подслова `[.blue, .black1]` на `[.black0]` в любом месте слова
сохраняет итоговое рациональное число `toQNum`. -/
theorem reducePairsOnce_preserves_qnum (w : List FreeOp) (start : LNode) :
    ((reducePairsOnce w).foldl (fun acc op => lSystemStepDown op acc) start).toQNum =
    (w.foldl (fun acc op => lSystemStepDown op acc) start).toQNum := by
  suffices h : ∀ (fuel : Nat) (ws : List FreeOp) (st : LNode), ws.length ≤ fuel →
      ((reducePairsOnce ws).foldl (fun acc op => lSystemStepDown op acc) st).toQNum =
      (ws.foldl (fun acc op => lSystemStepDown op acc) st).toQNum from h w.length w start (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
      intro ws st hlen
      cases ws with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ f ih =>
      intro ws st hlen
      cases ws with
      | nil => rfl
      | cons x rest =>
          cases rest with
          | nil => rfl
          | cons y ys =>
              cases x with
              | blue =>
                  cases y with
                  | black1 =>
                      have hred : reducePairsOnce (.blue :: .black1 :: ys) = .black0 :: reducePairsOnce ys := rfl
                      rw [hred]
                      dsimp only [List.foldl_cons]
                      rw [lSystem_teleportation_B_K1_eq_K0]
                      rw [ih ys (lSystemStepDown .black0 st) (by simp at hlen; omega)]
                      exact (foldl_scaleLNode3_toQNum ys (lSystemStepDown .black0 st)).symm
                  | blue =>
                      have hred : reducePairsOnce (.blue :: .blue :: ys) = .blue :: reducePairsOnce (.blue :: ys) := rfl
                      rw [hred]
                      dsimp only [List.foldl_cons]
                      exact ih (.blue :: ys) (lSystemStepDown .blue st) (by simp at hlen; omega)
                  | red =>
                      have hred : reducePairsOnce (.blue :: .red :: ys) = .blue :: reducePairsOnce (.red :: ys) := rfl
                      rw [hred]
                      dsimp only [List.foldl_cons]
                      exact ih (.red :: ys) (lSystemStepDown .blue st) (by simp at hlen; omega)
                  | black0 =>
                      have hred : reducePairsOnce (.blue :: .black0 :: ys) = .blue :: reducePairsOnce (.black0 :: ys) := rfl
                      rw [hred]
                      dsimp only [List.foldl_cons]
                      exact ih (.black0 :: ys) (lSystemStepDown .blue st) (by simp at hlen; omega)
              | red =>
                  have hred : reducePairsOnce (.red :: y :: ys) = .red :: reducePairsOnce (y :: ys) := by cases y <;> rfl
                  rw [hred]
                  dsimp only [List.foldl_cons]
                  exact ih (y :: ys) (lSystemStepDown .red st) (by simp at hlen; omega)
              | black0 =>
                  have hred : reducePairsOnce (.black0 :: y :: ys) = .black0 :: reducePairsOnce (y :: ys) := by cases y <;> rfl
                  rw [hred]
                  dsimp only [List.foldl_cons]
                  exact ih (y :: ys) (lSystemStepDown .black0 st) (by simp at hlen; omega)
              | black1 =>
                  have hred : reducePairsOnce (.black1 :: y :: ys) = .black1 :: reducePairsOnce (y :: ys) := by cases y <;> rfl
                  rw [hred]
                  dsimp only [List.foldl_cons]
                  exact ih (y :: ys) (lSystemStepDown .black1 st) (by simp at hlen; omega)


/-- **Теорема 2 (Инвариантность полной нормализации `normalizeWord` в $\mathbb{Q}$).** -/
theorem normalizeWord_preserves_qnum (w : List FreeOp) (start : LNode) :
    ((normalizeWord w).foldl (fun acc op => lSystemStepDown op acc) start).toQNum =
    (w.foldl (fun acc op => lSystemStepDown op acc) start).toQNum := by
  unfold normalizeWord
  suffices h : ∀ (fuel : Nat) (cur : List FreeOp),
      ((normalizeWord.loop fuel cur).foldl (fun acc op => lSystemStepDown op acc) start).toQNum =
      (cur.foldl (fun acc op => lSystemStepDown op acc) start).toQNum from h _ _
  intro fuel
  induction fuel with
  | zero => intro cur; rfl
  | succ f ih =>
      intro cur
      unfold normalizeWord.loop
      dsimp only
      split
      · rfl
      · rw [ih]
        exact reducePairsOnce_preserves_qnum cur start

/-- **Теорема 3 (Отбрасывание начальных `.red` в корне `1` сохраняет значение в $\mathbb{Q}$).** -/
theorem stripLeadingReds_root_toQNum (w : List FreeOp) :
    ((stripLeadingReds w).foldl (fun acc op => lSystemStepDown op acc) { rawNum := 1, depth := 0 }).toQNum =
    (w.foldl (fun acc op => lSystemStepDown op acc) { rawNum := 1, depth := 0 }).toQNum := by
  induction w with
  | nil => rfl
  | cons op rest ih =>
      cases op with
      | red =>
          dsimp only [stripLeadingReds, List.foldl_cons]
          rw [lSystem_root_red_self_loop]
          rw [ih, foldl_scaleLNode3_toQNum]

      | blue | black0 | black1 =>
          rfl

/-- **ТЕОРЕМА ВЕТКИ 1 (`normalizeRootWord_preserves_qnum`).**
Полная каноническая нормализация любого L-слова от корня `1` (`normalizeRootWord w`)
попадает в **то же самое рациональное число** $\mathbb{Q}$, что и исходное слово `w`. -/
theorem normalizeRootWord_preserves_qnum (w : List FreeOp) :
    (evalWordOnRoot (normalizeRootWord w)).toQNum = (evalWordOnRoot w).toQNum := by
  rw [evalWordOnRoot_eq_foldl, evalWordOnRoot_eq_foldl]
  unfold normalizeRootWord
  rw [stripLeadingReds_root_toQNum]
  rw [normalizeWord_preserves_qnum]
  exact stripLeadingReds_root_toQNum w

end CollatzRemake.p08__Graph5_NormalWords.f027t__Theorems
