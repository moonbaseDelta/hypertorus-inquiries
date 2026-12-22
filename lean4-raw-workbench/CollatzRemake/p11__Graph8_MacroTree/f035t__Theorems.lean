import CollatzRemake.p11__Graph8_MacroTree.f034d__Defs
import CollatzRemake.p11__Graph8_MacroTree.f037d__Matrix
import CollatzRemake.p09__Graph6_Permutohedron.f030t__Theorems
import CollatzRemake.p10__Graph7_ResonanceGroup.f033t__Theorems

/-!
# Теоремы корректности макро-дерева кристаллических фрагментов (`p11__Graph8_MacroTree.Theorems`)

Доказывает **Фундаментальную теорему корректности `p11__Graph8_MacroTree`**:
* Любой узел $u$, порождённый из `rootMacroNode` произвольной последовательностью
  макро-переходов `macroChildren`, гарантированно является нечётным натуральным числом,
  имеет каноническое слово $w \in \mathcal{L}_{\text{norm}}$ и в точности реализует
  рациональную L-систему (`resolveWordToNat u.word = some u.val`).
-/

namespace CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p08__Graph5_NormalWords
open CollatzRemake.p09__Graph6_Permutohedron.f030t__Theorems
open CollatzRemake.p11__Graph8_MacroTree
open CollatzRemake.p11__Graph8_MacroTree.f037d__Matrix

/-- Предикат полной математической корректности узла `MacroNode` -/
structure ValidMacroNode (u : MacroNode) : Prop where
  odd_val    : u.val % 2 = 1
  last_match : u.lastOp = u.word.getLast?
  dead_iff   : u.isDeadEnd = true ↔ (u.val % 3 = 0 ∧ u.lastOp = some .blue)
  is_normal  : isNormalRootWord u.word = true
  resolves   : resolveWordToNat u.word = some u.val

/-- Корневой узел `rootMacroNode` (`val = 1, word = []`) удовлетворяет `ValidMacroNode` -/
theorem rootMacroNode_valid : ValidMacroNode rootMacroNode where
  odd_val    := rfl
  last_match := rfl
  dead_iff   := ⟨fun h => by contradiction, fun ⟨h, _⟩ => by contradiction⟩
  is_normal  := rfl
  resolves   := rfl

/-- Вспомогательная лемма о `getLast?` при добавлении одного элемента в конец списка:
    `(w ++ [op]).getLast? = some op`. -/
theorem getLast?_append_singleton (w : List FreeOp) (op : FreeOp) :
    (w ++ [op]).getLast? = some op := by
  induction w with
  | nil => rfl
  | cons a tail ih =>
      cases tail with
      | nil => rfl
      | cons b rest => exact ih

/-- Вспомогательная лемма о сохранении каноничности `isNormalRootWord (w ++ [op]) = true`:
    если `isNormalRootWord w = true`, и выполняется:
    1) если `w = []`, то `op ≠ .red`;
    2) если `op = .black1`, то `w.getLast? ≠ some .blue`,
    то `isNormalRootWord (w ++ [op]) = true`. -/
theorem isNormalRootWord_append_singleton (w : List FreeOp) (op : FreeOp)
    (hnorm : isNormalRootWord w = true)
    (hne_red : w = [] → op ≠ .red)
    (hno_BK1 : op = .black1 → w.getLast? ≠ some .blue) :
    isNormalRootWord (w ++ [op]) = true := by
  cases w with
  | nil =>
      dsimp only [List.nil_append]
      unfold isNormalRootWord
      cases op with
      | red => exact absurd rfl (hne_red rfl)

      | blue | black0 | black1 => rfl
  | cons a tail =>
      -- Для непустого `a :: tail` первая буква `a` уже не `.red` по `hnorm`
      have ha_ne_red : a ≠ .red := by
        intro ha; rw [ha] at hnorm
        unfold isNormalRootWord at hnorm; simp at hnorm
      -- Сводим к `isNormalWord ((a :: tail) ++ [op]) = true`
      have hnormW : isNormalWord (a :: tail) = true := by
        unfold isNormalRootWord at hnorm
        cases a <;> dsimp only at hnorm <;> first | contradiction | exact hnorm
      have h_ind : ∀ (xs : List FreeOp),
          isNormalWord xs = true →
          (op = .black1 → xs.getLast? ≠ some .blue) →
          isNormalWord (xs ++ [op]) = true := by
        intro xs
        induction xs with
        | nil =>
            intro _ _
            dsimp only [List.nil_append]
            unfold isNormalWord; rfl
        | cons x rest ih =>
            intro hW hlast
            cases rest with
            | nil =>
                dsimp only [List.singleton_append]
                unfold isNormalWord
                cases x with
                | blue =>
                    cases op with
                    | black1 =>
                        have hb : ([FreeOp.blue] : List FreeOp).getLast? = some .blue := rfl
                        exact absurd hb (hlast rfl)

                    | blue | red | black0 => rfl

                | red | black0 | black1 => cases op <;> rfl
            | cons y ys =>
                dsimp only [List.cons_append]
                unfold isNormalWord at hW ⊢
                have hW_rest : isNormalWord (y :: ys) = true := by
                  cases x <;> cases y <;> dsimp only at hW <;> first | contradiction | exact hW
                have hlast_rest : op = .black1 → (y :: ys).getLast? ≠ some .blue := hlast
                have ih_res := ih hW_rest hlast_rest
                cases x <;> cases y <;> dsimp only at hW ⊢ <;> first | contradiction | exact ih_res
      have h_appW := h_ind (a :: tail) hnormW hno_BK1
      dsimp only [List.cons_append]
      unfold isNormalRootWord
      cases a <;> dsimp only <;> first | contradiction | exact h_appW


/-- **Универсальный мост извлечения:** если `resolveWordToNat w = some n`,
    то `(compileLWord w).coeffA + (compileLWord w).coeffB = 3^w.length * n` и `n % 2 = 1`. -/
theorem resolveWordToNat_extract (w : List FreeOp) (n : Nat)
    (hres : resolveWordToNat w = some n) :
    ((compileLWord w).coeffA + (compileLWord w).coeffB = ((3 ^ w.length : Nat) : Int) * (n : Int)) ∧
    n % 2 = 1 := by
  have h_depth : (compileLWord w).depth = w.length := compileLWord_depth_eq w
  unfold resolveWordToNat evalWordOnRoot at hres
  dsimp only at hres
  split at hres <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, h_depth] at hcond
  split at hres <;> try contradiction
  rename_i hodd
  injection hres with hval
  rw [h_depth] at hval hodd
  simp only [beq_iff_eq] at hodd
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hcond.2
  have hp_pos : ((3 ^ w.length : Nat) : Int) ≥ 1 := by
    have : 3 ^ w.length ≥ 1 := Nat.one_le_pow _ 3 (by decide)
    omega
  have hq_nonneg : q ≥ 0 := by
    by_cases hlt : q < 0
    · have : ((3 ^ w.length : Nat) : Int) * q < 0 := Int.mul_neg_of_pos_of_neg (by omega) hlt; omega
    · omega
  have hdiv : ((compileLWord w).coeffA + (compileLWord w).coeffB) / ((3 ^ w.length : Nat) : Int) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
  rw [hdiv] at hval hodd
  have hqn : q = (n : Int) := by
    have : (q.toNat : Int) = q := Int.toNat_of_nonneg hq_nonneg; omega
  rw [hval] at hodd
  exact ⟨by rw [hq, hqn], hodd⟩

/-- **Универсальный мост синтеза:** если `(compileLWord w).coeffA + (compileLWord w).coeffB = 3^w.length * n`
    и `n % 2 = 1`, то `resolveWordToNat w = some n`. -/
theorem resolveWordToNat_of_sum_eq (w : List FreeOp) (n : Nat)
    (hsum : (compileLWord w).coeffA + (compileLWord w).coeffB = ((3 ^ w.length : Nat) : Int) * (n : Int))
    (hodd : n % 2 = 1) :
    resolveWordToNat w = some n := by
  have h_depth : (compileLWord w).depth = w.length := compileLWord_depth_eq w
  unfold resolveWordToNat evalWordOnRoot
  dsimp only
  have hp_pos : ((3 ^ (compileLWord w).depth : Nat) : Int) ≥ 1 := by
    rw [h_depth]
    have : 3 ^ w.length ≥ 1 := Nat.one_le_pow _ 3 (by decide)
    omega
  have hsum_d : (compileLWord w).coeffA + (compileLWord w).coeffB =
                ((3 ^ (compileLWord w).depth : Nat) : Int) * (n : Int) := by
    rw [h_depth]; exact hsum
  have hpos : (compileLWord w).coeffA + (compileLWord w).coeffB > 0 := by
    rw [hsum_d]; exact Int.mul_pos (by omega) (by omega)
  have hmod : ((compileLWord w).coeffA + (compileLWord w).coeffB) %
              ((3 ^ (compileLWord w).depth : Nat) : Int) = 0 := by
    rw [hsum_d]; exact Int.mul_emod_right _ _
  have hdiv : ((compileLWord w).coeffA + (compileLWord w).coeffB) /
              ((3 ^ (compileLWord w).depth : Nat) : Int) = (n : Int) := by
    rw [hsum_d]; exact Int.mul_ediv_cancel_left _ (by omega)
  simp only [hpos, hmod, hdiv, decide_true, beq_self_eq_true, Bool.and_self, ite_true, Int.toNat_natCast]
  simp [hodd]

/-- **Шаг K1:** если `resolveWordToNat w = some n`, то `resolveWordToNat (w ++ [.black1]) = some (4 * n + 1)`. -/
theorem resolveWordToNat_append_K1 (w : List FreeOp) (n : Nat)
    (hres : resolveWordToNat w = some n) :
    resolveWordToNat (w ++ [.black1]) = some (4 * n + 1) := by
  obtain ⟨hsum, hodd⟩ := resolveWordToNat_extract w n hres
  apply resolveWordToNat_of_sum_eq
  · rw [compileLWord_append]
    dsimp only [List.foldl_cons, List.foldl_nil]
    unfold stepWordForm
    rw [compileLWord_depth_eq, List.length_append]
    dsimp only [List.length_cons, List.length_nil]
    have hp_succ : ((3 ^ (w.length + 1) : Nat) : Int) = 3 * ((3 ^ w.length : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
    rw [hp_succ]
    generalize (compileLWord w).coeffA = cA at hsum ⊢
    generalize (compileLWord w).coeffB = cB at hsum ⊢
    generalize ((3 ^ w.length : Nat) : Int) = p at hsum ⊢
    have h1 : 12 * (p * (n : Int)) = (3 * p) * (4 * (n : Int)) := by
      have h12 : (12 : Int) = 3 * 4 := rfl
      rw [h12, Int.mul_assoc, Int.mul_left_comm 4 p (n : Int), ← Int.mul_assoc]
    push_cast
    rw [Int.mul_add, Int.mul_one]
    omega
  · omega

/-- **Шаг R:** если `resolveWordToNat w = some n` и `n % 3 = 1`,
    то `resolveWordToNat (w ++ [.red]) = some ((4 * n - 1) / 3)`. -/
theorem resolveWordToNat_append_R (w : List FreeOp) (n : Nat)
    (hres : resolveWordToNat w = some n) (hmod3 : n % 3 = 1) :
    resolveWordToNat (w ++ [.red]) = some ((4 * n - 1) / 3) := by
  obtain ⟨hsum, hodd⟩ := resolveWordToNat_extract w n hres
  have hn_pos : n ≥ 1 := by omega
  apply resolveWordToNat_of_sum_eq
  · rw [compileLWord_append]
    dsimp only [List.foldl_cons, List.foldl_nil]
    unfold stepWordForm
    rw [compileLWord_depth_eq, List.length_append]
    dsimp only [List.length_cons, List.length_nil]
    have hp_succ : ((3 ^ (w.length + 1) : Nat) : Int) = 3 * ((3 ^ w.length : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
    rw [hp_succ]
    generalize (compileLWord w).coeffA = cA at hsum ⊢
    generalize (compileLWord w).coeffB = cB at hsum ⊢
    generalize ((3 ^ w.length : Nat) : Int) = p at hsum ⊢
    have hdiv3 : (((4 * n - 1) / 3 : Nat) : Int) * 3 = 4 * (n : Int) - 1 := by
      have hnat : ((4 * n - 1) / 3) * 3 = 4 * n - 1 := by omega
      have hcast : (((4 * n - 1) / 3 : Nat) : Int) * 3 = ((4 * n - 1 : Nat) : Int) := by
        exact_mod_cast hnat
      rw [hcast]; omega
    have h1 : 4 * (p * (n : Int)) - p = (3 * p) * (((4 * n - 1) / 3 : Nat) : Int) := by
      calc 4 * (p * (n : Int)) - p
        _ = p * (4 * (n : Int) - 1) := by
            rw [Int.mul_sub, Int.mul_one, Int.mul_left_comm]
        _ = p * ((((4 * n - 1) / 3 : Nat) : Int) * 3) := by rw [hdiv3]
        _ = (3 * p) * (((4 * n - 1) / 3 : Nat) : Int) := by
            rw [Int.mul_comm _ 3, ← Int.mul_assoc, Int.mul_comm p 3]
    omega
  · omega

/-- **Шаг B:** если `resolveWordToNat w = some n` и `n % 3 = 2`,
    то `resolveWordToNat (w ++ [.blue]) = some ((2 * n - 1) / 3)`. -/
theorem resolveWordToNat_append_B (w : List FreeOp) (n : Nat)
    (hres : resolveWordToNat w = some n) (hmod3 : n % 3 = 2) :
    resolveWordToNat (w ++ [.blue]) = some ((2 * n - 1) / 3) := by
  obtain ⟨hsum, hodd⟩ := resolveWordToNat_extract w n hres
  apply resolveWordToNat_of_sum_eq
  · rw [compileLWord_append]
    dsimp only [List.foldl_cons, List.foldl_nil]
    unfold stepWordForm
    rw [compileLWord_depth_eq, List.length_append]
    dsimp only [List.length_cons, List.length_nil]
    have hp_succ : ((3 ^ (w.length + 1) : Nat) : Int) = 3 * ((3 ^ w.length : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
    rw [hp_succ]
    generalize (compileLWord w).coeffA = cA at hsum ⊢
    generalize (compileLWord w).coeffB = cB at hsum ⊢
    generalize ((3 ^ w.length : Nat) : Int) = p at hsum ⊢
    have hdiv3 : (((2 * n - 1) / 3 : Nat) : Int) * 3 = 2 * (n : Int) - 1 := by
      have hnat : ((2 * n - 1) / 3) * 3 = 2 * n - 1 := by omega
      have hcast : (((2 * n - 1) / 3 : Nat) : Int) * 3 = ((2 * n - 1 : Nat) : Int) := by
        exact_mod_cast hnat
      rw [hcast]; omega
    have h1 : 2 * (p * (n : Int)) - p = (3 * p) * (((2 * n - 1) / 3 : Nat) : Int) := by
      calc 2 * (p * (n : Int)) - p
        _ = p * (2 * (n : Int) - 1) := by
            rw [Int.mul_sub, Int.mul_one, Int.mul_left_comm]
        _ = p * ((((2 * n - 1) / 3 : Nat) : Int) * 3) := by rw [hdiv3]
        _ = (3 * p) * (((2 * n - 1) / 3 : Nat) : Int) := by
            rw [Int.mul_comm _ 3, ← Int.mul_assoc, Int.mul_comm p 3]
    omega
  · omega

/-- **Шаг K0:** если `resolveWordToNat w = some n` и `n % 3 = 2`,
    то `resolveWordToNat (w ++ [.black0]) = some ((8 * n - 1) / 3)`. -/
theorem resolveWordToNat_append_K0 (w : List FreeOp) (n : Nat)
    (hres : resolveWordToNat w = some n) (hmod3 : n % 3 = 2) :
    resolveWordToNat (w ++ [.black0]) = some ((8 * n - 1) / 3) := by
  obtain ⟨hsum, hodd⟩ := resolveWordToNat_extract w n hres
  apply resolveWordToNat_of_sum_eq
  · rw [compileLWord_append]
    dsimp only [List.foldl_cons, List.foldl_nil]
    unfold stepWordForm
    rw [compileLWord_depth_eq, List.length_append]
    dsimp only [List.length_cons, List.length_nil]
    have hp_succ : ((3 ^ (w.length + 1) : Nat) : Int) = 3 * ((3 ^ w.length : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
    rw [hp_succ]
    generalize (compileLWord w).coeffA = cA at hsum ⊢
    generalize (compileLWord w).coeffB = cB at hsum ⊢
    generalize ((3 ^ w.length : Nat) : Int) = p at hsum ⊢
    have hdiv3 : (((8 * n - 1) / 3 : Nat) : Int) * 3 = 8 * (n : Int) - 1 := by
      have hnat : ((8 * n - 1) / 3) * 3 = 8 * n - 1 := by omega
      have hcast : (((8 * n - 1) / 3 : Nat) : Int) * 3 = ((8 * n - 1 : Nat) : Int) := by
        exact_mod_cast hnat
      rw [hcast]; omega
    have h1 : 8 * (p * (n : Int)) - p = (3 * p) * (((8 * n - 1) / 3 : Nat) : Int) := by
      calc 8 * (p * (n : Int)) - p
        _ = p * (8 * (n : Int) - 1) := by
            rw [Int.mul_sub, Int.mul_one, Int.mul_left_comm]
        _ = p * ((((8 * n - 1) / 3 : Nat) : Int) * 3) := by rw [hdiv3]
        _ = (3 * p) * (((8 * n - 1) / 3 : Nat) : Int) := by
            rw [Int.mul_comm _ 3, ← Int.mul_assoc, Int.mul_comm p 3]
    omega
  · omega


/-- Вспомогательная лемма: шаг `K1` из `ValidMacroNode u` даёт `ValidMacroNode`. -/
theorem valid_step_K1 (u : MacroNode) (hu : ValidMacroNode u)
    (hcan : u.lastOp ≠ some .blue) :
    ValidMacroNode { val := 4 * u.val + 1, lastOp := some .black1,
                     word := u.word ++ [.black1], isDeadEnd := false } where
  odd_val    := by dsimp only; have := hu.odd_val; omega
  last_match := (getLast?_append_singleton u.word .black1).symm
  dead_iff   := ⟨fun h => by simp at h, fun ⟨_, h⟩ => by simp at h⟩
  is_normal  := isNormalRootWord_append_singleton u.word .black1 hu.is_normal
                  (fun _ => by decide) (fun _ => by rw [← hu.last_match]; exact hcan)
  resolves   := resolveWordToNat_append_K1 u.word u.val hu.resolves

/-- Вспомогательная лемма: шаг `R` из `ValidMacroNode u` (`u.val % 3 = 1`, `u.word ≠ []`) даёт `ValidMacroNode`. -/
theorem valid_step_R (u : MacroNode) (hu : ValidMacroNode u)
    (hne : u.word ≠ []) (hmod : u.val % 3 = 1) :
    ValidMacroNode { val := (4 * u.val - 1) / 3, lastOp := some .red,
                     word := u.word ++ [.red], isDeadEnd := false } where
  odd_val    := by dsimp only; have := hu.odd_val; omega
  last_match := (getLast?_append_singleton u.word .red).symm
  dead_iff   := ⟨fun h => by simp at h, fun ⟨_, h⟩ => by simp at h⟩
  is_normal  := isNormalRootWord_append_singleton u.word .red hu.is_normal
                  (fun h => absurd h hne) (fun h => by contradiction)
  resolves   := resolveWordToNat_append_R u.word u.val hu.resolves hmod

/-- Вспомогательная лемма: шаг `B` из `ValidMacroNode u` (`u.val % 3 = 2`) даёт `ValidMacroNode`. -/
theorem valid_step_B (u : MacroNode) (hu : ValidMacroNode u)
    (hmod : u.val % 3 = 2) :
    ValidMacroNode { val := (2 * u.val - 1) / 3, lastOp := some .blue,
                     word := u.word ++ [.blue], isDeadEnd := (((2 * u.val - 1) / 3) % 3 == 0) } where
  odd_val    := by dsimp only; have := hu.odd_val; omega
  last_match := (getLast?_append_singleton u.word .blue).symm
  dead_iff   := ⟨fun h => by simp at h; exact ⟨h, rfl⟩, fun ⟨h, _⟩ => by simp [h]⟩
  is_normal  := isNormalRootWord_append_singleton u.word .blue hu.is_normal
                  (fun _ => by decide) (fun h => by contradiction)
  resolves   := resolveWordToNat_append_B u.word u.val hu.resolves hmod

/-- Вспомогательная лемма: шаг `K0` из `ValidMacroNode u` (`u.val % 3 = 2`) даёт `ValidMacroNode`. -/
theorem valid_step_K0 (u : MacroNode) (hu : ValidMacroNode u)
    (hmod : u.val % 3 = 2) :
    ValidMacroNode { val := (8 * u.val - 1) / 3, lastOp := some .black0,
                     word := u.word ++ [.black0], isDeadEnd := false } where
  odd_val    := by dsimp only; have := hu.odd_val; omega
  last_match := (getLast?_append_singleton u.word .black0).symm
  dead_iff   := ⟨fun h => by simp at h, fun ⟨_, h⟩ => by simp at h⟩
  is_normal  := isNormalRootWord_append_singleton u.word .black0 hu.is_normal
                  (fun _ => by decide) (fun h => by contradiction)
  resolves   := resolveWordToNat_append_K0 u.word u.val hu.resolves hmod

/-- **ТЕОРЕМА УРОВНЯ 8 (`macroStep_preserves_valid`).**
Любой макро-шаг `s ∈ macroChildren u` из математически корректного узла `ValidMacroNode u`
порождает математически корректного потомка `ValidMacroNode s.target`. -/
theorem macroStep_preserves_valid (u : MacroNode) (hu : ValidMacroNode u)
    (s : MacroStep) (hs : s ∈ macroChildren u) :
    ValidMacroNode s.target := by
  have hraw : ∀ (op : FreeOp) (v : MacroNode), (op, v) ∈ rawIntegerChildren u → ValidMacroNode v := by
    intro op v hmem
    unfold rawIntegerChildren at hmem
    split at hmem
    · simp at hmem
    · dsimp only at hmem
      match hmod : u.val % 3 with
      | 0 =>
          rw [hmod] at hmem
          by_cases hcan : (u.lastOp != some .blue) = true
          · simp [hcan] at hmem
            simp only [bne_iff_ne] at hcan
            rw [hmem.2]
            exact valid_step_K1 u hu hcan
          · simp [hcan] at hmem
      | 1 =>
          rw [hmod] at hmem
          simp only [List.mem_append] at hmem
          rcases hmem with hR | hK1
          · by_cases hemp : u.word.isEmpty = true
            · simp [hemp] at hR
            · simp [hemp] at hR
              rw [hR.2]
              have hne : u.word ≠ [] := by intro h; rw [h] at hemp; simp at hemp
              exact valid_step_R u hu hne hmod
          · by_cases hcan : (u.lastOp != some .blue) = true
            · simp [hcan] at hK1
              simp only [bne_iff_ne] at hcan
              rw [hK1.2]
              exact valid_step_K1 u hu hcan
            · simp [hcan] at hK1
      | n + 2 =>
          rw [hmod] at hmem
          have hmod2 : u.val % 3 = 2 := by omega
          simp only [List.mem_append] at hmem
          rcases hmem with (hB | hK0) | hK1
          · simp at hB
            rw [hB.2]
            exact valid_step_B u hu hmod2
          · simp at hK0
            rw [hK0.2]
            exact valid_step_K0 u hu hmod2
          · by_cases hcan : (u.lastOp != some .blue) = true
            · simp [hcan] at hK1
              simp only [bne_iff_ne] at hcan
              rw [hK1.2]
              exact valid_step_K1 u hu hcan
            · simp [hcan] at hK1
  unfold macroChildren at hs
  rw [List.mem_map] at hs
  obtain ⟨⟨op, v⟩, hmem_raw, rfl⟩ := hs
  have hv := hraw op v hmem_raw
  dsimp only
  split
  · rename_i hpipe
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpipe
    have hnot_blue : v.lastOp ≠ some .blue := by
      intro hb
      have hdead : v.isDeadEnd = true := hv.dead_iff.mpr ⟨hpipe.2, hb⟩
      rw [hpipe.1] at hdead
      contradiction
    exact valid_step_K1 v hv hnot_blue
  · exact hv


/-! ### Блок 2: Формальные теоремы о характеристическом многочлене матрицы переходов M_h -/

/-- **Теорема о явной матрице `3 * M_1` (`scaledMatrix_1_exact`):**
    Точная матрица переходов макро-состояний на горизонте $h = 1$ (умноженная на 3)
    имеет целочисленный вид `[[2, 0, 4, 0], [2, 0, 1, 0], [5, 1, 1, 1], [2, 1, 1, 1]]`. -/
theorem scaledMatrix_1_exact :
    (buildScaledMatrix 1).2 =
      [[2, 0, 4, 0], [2, 0, 1, 0], [5, 1, 1, 1], [2, 1, 1, 1] ] := by
  decide

/-- **Теорема о характеристическом многочлене `3 * M_1` (`charPoly_scaledMatrix_1`):**
    Характеристический многочлен $\det(\mu I - 3 M_1)$ равен $\mu^4 - 4\mu^3 - 17\mu^2 + 6\mu$,
    а его ненулевой фактор равен кубическому многочлену $\mu^3 - 4\mu^2 - 17\mu + 6$. -/
theorem charPoly_scaledMatrix_1 :
    characteristicPolyFaddeev (buildScaledMatrix 1).2 = [1, -4, -17, 6, 0] ∧
    stripZeroRoots (characteristicPolyFaddeev (buildScaledMatrix 1).2) = ([1, -4, -17, 6], 1) := by
  decide

/-- **Теорема о факторизации горизонта $h = 2$ (`charPoly_scaledMatrix_2_exact`):**
    Ненулевой фактор характеристического многочлена $\det(\mu I - 3 M_2)$ на горизонте $h = 2$
    в точности равен $\mu^7 - 4\mu^6 - 8\mu^5 - 30\mu^4 - 72\mu^3 - 270\mu^2 - 1377\mu + 486$. -/
theorem charPoly_scaledMatrix_2_exact :
    stripZeroRoots (characteristicPolyFaddeev (buildScaledMatrix 2).2) =
      ([1, -4, -8, -30, -72, -270, -1377, 486], 5) := by
  native_decide

/-- **Теорема о строгой локализации корня $\lambda_1$ (`lambda1_root_bracket`):**
    Для кубического многочлена $P(\lambda) = 9\lambda^3 - 12\lambda^2 - 17\lambda + 2$
    выполняется строгое неравенство знаков:
    $P(2160138 / 10^6) < 0$ и $P(2160139 / 10^6) > 0$. -/
theorem lambda1_root_bracket :
    evalPolyHomogExact [9, -12, -17, 2] 2160138 1000000 < 0 ∧
    evalPolyHomogExact [9, -12, -17, 2] 2160139 1000000 > 0 := by
  decide

/-! ### Блок 3: Универсальный резонансный диполь соседних нечётных чисел (ΔN = +2) -/

/-- **Теорема об универсальном диполе (`dipole_plus_two`):**
    Для любого слова $P$, разрешающегося в число $n$ (`resolveWordToNat P = some n`)
    с условием $n \bmod 9 = 7$ (например, $n = 853 \implies 12131 \leftrightarrow 12133$):
    * суффикс `[R, K1, K1, B]` порождает нечётное натуральное число $N = (128n - 5)/9$,
    * его резонансный двойник `[K1, B, R, K1]` порождает следующее нечётное натуральное число $N + 2 = (128n + 13)/9$. -/
theorem dipole_plus_two (P : List FreeOp) (n : Nat)
    (hres : resolveWordToNat P = some n) (hmod9 : n % 9 = 7) :
    resolveWordToNat (P ++ [.red, .black1, .black1, .blue]) = some ((128 * n - 5) / 9) ∧
    resolveWordToNat (P ++ [.black1, .blue, .red, .black1]) = some ((128 * n + 13) / 9) ∧
    (128 * n + 13) / 9 = (128 * n - 5) / 9 + 2 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 9 * q + 7 := ⟨n / 9, by omega⟩
  have hmod3 : n % 3 = 1 := by omega
  -- 1. Левая ветвь диполя: P ++ [R, K1, K1, B]
  let wL1 := P ++ [.red]
  let nL1 := (4 * n - 1) / 3
  have hL1 : resolveWordToNat wL1 = some nL1 := resolveWordToNat_append_R P n hres hmod3
  let wL2 := wL1 ++ [.black1]
  let nL2 := 4 * nL1 + 1
  have hL2 : resolveWordToNat wL2 = some nL2 := resolveWordToNat_append_K1 wL1 nL1 hL1
  let wL3 := wL2 ++ [.black1]
  let nL3 := 4 * nL2 + 1
  have hL3 : resolveWordToNat wL3 = some nL3 := resolveWordToNat_append_K1 wL2 nL2 hL2
  have hnL1_q : nL1 = 12 * q + 9 := by dsimp only [nL1]; rw [hq]; omega
  have hnL3_q : nL3 = 192 * q + 149 := by dsimp only [nL3, nL2]; rw [hnL1_q]; omega
  have hmodL3 : nL3 % 3 = 2 := by omega
  let wL4 := wL3 ++ [.blue]
  let nL4 := (2 * nL3 - 1) / 3
  have hL4 : resolveWordToNat wL4 = some nL4 := resolveWordToNat_append_B wL3 nL3 hL3 hmodL3
  -- 2. Правая ветвь диполя: P ++ [K1, B, R, K1]
  let wR1 := P ++ [.black1]
  let nR1 := 4 * n + 1
  have hR1 : resolveWordToNat wR1 = some nR1 := resolveWordToNat_append_K1 P n hres
  have hnR1_q : nR1 = 36 * q + 29 := by dsimp only [nR1]; rw [hq]; omega
  have hmodR1 : nR1 % 3 = 2 := by omega
  let wR2 := wR1 ++ [.blue]
  let nR2 := (2 * nR1 - 1) / 3
  have hR2 : resolveWordToNat wR2 = some nR2 := resolveWordToNat_append_B wR1 nR1 hR1 hmodR1
  have hnR2_q : nR2 = 24 * q + 19 := by dsimp only [nR2]; rw [hnR1_q]; omega
  have hmodR2 : nR2 % 3 = 1 := by omega
  let wR3 := wR2 ++ [.red]
  let nR3 := (4 * nR2 - 1) / 3
  have hR3 : resolveWordToNat wR3 = some nR3 := resolveWordToNat_append_R wR2 nR2 hR2 hmodR2
  let wR4 := wR3 ++ [.black1]
  let nR4 := 4 * nR3 + 1
  have hR4 : resolveWordToNat wR4 = some nR4 := resolveWordToNat_append_K1 wR3 nR3 hR3
  -- 3. Сводим списки и числа через q
  have hwL : wL4 = P ++ [.red, .black1, .black1, .blue] := by
    dsimp only [wL4, wL3, wL2, wL1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hwR : wR4 = P ++ [.black1, .blue, .red, .black1] := by
    dsimp only [wR4, wR3, wR2, wR1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnL : nL4 = (128 * n - 5) / 9 := by dsimp only [nL4]; rw [hnL3_q, hq]; omega
  have hnR : nR4 = (128 * n + 13) / 9 := by dsimp only [nR4, nR3]; rw [hnR2_q, hq]; omega
  rw [hwL, hnL] at hL4
  rw [hwR, hnR] at hR4
  exact ⟨hL4, hR4, by rw [hq]; omega⟩


/-- **Теорема о втором универсальном диполе (`dipole_plus_four`):**
    Для любого слова $P$, разрешающегося в число $n$ (`resolveWordToNat P = some n`)
    с условием $n \bmod 9 = 0$ (например, $n = 81 \implies 4621 \leftrightarrow 4625$):
    * суффикс `[K1, R, K1, K0]` порождает нечётное натуральное число $N = (512n + 117)/9$,
    * его резонансный двойник `[K1, K1, K0, R]` порождает нечётное число $N + 4 = (512n + 153)/9$. -/
theorem dipole_plus_four (P : List FreeOp) (n : Nat)
    (hres : resolveWordToNat P = some n) (hmod9 : n % 9 = 0) :
    resolveWordToNat (P ++ [.black1, .red, .black1, .black0]) = some ((512 * n + 117) / 9) ∧
    resolveWordToNat (P ++ [.black1, .black1, .black0, .red]) = some ((512 * n + 153) / 9) ∧
    (512 * n + 153) / 9 = (512 * n + 117) / 9 + 4 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 9 * q := ⟨n / 9, by omega⟩
  -- 1. Левая ветвь диполя: P ++ [K1, R, K1, K0]
  let wL1 := P ++ [.black1]
  let nL1 := 4 * n + 1
  have hL1 : resolveWordToNat wL1 = some nL1 := resolveWordToNat_append_K1 P n hres
  have hnL1_q : nL1 = 36 * q + 1 := by dsimp only [nL1]; rw [hq]; omega
  have hmodL1 : nL1 % 3 = 1 := by omega
  let wL2 := wL1 ++ [.red]
  let nL2 := (4 * nL1 - 1) / 3
  have hL2 : resolveWordToNat wL2 = some nL2 := resolveWordToNat_append_R wL1 nL1 hL1 hmodL1
  have hnL2_q : nL2 = 48 * q + 1 := by dsimp only [nL2]; rw [hnL1_q]; omega
  let wL3 := wL2 ++ [.black1]
  let nL3 := 4 * nL2 + 1
  have hL3 : resolveWordToNat wL3 = some nL3 := resolveWordToNat_append_K1 wL2 nL2 hL2
  have hnL3_q : nL3 = 192 * q + 5 := by dsimp only [nL3]; rw [hnL2_q]; omega
  have hmodL3 : nL3 % 3 = 2 := by omega
  let wL4 := wL3 ++ [.black0]
  let nL4 := (8 * nL3 - 1) / 3
  have hL4 : resolveWordToNat wL4 = some nL4 := resolveWordToNat_append_K0 wL3 nL3 hL3 hmodL3
  -- 2. Правая ветвь диполя: P ++ [K1, K1, K0, R]
  let wR1 := P ++ [.black1]
  let nR1 := 4 * n + 1
  have hR1 : resolveWordToNat wR1 = some nR1 := resolveWordToNat_append_K1 P n hres
  let wR2 := wR1 ++ [.black1]
  let nR2 := 4 * nR1 + 1
  have hR2 : resolveWordToNat wR2 = some nR2 := resolveWordToNat_append_K1 wR1 nR1 hR1
  have hnR2_q : nR2 = 144 * q + 5 := by dsimp only [nR2, nR1]; rw [hq]; omega
  have hmodR2 : nR2 % 3 = 2 := by omega
  let wR3 := wR2 ++ [.black0]
  let nR3 := (8 * nR2 - 1) / 3
  have hR3 : resolveWordToNat wR3 = some nR3 := resolveWordToNat_append_K0 wR2 nR2 hR2 hmodR2
  have hnR3_q : nR3 = 384 * q + 13 := by dsimp only [nR3]; rw [hnR2_q]; omega
  have hmodR3 : nR3 % 3 = 1 := by omega
  let wR4 := wR3 ++ [.red]
  let nR4 := (4 * nR3 - 1) / 3
  have hR4 : resolveWordToNat wR4 = some nR4 := resolveWordToNat_append_R wR3 nR3 hR3 hmodR3
  -- 3. Сводим списки и числа через q
  have hwL : wL4 = P ++ [.black1, .red, .black1, .black0] := by
    dsimp only [wL4, wL3, wL2, wL1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hwR : wR4 = P ++ [.black1, .black1, .black0, .red] := by
    dsimp only [wR4, wR3, wR2, wR1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnL : nL4 = (512 * n + 117) / 9 := by dsimp only [nL4]; rw [hnL3_q, hq]; omega
  have hnR : nR4 = (512 * n + 153) / 9 := by dsimp only [nR4]; rw [hnR3_q, hq]; omega
  rw [hwL, hnL] at hL4
  rw [hwR, hnR] at hR4
  exact ⟨hL4, hR4, by rw [hq]; omega⟩


/-- **Теорема о базовом 3-буквенном диполе (`dipole_len3_plus_four`):**
    Для любого слова $P$, разрешающегося в число $n$ (`resolveWordToNat P = some n`)
    с условием $n \bmod 9 = 1$:
    * суффикс `[R, K1, K0]` порождает нечётное натуральное число $N = (128n - 11)/9$,
    * его резонансный двойник `[K1, K0, R]` порождает нечётное число $N + 4 = (128n + 25)/9$. -/
theorem dipole_len3_plus_four (P : List FreeOp) (n : Nat)
    (hres : resolveWordToNat P = some n) (hmod9 : n % 9 = 1) :
    resolveWordToNat (P ++ [.red, .black1, .black0]) = some ((128 * n - 11) / 9) ∧
    resolveWordToNat (P ++ [.black1, .black0, .red]) = some ((128 * n + 25) / 9) ∧
    (128 * n + 25) / 9 = (128 * n - 11) / 9 + 4 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 9 * q + 1 := ⟨n / 9, by omega⟩
  have hmod3 : n % 3 = 1 := by omega
  -- 1. Левая ветвь: P ++ [R, K1, K0]
  let wL1 := P ++ [.red]
  let nL1 := (4 * n - 1) / 3
  have hL1 : resolveWordToNat wL1 = some nL1 := resolveWordToNat_append_R P n hres hmod3
  have hnL1_q : nL1 = 12 * q + 1 := by dsimp only [nL1]; rw [hq]; omega
  let wL2 := wL1 ++ [.black1]
  let nL2 := 4 * nL1 + 1
  have hL2 : resolveWordToNat wL2 = some nL2 := resolveWordToNat_append_K1 wL1 nL1 hL1
  have hnL2_q : nL2 = 48 * q + 5 := by dsimp only [nL2]; rw [hnL1_q]; omega
  have hmodL2 : nL2 % 3 = 2 := by omega
  let wL3 := wL2 ++ [.black0]
  let nL3 := (8 * nL2 - 1) / 3
  have hL3 : resolveWordToNat wL3 = some nL3 := resolveWordToNat_append_K0 wL2 nL2 hL2 hmodL2
  -- 2. Правая ветвь: P ++ [K1, K0, R]
  let wR1 := P ++ [.black1]
  let nR1 := 4 * n + 1
  have hR1 : resolveWordToNat wR1 = some nR1 := resolveWordToNat_append_K1 P n hres
  have hnR1_q : nR1 = 36 * q + 5 := by dsimp only [nR1]; rw [hq]; omega
  have hmodR1 : nR1 % 3 = 2 := by omega
  let wR2 := wR1 ++ [.black0]
  let nR2 := (8 * nR1 - 1) / 3
  have hR2 : resolveWordToNat wR2 = some nR2 := resolveWordToNat_append_K0 wR1 nR1 hR1 hmodR1
  have hnR2_q : nR2 = 96 * q + 13 := by dsimp only [nR2]; rw [hnR1_q]; omega
  have hmodR2 : nR2 % 3 = 1 := by omega
  let wR3 := wR2 ++ [.red]
  let nR3 := (4 * nR2 - 1) / 3
  have hR3 : resolveWordToNat wR3 = some nR3 := resolveWordToNat_append_R wR2 nR2 hR2 hmodR2
  -- 3. Сводим списки и числа через q
  have hwL : wL3 = P ++ [.red, .black1, .black0] := by
    dsimp only [wL3, wL2, wL1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hwR : wR3 = P ++ [.black1, .black0, .red] := by
    dsimp only [wR3, wR2, wR1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnL : nL3 = (128 * n - 11) / 9 := by dsimp only [nL3]; rw [hnL2_q, hq]; omega
  have hnR : nR3 = (128 * n + 25) / 9 := by dsimp only [nR3]; rw [hnR2_q, hq]; omega
  rw [hwL, hnL] at hL3
  rw [hwR, hnR] at hR3
  exact ⟨hL3, hR3, by rw [hq]; omega⟩


/-! ### Блок 4: Полиномиальная граница резонансных классов O(d³) -/

/-- Вектор намотки слова `w` как 4-кортеж `(cB, cR, cK0, cK1)` -/
def wordWinding4 (w : List FreeOp) : Nat × Nat × Nat × Nat :=
  w.foldl (fun (cB, cR, cK0, cK1) op =>
    match op with
    | .blue   => (cB + 1, cR, cK0, cK1)
    | .red    => (cB, cR + 1, cK0, cK1)
    | .black0 => (cB, cR, cK0 + 1, cK1)
    | .black1 => (cB, cR, cK0, cK1 + 1)
  ) (0, 0, 0, 0)

/-- Сумма координат `wordWinding4 w` равна длине слова `w.length` -/
theorem wordWinding4_sum_eq_length (w : List FreeOp) :
    let (a, b, c, d) := wordWinding4 w
    a + b + c + d = w.length := by
  suffices h : ∀ (ws : List FreeOp) (c1 c2 c3 c4 : Nat),
      let (r1, r2, r3, r4) := ws.foldl (fun (cB, cR, cK0, cK1) op =>
        match op with
        | .blue   => (cB + 1, cR, cK0, cK1)
        | .red    => (cB, cR + 1, cK0, cK1)
        | .black0 => (cB, cR, cK0 + 1, cK1)
        | .black1 => (cB, cR, cK0, cK1 + 1)) (c1, c2, c3, c4)
      r1 + r2 + r3 + r4 = c1 + c2 + c3 + c4 + ws.length by
    unfold wordWinding4
    have h0 := h w 0 0 0 0
    dsimp only at h0 ⊢
    omega
  intro ws
  induction ws with
  | nil => intro c1 c2 c3 c4; dsimp only [List.foldl_nil, List.length_nil]; omega
  | cons x xs ih =>
      intro c1 c2 c3 c4
      dsimp only [List.foldl_cons, List.length_cons]
      cases x with
      | blue   => have h1 := ih (c1 + 1) c2 c3 c4; dsimp only at h1 ⊢; omega
      | red    => have h1 := ih c1 (c2 + 1) c3 c4; dsimp only at h1 ⊢; omega
      | black0 => have h1 := ih c1 c2 (c3 + 1) c4; dsimp only at h1 ⊢; omega
      | black1 => have h1 := ih c1 c2 c3 (c4 + 1); dsimp only at h1 ⊢; omega

/-- Рекурсивное перечисление всех 2-композиций `(a, b)` с `a + b = n` -/
def compositions2 : Nat → List (Nat × Nat)
  | 0     => [(0, 0)]
  | n + 1 => (0, n + 1) :: (compositions2 n).map (fun (a, b) => (a + 1, b))

theorem compositions2_length : ∀ (n : Nat), (compositions2 n).length = n + 1
  | 0     => rfl
  | n + 1 => by unfold compositions2; simp [compositions2_length n]

theorem mem_compositions2 : ∀ (n a b : Nat), a + b = n → (a, b) ∈ compositions2 n
  | 0, 0, 0, _         => by simp [compositions2]
  | 0, 0, b + 1, h     => by omega
  | 0, a + 1, b, h     => by omega
  | n + 1, 0, b, h     => by
      have hb : b = n + 1 := by omega
      rw [hb]; unfold compositions2; simp
  | n + 1, a + 1, b, h => by
      unfold compositions2
      simp only [List.mem_cons, List.mem_map, Prod.mk.injEq]
      right
      exact ⟨(a, b), mem_compositions2 n a b (by omega), ⟨rfl, rfl⟩⟩


/-- Рекурсивное перечисление всех 3-композиций `(a, b, c)` с `a + b + c = n` -/
def compositions3 : Nat → List (Nat × Nat × Nat)
  | 0     => [(0, 0, 0)]
  | n + 1 => (compositions2 (n + 1)).map (fun (b, c) => (0, b, c)) ++
             (compositions3 n).map (fun (a, b, c) => (a + 1, b, c))

theorem compositions3_length_formula : ∀ (n : Nat),
    2 * (compositions3 n).length = (n + 1) * (n + 2)
  | 0     => rfl
  | n + 1 => by
      unfold compositions3
      rw [List.length_append, List.length_map, List.length_map, compositions2_length]
      have ih := compositions3_length_formula n
      have h_alg : (n + 1 + 1) * (n + 1 + 2) = (n + 1) * (n + 2) + 2 * (n + 1 + 1) := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      omega

theorem mem_compositions3 : ∀ (n a b c : Nat), a + b + c = n → (a, b, c) ∈ compositions3 n
  | 0, 0, b, c, h         => by
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      rw [hb, hc]; simp [compositions3]
  | 0, a + 1, b, c, h     => by omega
  | n + 1, 0, b, c, h     => by
      unfold compositions3
      rw [List.mem_append, List.mem_map]
      left
      exact ⟨(b, c), mem_compositions2 (n + 1) b c (by omega), rfl⟩
  | n + 1, a + 1, b, c, h => by
      unfold compositions3
      rw [List.mem_append, List.mem_map, List.mem_map]
      right
      exact ⟨(a, b, c), mem_compositions3 n a b c (by omega), rfl⟩

/-- Рекурсивное перечисление всех 4-композиций `(a, b, c, d)` с `a + b + c + d = n` -/
def compositions4 : Nat → List (Nat × Nat × Nat × Nat)
  | 0     => [(0, 0, 0, 0)]
  | n + 1 => (compositions3 (n + 1)).map (fun (b, c, d) => (0, b, c, d)) ++
             (compositions4 n).map (fun (a, b, c, d) => (a + 1, b, c, d))

/-- **Теорема о полиномиальной верхней границе резонансных классов (`winding_classes_poly_bound`):**
    Число всех возможных векторов намотки `(cB, cR, cK0, cK1)` на глубине $d$
    строго равно кубическому многочлену $\binom{d+3}{3} = \frac{(d+1)(d+2)(d+3)}{6}$
    (в целой форме: $6 \cdot |\text{compositions4 } d| = (d+1)(d+2)(d+3)$). -/
theorem winding_classes_poly_bound : ∀ (d : Nat),
    6 * (compositions4 d).length = (d + 1) * (d + 2) * (d + 3)
  | 0     => rfl
  | d + 1 => by
      unfold compositions4
      rw [List.length_append, List.length_map, List.length_map]
      have ih3 := compositions3_length_formula (d + 1)
      have ih4 := winding_classes_poly_bound d
      have h_alg : (d + 1 + 1) * (d + 1 + 2) * (d + 1 + 3) =
                   (d + 1) * (d + 2) * (d + 3) + 3 * ((d + 1 + 1) * (d + 1 + 2)) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        have hc1 : d * 2 = 2 * d := Nat.mul_comm d 2
        have hc2 : (d * 2) * d = 2 * (d * d) := by rw [hc1, Nat.mul_assoc]
        have hc3 : d * (2 * d) = 2 * (d * d) := Nat.mul_left_comm d 2 d
        have hc4 : d * 3 = 3 * d := Nat.mul_comm d 3
        omega
      omega


theorem mem_compositions4 : ∀ (n a b c d : Nat),
    a + b + c + d = n → (a, b, c, d) ∈ compositions4 n
  | 0, 0, b, c, d, h         => by
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      have hd : d = 0 := by omega
      rw [hb, hc, hd]; simp [compositions4]
  | 0, a + 1, b, c, d, h     => by omega
  | n + 1, 0, b, c, d, h     => by
      unfold compositions4
      rw [List.mem_append, List.mem_map]
      left
      exact ⟨(b, c, d), mem_compositions3 (n + 1) b c d (by omega), rfl⟩
  | n + 1, a + 1, b, c, d, h => by
      unfold compositions4
      rw [List.mem_append, List.mem_map, List.mem_map]
      right
      exact ⟨(a, b, c, d), mem_compositions4 n a b c d (by omega), rfl⟩

/-- **Теорема о полноте кристаллографической классификации (`wordWinding4_in_poly_classes`):**
    Вектор намотки любого слова $w$ длины $d$ обязательно принадлежит конечному
    полиномиальному семейству `compositions4 d` размера $\binom{d+3}{3}$. -/
theorem wordWinding4_in_poly_classes (w : List FreeOp) :
    wordWinding4 w ∈ compositions4 w.length := by
  have hsum := wordWinding4_sum_eq_length w
  rcases h : wordWinding4 w with ⟨a, b, c, d⟩
  rw [h] at hsum
  exact mem_compositions4 w.length a b c d hsum


end CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems
