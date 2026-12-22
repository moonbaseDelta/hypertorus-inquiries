import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-!
# Точная многошаговая матрица памяти (`p11__Graph8_MacroTree.ExactMemoryMatrix`)

Устраняет одношаговое марковское усреднение из `Matrix.lean`:
* Для горизонта памяти $h \ge 1$ рассматривает точные $h$-шаговые траектории макро-дерева
  по модулю $3^{h+1}$, где все промежуточные деления на 3 выполняются детерминированно
  без потери разрядов!
* Вычисляет $h$-шаговую целочисленную матрицу перехода $3^h \cdot T_h$ и извлекает
  последовательность уточняющихся алгебраических показателей роста $\lambda^{(1)}, \lambda^{(2)}, \lambda^{(3)}$.
-/

namespace CollatzRemake.p11__Graph8_MacroTree.f039t__ExactMemoryMatrix

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p11__Graph8_MacroTree
open CollatzRemake.p11__Graph8_MacroTree.f037d__Matrix
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-- Один точный детерминированный макро-шаг над `(val, isBlue)` без взятия модуля:
    возвращает список активных потомков `(val', isBlue')` (тупики отбрасываются). -/
def exactMacroStepPair (val : Nat) (isBlue : Bool) : List (Nat × Bool) :=
  if val % 3 == 0 && isBlue then []
  else
    let canK1 := !isBlue
    let rawK1 := if canK1 then [(4 * val + 1, false)] else []
    let rawDiv :=
      match val % 3 with
      | 0 => []
      | 1 => [((4 * val - 1) / 3, false)]
      | _ =>
          -- let nB := (2 * val - 1) / 3
          -- let stepB := if nB % 3 == 0 then [] else [(nB, true)]
          -- let nK0 := (8 * val - 1) / 3
          -- stepB ++ [(nK0, false)]
          let nB := (2 * val - 1) / 3
          let nK0 := (8 * val - 1) / 3
          [(nB, true), (nK0, false)]
    -- (rawDiv ++ rawK1).map fun (v, b) =>
    --   if v % 3 == 0 then (4 * v + 1, false) else (v, b)
    (rawDiv ++ rawK1).map fun (v, b) =>
      if v % 3 == 0 && !b then (4 * v + 1, false) else (v, b)
    -- (rawK1 ++ rawDiv).map fun (v, b) =>
    --   if v % 3 == 0 then (4 * v + 1, false) else (v, b)

/-- Применяет `exactMacroStepPair` ровно `steps` раз подряд, возвращая мультисет
    активных потомков `(val_h, isBlue_h)` на глубине `steps`. -/
def iterateExactMacroSteps : Nat → List (Nat × Bool) → List (Nat × Bool)
  | 0, cur     => cur
  | s + 1, cur =>
      let nxt := cur.flatMap (fun (v, b) => exactMacroStepPair v b)
      iterateExactMacroSteps s nxt

/-- Строит точную $h$-шаговую целочисленную матрицу `3^h * T_h` размера `4 × 4`
    на базовых состояниях `[(1, ¬B), (1, B), (2, ¬B), (2, B)]`:
    для каждого базового состояния `(r0, b0)` перебирает все $3^h$ точных подъёмов
    $n_0 = r_0 + 3 \cdot t$ ($t \in \{0, \dots, 3^h - 1\}$) по модулю $3^{h+1}$,
    прогоняет **без усреднения** $h$ макро-шагов и подсчитывает распределение финальных классов! -/
def buildBlockMemoryMatrix (h : Nat) : List (List Nat) :=
  let baseStates := allMacroStates 1 -- 4 базовых состояния: (1,F), (1,T), (2,F), (2,T)
  let lifts := List.range (3 ^ h)
  baseStates.map fun s0 =>
    let baseOdd := if s0.rem % 2 == 1 then s0.rem else s0.rem + 3
    let allEndpoints := lifts.flatMap fun t =>
      let n0 := baseOdd + 6 * t
      iterateExactMacroSteps h [(n0, s0.isBlue)]
    baseStates.map fun sTarget =>
      (allEndpoints.filter (fun (vh, bh) => vh % 3 == sTarget.rem && bh == sTarget.isBlue)).length

/-- Вычисляет рациональное приближение $\lambda^{(h)} = (\mu_{\max}(3^h T_h))^{1/h} / 3$
    через след высокой степени матрицы $A_h = 3^h T_h$:
    так как $\text{Tr}(A_h^{k+1}) / \text{Tr}(A_h^k) \to \mu_{\max} = (3 \lambda^{(h)})^h$,
    возводим $(3 \lambda)^h$ в рациональную дробь `num / den`! -/
def estimateBlockGrowth (h : Nat) : Nat × Nat := Id.run do
  let Ah := buildBlockMemoryMatrix h
  let mut mPow := Ah
  for _ in List.range 11 do
    mPow := matMul mPow Ah
  let tr12 := matTrace mPow
  let mPow13 := matMul mPow Ah
  let tr13 := matTrace mPow13
  return (tr13, (3 ^ h) * tr12)




/-! ### Формальные теоремы Пути А: редукция 4×4 → 3×3 и многочлены памяти -/

/-- Редукция $4 \times 4$ матрицы $A$ на инвариантное 3-мерное подпространство
    $V_3 = \text{span}\{ e_{(1,\neg B)}, e_{(2,\neg B)}, e_{(1,B)} + e_{(2,B)} \}$ (при равенстве столбцов 2 и 4). -/
def reduceTo3x3 (A : List (List Nat)) : List (List Nat) :=
  let r0 := A.getD 0 []
  let r1 := A.getD 1 []
  let r2 := A.getD 2 []
  let r3 := A.getD 3 []
  [ [r0.getD 0 0, r0.getD 2 0, r0.getD 1 0],
    [r2.getD 0 0, r2.getD 2 0, r2.getD 1 0],
    [r1.getD 0 0 + r3.getD 0 0, r1.getD 2 0 + r3.getD 2 0, r1.getD 1 0 + r3.getD 1 0] ]

/-- Вспомогательная проверка равенства 2-го и 4-го столбцов во всех строках $4 \times 4$ матрицы -/
def hasEqualBlueCols (A : List (List Nat)) : Bool :=
  A.all fun row => row.getD 1 0 == row.getD 3 0

/-- **Теорема об инвариантной редукции $4 \times 4 \to 3 \times 3$ (`blockMemory_3x3_reduction`):**
    Для горизонтов памяти $h \in \{1, 2, 3\}$ матрица $3^h T_h$ обладает точной симметрией
    столбцов `(1, B)` и `(2, B)` (`hasEqualBlueCols`), а её сужение на 3-мерное подпространство $V_3$
    имеет **строго тот же самый неприводимый кубический характеристический многочлен**. -/
theorem blockMemory_3x3_reduction :
    (hasEqualBlueCols (buildBlockMemoryMatrix 1) = true ∧
     characteristicPolyFaddeev (reduceTo3x3 (buildBlockMemoryMatrix 1)) = [1, -4, -17, 6]) ∧
    (hasEqualBlueCols (buildBlockMemoryMatrix 2) = true ∧
     characteristicPolyFaddeev (reduceTo3x3 (buildBlockMemoryMatrix 2)) = [1, -50, 337, -36]) ∧
    (hasEqualBlueCols (buildBlockMemoryMatrix 3) = true ∧
     characteristicPolyFaddeev (reduceTo3x3 (buildBlockMemoryMatrix 3)) = [1, -250, -6029, 216]) := by
  native_decide



/-- Проекция вектора из инвариантного подпространства $V_3 = \{v \mid v_1 = v_3\}$ в $\mathbb{N}^3$ -/
def projectV3 (v : List Nat) : List Nat :=
  [v.getD 0 0, v.getD 2 0, v.getD 1 0]

/-- Обратное вложение из $\mathbb{N}^3$ в $V_3 = \{v \mid v_1 = v_3\} \subset \mathbb{N}^4$ -/
def embedV3 (w : List Nat) : List Nat :=
  [w.getD 0 0, w.getD 2 0, w.getD 1 0, w.getD 2 0]

/-- **Теорема о сохранении следа при редукции $4 \times 4 \to 3 \times 3$ (`reduceTo3x3_trace_eq`):**
    Для любой $4 \times 4$ матрицы $A$, у которой 2-й и 4-й столбцы совпадают ($A_{i,1} = A_{i,3}$),
    след редуцированной $3 \times 3$ матрицы строго равен следу исходной $4 \times 4$ матрицы. -/
theorem reduceTo3x3_trace_eq (r0 r1 r2 r3 : List Nat)
    (h3 : r3.getD 1 0 = r3.getD 3 0) :
    matTrace (reduceTo3x3 [r0, r1, r2, r3]) = matTrace [r0, r1, r2, r3] := by
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  unfold reduceTo3x3 matTrace
  dsimp only [List.length_cons, List.length_nil]
  rw [hr3, hr4]
  simp [List.getD] at h3 ⊢
  omega


/-- **Теорема о точной коммутации оператора на подпространстве $V_3$ (`reduceTo3x3_commutes_embed`):**
    Для любой $4 \times 4$ матрицы $A$ с равными 2-м и 4-м столбцами действие $A$ на любой вектор
    из инвариантного подпространства $V_3$ в точности совпадает с действием $3 \times 3$ матрицы
    `reduceTo3x3 A` с последующим вложением `embedV3`. -/
theorem reduceTo3x3_commutes_embed (r0 r1 r2 r3 : List Nat)
    (h0 : r0.getD 1 0 = r0.getD 3 0)
    (h1 : r1.getD 1 0 = r1.getD 3 0)
    (h2 : r2.getD 1 0 = r2.getD 3 0)
    (h3 : r3.getD 1 0 = r3.getD 3 0)
    (x0 x2 xB : Nat) :
    vecMatMul (embedV3 [x0, x2, xB]) [r0, r1, r2, r3] =
    embedV3 (vecMatMul [x0, x2, xB] (reduceTo3x3 [r0, r1, r2, r3])) := by
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  unfold embedV3 reduceTo3x3 vecMatMul
  dsimp only [List.length_cons, List.length_nil]
  rw [hr3, hr4]
  simp [List.getD, Nat.mul_add] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega


/-- Вспомогательная лемма: проекция одного шага проглатывания трубки из `macroChildren`
    для не-тупикового кандидата `v` (`v.isDeadEnd = false`) совпадает с простым условием `v.val % 3 == 0`. -/
theorem macroStep_proj_eq (op : FreeOp) (v : MacroNode) (hnd : v.isDeadEnd = false) :
    (let s : MacroStep :=
       if v.val % 3 == 0 && !v.isDeadEnd then
         { target := { val := 4 * v.val + 1, lastOp := some .black1,
                       word := v.word ++ [.black1], isDeadEnd := false },
           fragment := [op, .black1] }
       else
         { target := v, fragment := [op] }
     (s.target.val, s.target.lastOp == some .blue)) =
    (if v.val % 3 == 0 then (4 * v.val + 1, false) else (v.val, v.lastOp == some .blue)) := by
  by_cases h3 : (v.val % 3 == 0) = true
  · simp [h3, hnd]
  · simp [h3, hnd]


/-- Лемма 1 для `exactMacroStepPair_eq_macroChildren`: случай `u.val % 3 = 0` -/
theorem exactMacroStepPair_eq_mod0 (u : MacroNode)
    (hu : ValidMacroNode u) (hne_word : u.word ≠ []) (hmod : u.val % 3 = 0) :
    exactMacroStepPair u.val (u.lastOp == some .blue) =
      (macroChildren u).map (fun s => (s.target.val, s.target.lastOp == some .blue)) := by
  have hemp : u.word.isEmpty = false := by
    cases h : u.word with
    | nil => exact absurd h hne_word
    | cons _ _ => rfl
  by_cases hb : u.lastOp = some .blue
  · have hdead : u.isDeadEnd = true := hu.dead_iff.mpr ⟨hmod, hb⟩
    simp [exactMacroStepPair, macroChildren, rawIntegerChildren, hmod, hb, hdead]
  · have hnd : u.isDeadEnd = false := by
      cases hd : u.isDeadEnd with
      | false => rfl
      | true =>
          have ⟨_, hb'⟩ := hu.dead_iff.mp hd
          exact absurd hb' hb
    have h4 : (4 * u.val + 1) % 3 = 1 := by omega
    simp [exactMacroStepPair, macroChildren, rawIntegerChildren, hmod, hb, hnd, bne, h4]


/-- Лемма 2 для `exactMacroStepPair_eq_macroChildren`: случай `u.val % 3 = 1` -/
theorem exactMacroStepPair_eq_mod1 (u : MacroNode)
    (hu : ValidMacroNode u) (hne_word : u.word ≠ []) (hmod : u.val % 3 = 1) :
    exactMacroStepPair u.val (u.lastOp == some .blue) =
      (macroChildren u).map (fun s => (s.target.val, s.target.lastOp == some .blue)) := by
  have hemp : u.word.isEmpty = false := by
    cases h : u.word with
    | nil => exact absurd h hne_word
    | cons _ _ => rfl
  have hnd : u.isDeadEnd = false := by
    cases hd : u.isDeadEnd with
    | false => rfl
    | true =>
        have ⟨h0, _⟩ := hu.dead_iff.mp hd
        omega
  have h4 : (4 * u.val + 1) % 3 = 2 := by omega
  by_cases hR3 : ((4 * u.val - 1) / 3) % 3 = 0
  · by_cases hb : u.lastOp = some .blue <;>
      simp [exactMacroStepPair, macroChildren, rawIntegerChildren, hemp, hmod, hb, hnd, beq_iff_eq, bne, h4, hR3]
  · by_cases hb : u.lastOp = some .blue <;>
      simp [exactMacroStepPair, macroChildren, rawIntegerChildren, hemp, hmod, hb, hnd, beq_iff_eq, bne, h4, hR3]


/-- Лемма 3 для `exactMacroStepPair_eq_macroChildren`: случай `u.val % 3 = 2` -/
theorem exactMacroStepPair_eq_mod2 (u : MacroNode)
    (hu : ValidMacroNode u) (_ : u.word ≠ []) (hmod : u.val % 3 = 2) :
    exactMacroStepPair u.val (u.lastOp == some .blue) =
      (macroChildren u).map (fun s => (s.target.val, s.target.lastOp == some .blue)) := by
  have hnd : u.isDeadEnd = false := by
    cases hd : u.isDeadEnd with
    | false => rfl
    | true =>
        have ⟨h0, _⟩ := hu.dead_iff.mp hd
        omega
  have h4 : (4 * u.val + 1) % 3 = 0 := by omega
  by_cases hB3 : ((2 * u.val - 1) / 3) % 3 = 0 <;>
    by_cases hK03 : ((8 * u.val - 1) / 3) % 3 = 0 <;>
    by_cases hb : u.lastOp = some .blue <;>
    simp [exactMacroStepPair, macroChildren, rawIntegerChildren, hmod, hb, hnd, beq_iff_eq, bne, h4, hB3, hK03]



/-- **Теорема о точном соответствии числового шага памяти и реального `macroChildren`
    (`exactMacroStepPair_eq_macroChildren`):**
    Для любого не-корневого корректного узла `u` (`ValidMacroNode u`, `u.word ≠ []`)
    числовой оператор `exactMacroStepPair` порождает в точности те же пары
    `(target.val, target.lastOp == some .blue)`, что и `macroChildren u`. -/
theorem exactMacroStepPair_eq_macroChildren (u : MacroNode)
    (hu : ValidMacroNode u) (hne_word : u.word ≠ []) :
    exactMacroStepPair u.val (u.lastOp == some .blue) =
      (macroChildren u).map (fun s => (s.target.val, s.target.lastOp == some .blue)) := by
  have hlt3 : u.val % 3 < 3 := Nat.mod_lt u.val (by decide)
  match hmod : u.val % 3 with
  | 0 => exact exactMacroStepPair_eq_mod0 u hu hne_word hmod
  | 1 => exact exactMacroStepPair_eq_mod1 u hu hne_word hmod
  | 2 => exact exactMacroStepPair_eq_mod2 u hu hne_word hmod
  | k + 3 => omega

-- theorem exactMacroStepPair_eq_macroChildren (u : MacroNode)
--     (hu : ValidMacroNode u) (hne_word : u.word ≠ []) :
--     exactMacroStepPair u.val (u.lastOp == some .blue) =
--       (macroChildren u).map (fun s => (s.target.val, s.target.lastOp == some .blue)) := by
--   have hemp : u.word.isEmpty = false := by
--     cases h : u.word with
--     | nil => exact absurd h hne_word
--     | cons _ _ => rfl
--   unfold exactMacroStepPair macroChildren rawIntegerChildren
--   simp only [hemp, Bool.false_eq_true, ↓reduceIte]
--   by_cases hdead : u.isDeadEnd = true
--   · obtain ⟨hmod0, hblue⟩ := hu.dead_iff.mp hdead
--     simp [hdead, hmod0, hblue]
--   · have hnd : u.isDeadEnd = false := by
--       cases hd : u.isDeadEnd <;> simp_all
--     simp only [hnd, Bool.false_eq_true, ↓reduceIte]
--     have hlt3 : u.val % 3 < 3 := Nat.mod_lt u.val (by decide)
--     match hmod : u.val % 3 with
--     | 0 =>
--         have hnot_blue : u.lastOp ≠ some .blue := by
--           intro hb
--           have hdead' := hu.dead_iff.mpr ⟨hmod, hb⟩
--           contradiction
--         simp [hnot_blue, bne]
--         split <;> simp
--     | 1 =>
--         cases hb : (u.lastOp == some .blue) <;> simp [hb, bne, macroStep_proj_eq]
--     | 2 =>
--         cases hb : (u.lastOp == some .blue) <;> simp [hb, bne, macroStep_proj_eq]
--     | k + 3 => omega


end CollatzRemake.p11__Graph8_MacroTree.f039t__ExactMemoryMatrix
