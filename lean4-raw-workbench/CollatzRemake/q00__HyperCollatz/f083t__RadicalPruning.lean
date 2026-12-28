import CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
import CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout

/-!
# Отсечение Нильпотентных Слоёв и Конечность Операций на Ядре (`q00__HyperCollatz.f083t__RadicalPruning`)

Формально обосновывает вычёркивание нильпотентного радикала $\mathcal{N}_r(\Sigma_K^0)$ из таблиц
переходов и связывает конечность операций на оставшемся ненильпотентном ядре с `CycleBurnout`:
* `evalWord`: вычисление цепочки правых умножений $(\dots(x \circ w_1) \circ \dots \circ w_k)$ в магме.
* `evalWord_zero_left`: поглощающий ноль `0` обнуляет любое продолжение слова (`0 · W = 0`).
* `radical_pruning_theorem`: если элемент $x$ принадлежит нильпотентному радикалу уровня $r$,
  то для любого слова $W$ длины $\ge r$ выполняется `evalWord M x W = 0`.
* `nonzero_path_stays_in_core`: любая выжившая цепочка операций (`evalWord M x W ≠ 0`) обязана
  на каждом шаге оставаться внутри ненильпотентного ядра $\mathcal{C}_r = \Sigma_K^0 \setminus \mathcal{N}_r$.
* `extractNonNilpotentCore`: вырезает строки и столбцы радикала из магмы, сжимая таблицу
  (например, для $K=9$ с $93 \times 93$ до плотного ядра $44 \times 44$).
-/

namespace CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout

/-- Левоассоциативное вычисление слова `W = [w₁, w₂, ..., w_k]` от начального состояния `x` -/
def evalWord (M : FiniteZeroMagma) (x : Nat) : List Nat → Nat
  | [] => x
  | w :: ws => evalWord M (M.op x w) ws

/-- Поглощающий ноль `0` слева обнуляет любое продолжение слова `W` -/
theorem evalWord_zero_left (M : FiniteZeroMagma) : ∀ (W : List Nat),
    evalWord M 0 W = 0
  | [] => rfl
  | w :: ws => by
      dsimp only [evalWord, FiniteZeroMagma.op]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      exact evalWord_zero_left M ws

/-- Разбиение вычисления конкатенации двух слов `W₁ ++ W₂` -/
theorem evalWord_append (M : FiniteZeroMagma) : ∀ (x : Nat) (W1 W2 : List Nat),
    evalWord M x (W1 ++ W2) = evalWord M (evalWord M x W1) W2
  | _, [], _ => rfl
  | x, w :: ws, W2 => evalWord_append M (M.op x w) ws W2

/-- Предикат принадлежности символа `x` нильпотентному радикалу порядка `r`:
    любое слово `W` длины `r` переводит `x` в поглощающий ноль `0`. -/
def IsInNilpotentRadical (M : FiniteZeroMagma) (r x : Nat) : Prop :=
  ∀ W : List Nat, W.length = r → evalWord M x W = 0

/-- **Теорема 1 (Теорема отсечения нильпотентного радикала `radical_pruning_theorem`):**
    Если символ $x \in \mathcal{N}_r(M)$, то **любое** слово $W$ длины $\ge r$
    гарантированно обнуляется в Сток (`evalWord M x W = 0`). -/
theorem radical_pruning_theorem (M : FiniteZeroMagma) (r x : Nat)
    (hrad : IsInNilpotentRadical M r x) (W : List Nat) (hlen : W.length ≥ r) :
    evalWord M x W = 0 := by
  have hsplit : W = W.take r ++ W.drop r := (List.take_append_drop r W).symm
  have htakelen : (W.take r).length = r := List.length_take_of_le hlen
  rw [hsplit, evalWord_append, hrad (W.take r) htakelen, evalWord_zero_left]

/-- **Теорема 2 (Инвариантность ненильпотентного ядра `nonzero_path_stays_in_core`):**
    Если цепочка операций от $x$ по слову $W$ не обнулилась (`evalWord M x W ≠ 0`),
    то ни один префикс $W.\text{take } k$ не может завести траекторию в радикал $\mathcal{N}_r(M)$
    (при условии достаточной длины остатка `W.length - k ≥ r`).
    Следовательно, все строки и столбцы радикала можно вычеркнуть из таблицы навсегда! -/
theorem nonzero_path_stays_in_core (M : FiniteZeroMagma) (r x k : Nat) (W : List Nat)
    (hsurvive : evalWord M x W ≠ 0) (hrem : W.length - k ≥ r) :
    ¬ IsInNilpotentRadical M r (evalWord M x (W.take k)) := by
  intro hrad
  have hsplit : W = W.take k ++ W.drop k := (List.take_append_drop k W).symm
  have hdroplen : (W.drop k).length ≥ r := by
    rw [List.length_drop]; exact hrem
  apply hsurvive
  rw [hsplit, evalWord_append]
  exact radical_pruning_theorem M r (evalWord M x (W.take k)) hrad (W.drop k) hdroplen

/-- Строит сжатую фактор-магму на **ненильпотентном ядре** $\mathcal{C}_r = \Sigma_K^0 \setminus \mathcal{N}_r$:
    вычёркивает все строки и столбцы радикала порядка `r` и переиндексирует выжившие символы! -/
def extractNonNilpotentCore (M : FiniteZeroMagma) (r : Nat) : FiniteZeroMagma × List Nat :=
  let nilp := nilpotentAtStep M r
  let activeSyms := (List.range (M.size - 1)).map (· + 1)
  let coreSyms := activeSyms.filter (fun x => !nilp.contains x)
  let newSize := coreSyms.length + 1
  let mapToCore (oldIdx : Nat) : Nat :=
    match coreSyms.idxOf? oldIdx with
    | some i => i + 1
    | none => 0 -- попадание в радикал или в '0' теперь сразу становится поглощающим нулём ядра!
  let coreRows : Array (Array Nat) := (Array.range newSize).map fun i =>
    if i == 0 then Array.replicate newSize 0
    else
      let origX := coreSyms.getD (i - 1) 0
      (Array.range newSize).map fun j =>
        if j == 0 then 0
        else
          let origY := coreSyms.getD (j - 1) 0
          mapToCore (M.op origX origY)
  ({ size := newSize, table := coreRows }, coreSyms)

/-- Демонстрирует отсечение нильпотентных слоёв и печатает плотную матрицу выжившего ядра -/
def inspectCorePruning (K : Nat) (r : Nat := 2) : IO Unit := do
  let M := buildRealHyperMagma K
  let (coreM, _) := extractNonNilpotentCore M r
  let origDim := M.size - 1
  let coreDim := coreM.size - 1
  let origCells := origDim * origDim
  let coreCells := coreDim * coreDim
  let symName (i : Nat) : String :=
    if i == 0 then " 0 "
    else
      let ch := Char.ofNat ('A'.toNat + (i - 1) % 26)
      let suffix := if i ≤ 26 then " " else s!"{(i - 1) / 26}"
      s!" {ch}{suffix}"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ОТСЕЧЕНИЕ НИЛЬПОТЕНТНОГО РАДИКАЛА N_{r}(Σ_{K}^0) ──▶ ПЛОТНОЕ ЯДРО C_{r}"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Исходный алфавит Σ_{K}        : {origDim} символов ({origCells} клеток)"
  IO.println s!"  • Вычеркнуто в радикал N_{r}    : {origDim - coreDim} символов ({if origDim == 0 then 0 else (100 * (origDim - coreDim)) / origDim}%)"
  IO.println s!"  • Размер выжившего ядра C_{r}   : {coreDim} символов ({coreCells} клеток — сжатие матрицы в {if coreCells == 0 then 0 else origCells / coreCells}x!)"
  if coreM.size ≤ 15 then
    IO.println s!"  --- Сжатая матрица умножения ненильпотентного ядра ({coreDim} × {coreDim}) ---"
    let mut hdr := "  ∘ │ "
    for j in List.range coreM.size do hdr := hdr ++ symName j
    IO.println hdr
    IO.println s!"  ──┼─{String.ofList (List.replicate (coreM.size * 3) '─')}"
    for i in List.range coreM.size do
      let mut rowStr := s!" {symName i}│ "
      for j in List.range coreM.size do
        rowStr := rowStr ++ symName (coreM.op i j)
      IO.println rowStr
  -- Считаем плотность нулей (выбросов из ядра в радикал/Сток) внутри самого ядра
  let mut coreZeros : Nat := 0
  for i in (List.range coreDim).map (· + 1) do
    for j in (List.range coreDim).map (· + 1) do
      if coreM.op i j == 0 then coreZeros := coreZeros + 1
  IO.println s!"  • Выбросов из ядра обратно в радикал/Сток: {coreZeros} / {coreCells} ({if coreCells == 0 then 0 else (100 * coreZeros) / coreCells}%)"


/-- Итеративное вычёркивание нильпотентных слоёв до неподвижной точки (пока не исчезнут
    все аннуляторы 2-го, 3-го и последующих эшелонов) -/
def pruneRadicalFixpoint (M : FiniteZeroMagma) (r : Nat := 2) : FiniteZeroMagma × Nat :=
  let rec loop (fuel : Nat) (cur : FiniteZeroMagma) (rounds : Nat) : FiniteZeroMagma × Nat :=
    match fuel with
    | 0 => (cur, rounds)
    | f + 1 =>
        let (nextM, _) := extractNonNilpotentCore cur r
        if nextM.size == cur.size then (cur, rounds)
        else loop f nextM (rounds + 1)
  loop 20 M 0

/-- Выводит итог каскадного вычёркивания нильпотентных эшелонов до неподвижной точки -/
def inspectCascadeFixpoint (K : Nat) (r : Nat := 2) : IO Unit := do
  let M := buildRealHyperMagma K
  let (skel, rounds) := pruneRadicalFixpoint M r
  let origDim := M.size - 1
  let skelDim := skel.size - 1
  IO.println s!"  • Каскад K = {K} (глубина r={r}): {origDim} ──▶ {skelDim} символов предельного скелета (за {rounds} эшелонов)"


/-- Вычисляет для каждого символа `x ∈ {0 .. M.size - 1}` его точный **индекс нильпотентности** `Option Nat`:
    * `some 0` для поглощающего нуля `0`;
    * `some k` ($k \ge 1$) — минимальное число шагов $k$, за которое **любой** путь из `x` обнуляется в `0`;
    * `none` ($\infty$) — узел предельного ненильпотентного скелета (имеет бесконечные пути в $\Sigma_K$). -/
def computeNilpotencyIndices (M : FiniteZeroMagma) : Array (Option Nat) :=
  let init : Array (Option Nat) := (Array.range M.size).map fun i =>
    if i == 0 then some 0 else none
  let activeSyms := (List.range (M.size - 1)).map (· + 1)
  let rec iterate (fuel step : Nat) (cur : Array (Option Nat)) : Array (Option Nat) :=
    match fuel with
    | 0 => cur
    | f + 1 =>
        let (next, changed) := activeSyms.foldl (fun (arr, chg) x =>
          if (cur.getD x none).isSome then (arr, chg)
          else
            let allBounded := activeSyms.all fun y =>
              let z := M.op x y
              (cur.getD z none).isSome
            if allBounded then (arr.set! x (some step), true)
            else (arr, chg)) (cur, false)
        if !changed then next
        else iterate f (step + 1) next
  iterate (M.size + 2) 1 init


/-- Выводит полную карту **нильпотентной индексации** $\text{nilpIdx}(x)$ для магмы $(\Sigma_K^0, \circ)$:
    разбивает алфавит на эшелоны вымирания $k = 1, 2, 3, \dots$ и предельный скелет $\infty$ -/
def inspectNilpotencyIndexing (K : Nat) : IO Unit := do
  let M := buildRealHyperMagma K
  let indices := computeNilpotencyIndices M
  let maxFinite := indices.foldl (fun acc opt =>
    match opt with
    | some k => max acc k
    | none => acc) 0
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" НИЛЬПОТЕНТНАЯ ИНДЕКСАЦИЯ АЛФАВИТА Σ_{K}^0 (макс. конечный эшелон k_max = {maxFinite})"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  for k in (List.range maxFinite).map (· + 1) do
    let layer := ((List.range (M.size - 1)).map (· + 1)).filter fun x =>
      indices.getD x none == some k
    IO.println s!"  • Эшелон nilpIdx = {k} (гарантированный ноль за {k} шаг.): {layer.length} / {M.size - 1} символов"
  let infLayer := ((List.range (M.size - 1)).map (· + 1)).filter fun x =>
    (indices.getD x none).isNone
  IO.println s!"  • Предельный скелет nilpIdx = ∞ (удерживается циклами): {infLayer.length} / {M.size - 1} символов"


def run : IO Unit := do
  -- inspectCorePruning 4 2
  -- inspectCorePruning 5 2
  -- inspectCorePruning 6 2
  -- inspectCorePruning 8 2
  -- inspectCorePruning 9 2

  -- IO.println s!"\n=== ИТОГОВАЯ СВОДКА КАСКАДНОГО СХЛОПЫВАНИЯ ДО ПРЕДЕЛЬНОГО СКЕЛЕТА ==="
  -- for k in [4, 5, 6, 7, 8, 9, 10] do
  --   inspectCascadeFixpoint k 2


  for k in [4, 5, 6, 7, 8, 9, 10] do
    inspectNilpotencyIndexing k

end CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
