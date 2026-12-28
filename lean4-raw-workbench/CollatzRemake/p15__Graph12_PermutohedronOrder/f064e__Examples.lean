import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems
import CollatzRemake.p13__Graph10_MergeUltrametric.f046t__Defs
import CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent
import CollatzRemake.p15__Graph12_PermutohedronOrder.f059t__BlueFreePermutohedron

/-!
# Зонд-загадка на пермутоэдрах намотки (`p15__Graph12_PermutohedronOrder.f064e__Examples`)

Исследует геометрию и арифметику одного слоя постоянной намотки $\mathcal{P}(c_B, c_R, c_{K_0}, c_{K_1})$:
1. Генерирует все уникальные перестановки заданного вектора намотки;
2. Фильтрует слова нормального языка $\mathcal{L}_{\text{norm}}$ (без запрещённого `B · K1`)
   и вычисляет их точные образы в $\mathbb{N}_{\text{odd}}$ (отсекая 3-адические тупики);
3. Сортирует выжившие вершины пермутоэдра по величине числа $N = \pi(W)$ и выводит:
   - процент выживаемости пермутоэдра в $\mathbb{N}_{\text{odd}}$,
   - экстремальные слова $W_{\min}$ и $W_{\max}$ (и проверяет, выживают ли теоретические
     экстремумы мультимножества или попадают в тупик!),
   - наличие коллизий (совпадающих чисел $N$ на разных перестановках) и разности $\Delta N$
     между соседними по величине выжившими вершинами пермутоэдра.
-/

namespace CollatzRemake.p15__Graph12_PermutohedronOrder.f064e__Examples

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p15__Graph12_PermutohedronOrder

/-- Проверяет, принадлежит ли слово нормальному языку $\mathcal{L}_{\text{norm}}$
    (отсутствие запрещённого подслова `[.blue, .black1]`) -/
def isNormalWordBool : List FreeOp → Bool

  | [] | [_] => true
  | .blue :: .black1 :: _ => false
  | _ :: rest => isNormalWordBool rest

/-- Генерирует все уникальные перестановки мультимножества с заданными кратностями
    `(cB, cR, cK0, cK1)` -/
def genPermutohedron : Nat → Nat → Nat → Nat → List (List FreeOp)
  | 0, 0, 0, 0 => [[]]
  | cB, cR, cK0, cK1 =>
      let bPart := match cB with
        | 0 => []
        | c + 1 => (genPermutohedron c cR cK0 cK1).map (.blue :: ·)
      let rPart := match cR with
        | 0 => []
        | c + 1 => (genPermutohedron cB c cK0 cK1).map (.red :: ·)
      let k0Part := match cK0 with
        | 0 => []
        | c + 1 => (genPermutohedron cB cR c cK1).map (.black0 :: ·)
      let k1Part := match cK1 with
        | 0 => []
        | c + 1 => (genPermutohedron cB cR cK0 c).map (.black1 :: ·)
      bPart ++ rPart ++ k0Part ++ k1Part

/-- Точное рациональное значение $\pi_{\mathbb{Q}}(W) = (num, den)$ для любого слова $W$
    (даже если оно попадает в 3-адический тупик!), чтобы увидеть теоретические
    экстремумы всего пермутоэдра в $\mathbb{Q}$. -/
def evalRationalFromOne (W : List FreeOp) : Int × Nat :=
  W.foldl (fun (num, den) op =>
    match op with
    | .blue   => (2 * num - (den : Int), 3 * den)
    | .red    => (4 * num - (den : Int), 3 * den)
    | .black0 => (8 * num - (den : Int), 3 * den)
    | .black1 => (4 * num + (den : Int), den)
  ) (1, 1)

/-- Сортировка списка пар `(W, val)` по возрастанию `val : Int` -/
def sortByVal (xs : List (List FreeOp × Int)) : List (List FreeOp × Int) :=
  xs.mergeSort (fun a b => a.2 ≤ b.2)

/-- Детальный рентген одного пермутоэдра намотки `(cB, cR, cK0, cK1)` -/
def inspectPermutohedron (cB cR cK0 cK1 : Nat) : IO Unit := do
  let allWords := genPermutohedron cB cR cK0 cK1
  let normWords := allWords.filter isNormalWordBool
  -- Все рациональные образы (числители над общим знаменателем 3^S_odd)
  let allRat := allWords.map fun w => (w, (evalRationalFromOne w).1)
  let sortedRat := sortByVal allRat
  -- Выжившие натуральные числа (разрешившиеся в Nat)
  let survivors : List (List FreeOp × Int) := normWords.filterMap fun w =>
    match resolveWordToNat w with
    | some n => some (w, (n : Int))
    | none => none
  let sortedSurv := sortByVal survivors
  let uniqueVals := (sortedSurv.map (·.2)).eraseDups
  IO.println s!"\nПермутоэдр (cB={cB}, cR={cR}, cK0={cK0}, cK1={cK1}):"
  IO.println s!"  • Всего перестановок: {allWords.length} | в L_norm (без B·K1): {normWords.length} | выжило в Nat: {sortedSurv.length} (уникальных чисел: {uniqueVals.length})"
  if let (some (wMinQ, numMin), some (wMaxQ, numMax)) := (sortedRat.head?, sortedRat.getLast?) then
    let den := (evalRationalFromOne wMinQ).2
    let minInNat := (resolveWordToNat wMinQ).isSome
    let maxInNat := (resolveWordToNat wMaxQ).isSome
    IO.println s!"  • Теоретический Q-минимум: {numMin}/{den} на слове {wMinQ} (выжил в Nat: {minInNat})"
    IO.println s!"  • Теоретический Q-максимум: {numMax}/{den} на слове {wMaxQ} (выжил в Nat: {maxInNat})"
  IO.println "  • Выжившие натуральные вершины пермутоэдра (по возрастанию N):"
  for (w, n) in sortedSurv do
    IO.println s!"      N = {n}  ←  {w}"


/-- Подсчитывает вектор намотки `(cB, cR, cK0, cK1)` слова `w` -/
def windingVector (w : List FreeOp) : Nat × Nat × Nat × Nat :=
  w.foldl (fun (cB, cR, cK0, cK1) op =>
    match op with
    | .blue   => (cB + 1, cR, cK0, cK1)
    | .red    => (cB, cR + 1, cK0, cK1)
    | .black0 => (cB, cR, cK0 + 1, cK1)
    | .black1 => (cB, cR, cK0, cK1 + 1)
  ) (0, 0, 0, 0)

/-- Срезает ведущие красные буквы `R` (неподвижную точку `R(1) = 1`),
    оставляя чистое примитивное слово от корня `1` -/
def stripLeadingRed : List FreeOp → List FreeOp
  | .red :: rest => stripLeadingRed rest
  | w => w

/-- 2. Атлас примитивных намоток для нечётных чисел `3 .. 45`:
       ищет числа-близнецы (лежащие в одном и том же пермутоэдре намотки)
       и показывает позицию каждого числа относительно Q-максимума своего слоя -/
def inspectPrimitiveAtlas : IO Unit := do
  IO.println "\n2. Атлас примитивных намоток (N = 3 .. 45) и поиск близнецов в одном пермутоэдре:"
  let mut records : List (Nat × (Nat × Nat × Nat × Nat) × List FreeOp) := []
  for k in List.range 22 do
  --for k in List.range 250 do
    let n := 2 * k + 3
    match CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.reconstructPathFromOne n with
    | none => pure ()
    | some (syr, _) =>
        let wRaw := CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.compressToNormalWord syr
        let wPrim := stripLeadingRed wRaw
        let vec := windingVector wPrim
        records := records ++ [(n, vec, wPrim)]
        let (cB, cR, cK0, cK1) := vec
        -- Сравним с Q-максимумом этого же пермутоэдра: K1^cK1 · K0^cK0 · R^cR · B^cB
        let wMax := List.replicate cK1 .black1 ++ List.replicate cK0 .black0 ++
                    List.replicate cR .red ++ List.replicate cB .blue
        let (numN, den) := evalRationalFromOne wPrim
        let (numMax, _) := evalRationalFromOne wMax
        let gap := numMax - numN
        if n ≤ 31 then IO.println s!"  • N = {n} (mod3={n % 3}) | намотка (B={cB},R={cR},K0={cK0},K1={cK1}) | L={wPrim.length} | gap от Q-max = {gap}/{den} | W = {wPrim}"
  IO.println "\n  Поиск пар различных чисел N1 ≠ N2 внутри ОДНОГО пермутоэдра намотки:"
  for (n1, v1, w1) in records do
    for (n2, v2, w2) in records do
      if n1 < n2 && v1 == v2 then
        IO.println s!"  ★ БЛИЗНЕЦЫ В ОДНОМ ПЕРМУТОЭДРЕ {v1}: N1 = {n1} ({w1})  и  N2 = {n2} ({w2})"

/-- 3. Беспрепятственный пермутоэдр (`cB = 0`): все 20 перестановок слоя `(0, 1, 1, 3)`
       и их живое распределение в $\mathbb{N}_{\text{odd}}$ -/
def inspectBlueFreeLayer : IO Unit := do
  IO.println "\n3. Беспрепятственный пермутоэдр (cB=0, cR=1, cK0=1, cK1=3 — без синих тупиков):"
  let allWords := genPermutohedron 0 1 1 3
  let mut surv : List (List FreeOp × Int) := []
  for w in allWords do
    match resolveWordToNat w with
    | some n => surv := surv ++ [(w, (n : Int))]
    | none   => pure ()
  let sorted := sortByVal surv
  IO.println s!"  • Всего перестановок: {allWords.length} | выжило в Nat: {sorted.length}"
  for (w, n) in sorted do
    let primMark := if w.head? == some .red then " (непримитивное: ведёт R)" else " ★ ПРИМИТИВНОЕ"
    IO.println s!"      N = {n}  ←  {w}{primMark}"


/-- 4. Зонд потолка намотки (`Q-max`): как добавление букв `B` обрушивает потолок
       всего пермутоэдра ниже `1` (полная стерилизация слоя) -/
def inspectWindingCeiling : IO Unit := do
  IO.println "\n4. Зонд потолка намотки Q-max при росте числа синих букв cB:"
  IO.println "  • Серия А: фиксируем (cR=1, cK0=1, cK1=1), растим cB = 1 .. 8:"
  for cB in [1, 2, 3, 4, 5, 6, 7, 8] do
    let wMax := [.black1, .black0, .red] ++ List.replicate cB .blue
    let (num, den) := evalRationalFromOne wMax
    let status := if num < (den : Int) then "СТЕРИЛЕН (Q-max < 1: ни одно N ≥ 1 невозможно!)"
                  else s!"открыт (Q-max ≥ 1, целая часть = {num / (den : Int)})"
    IO.println s!"      cB = {cB}: Q-max = {num}/{den} → {status}"
  IO.println "  • Серия Б: срез вокруг слоя числа 27 — фиксируем (cR=12, cK0=4, cK1=4), растим cB = 24 .. 28:"
  for cB in [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] do
    let wMax := List.replicate 4 .black1 ++ List.replicate 4 .black0 ++
                List.replicate 12 .red ++ List.replicate cB .blue
    let (num, den) := evalRationalFromOne wMax
    let status := if num < (den : Int) then "СТЕРИЛЕН (Q-max < 1: весь слой пуст!)"
                  else s!"открыт (Q-max ≥ 1, целая часть = {num / (den : Int)})"
    IO.println s!"      cB = {cB}: Q-max = {num}/{den} → {status}"


/-- 5. Полный спектр одного крупного пермутоэдра: ищем все нечётные числа N ∈ [3 .. 2001],
       попадающие в слой числа 27 (B=24, R=12, K0=4, K1=4) или в его соседние слои
       (отличающиеся на ±1 по одной из координат намотки) -/
def inspectLayer27Spectrum : IO Unit := do
  IO.println "\n5. Спектр пермутоэдра числа 27 (24, 12, 4, 4) и его соседних пермутоэдров на N ∈ [3 .. 2001]:"
  let target := (24, 12, 4, 4)
  let mut exactHits : List (Nat × List FreeOp) := []
  let mut neighborHits : List (Nat × (Nat × Nat × Nat × Nat)) := []
  for k in List.range 1000 do
    let n := 2 * k + 3
    match CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.reconstructPathFromOne n with
    | none => pure ()
    | some (syr, _) =>
        let wPrim := stripLeadingRed (CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.compressToNormalWord syr)
        let vec := windingVector wPrim
        if vec == target then
          exactHits := exactHits ++ [(n, wPrim)]
        else
          let (b, r, k0, k1) := vec
          let dist := Int.natAbs ((b : Int) - 24) + Int.natAbs ((r : Int) - 12) +
                      Int.natAbs ((k0 : Int) - 4) + Int.natAbs ((k1 : Int) - 4)
          if dist == 1 then
            neighborHits := neighborHits ++ [(n, vec)]
  IO.println s!"  • Числа в ТОЧНОМ пермутоэдре (24, 12, 4, 4) (потолок Q-max ≈ 31.31): найдено {exactHits.length}"
  for (n, _) in exactHits do
    IO.println s!"      N = {n}"
  IO.println s!"  • Числа в СОСЕДНИХ пермутоэдрах (L1-расстояние = 1 от (24, 12, 4, 4)): найдено {neighborHits.length}"
  for (n, v) in neighborHits do
    IO.println s!"      N = {n}  ←  намотка {v}"


/-- 6. Индикатор глубины в пермутоэдре на N ∈ [3 .. 2001]:
       ищет слово с минимальным отношением N / Q-max (проценты)
       и показывает число уникальных пермутоэдров на 1000 нечётных чисел -/
def inspectCeilingEfficiency : IO Unit := do
  IO.println "\n6. Индикатор глубины в пермутоэдре на N ∈ [3 .. 2001]:"
  let mut minPct : Nat := 1000
  let mut minN : Nat := 0
  let mut minW : List FreeOp := []
  let mut minQMax : String := ""
  let mut uniqueVecs : List (Nat × Nat × Nat × Nat) := []
  for k in List.range 1000 do
    let n := 2 * k + 3
    match CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.reconstructPathFromOne n with
    | none => pure ()
    | some (syr, _) =>
        let wPrim := stripLeadingRed (CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.compressToNormalWord syr)
        let vec := windingVector wPrim
        if !uniqueVecs.contains vec then
          uniqueVecs := uniqueVecs ++ [vec]
        let (cB, cR, cK0, cK1) := vec
        let wMax := List.replicate cK1 .black1 ++ List.replicate cK0 .black0 ++
                    List.replicate cR .red ++ List.replicate cB .blue
        let (numMax, den) := evalRationalFromOne wMax
        if numMax > 0 then
          -- Процент в десятых долях: (1000 * n * den) / numMax
          let permille := ((1000 * (n : Int) * (den : Int)) / numMax).toNat
          if permille < minPct then
            minPct := permille
            minN := n
            minW := wPrim
            minQMax := s!"{numMax}/{den} (≈ {numMax / (den : Int)})"
  IO.println s!"  • Уникальных пермутоэдров на 1000 нечётных чисел: {uniqueVecs.length}"
  IO.println s!"  • Самое глубокое падение от потолка Q-max: N = {minN} ({minPct / 10}.{minPct % 10}% от Q-max ≈ {minQMax})"
  IO.println s!"  • Слово самого глубокого числа: {minW}"

/-- 7. Декомпозиция проекции на инвариантный масштаб M = 2^a / 3^b и аффинный сдвиг δ(W):
       показывает, как выжившие числа N колеблются вокруг остова 2^a / 3^b своего пермутоэдра -/
def inspectAffineBackbone : IO Unit := do
  IO.println "\n7. Декомпозиция N = M(намотка) + δ(W), где M = 2^a / 3^b — инвариант всего пермутоэдра:"
  for n in [7, 15, 27, 31, 41, 173, 177, 277, 301, 1987] do
    match CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.reconstructPathFromOne n with
    | none => pure ()
    | some (syr, _) =>
        let wPrim := stripLeadingRed (CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.compressToNormalWord syr)
        let (cB, cR, cK0, cK1) := windingVector wPrim
        let a := cB + 2 * cR + 3 * cK0 + 2 * cK1
        let b := cB + cR + cK0
        let numM : Int := (2 ^ a : Nat)
        let den : Int := (3 ^ b : Nat)
        let shiftNum : Int := (n : Int) * den - numM
        let signStr := if shiftNum ≥ 0 then "+" else "-"
        IO.println s!"  • N = {n} | (a={a}, b={b}) | M ≈ {numM / den} | сдвиг δ(W) = {signStr}{Int.natAbs shiftNum}/{den} (≈ {shiftNum / den})"

  let mut negCount : Nat := 0
  let mut _ : Int := 0
  let mut _ : Nat := 0
  for k in List.range 1000 do
    let n := 2 * k + 3
    match CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.reconstructPathFromOne n with
    | none => pure ()
    | some (syr, _) =>
        let wPrim := stripLeadingRed (CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.compressToNormalWord syr)
        let (cB, cR, cK0, cK1) := windingVector wPrim
        let a := cB + 2 * cR + 3 * cK0 + 2 * cK1
        let b := cB + cR + cK0
        let diff : Int := (n : Int) * ((3 ^ b : Nat) : Int) - ((2 ^ a : Nat) : Int)
        if diff ≤ 0 then
          negCount := negCount + 1
          if negCount ≤ 5 then
            IO.println s!"  ★ НАЙДЕН ОТРИЦАТЕЛЬНЫЙ СДВИГ: N = {n} (diff = {diff}, W = {wPrim})"
  IO.println s!"  • Итого чисел с отрицательным сдвигом δ(W) ≤ 0 на [3 .. 2001]: {negCount} из 1000"

/-- Число инверсий слова W относительно канонического Q-максимума (пар i < j с opRank W[i] < opRank W[j]) -/
def invToMax : List FreeOp → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => opRank x < opRank y)).length + invToMax xs

/-- Максимальное число инверсий в пермутоэдре (cB, cR, cK0, cK1) — достигается на Q-минимуме -/
def maxPermInv (cB cR cK0 cK1 : Nat) : Nat :=
  cB * (cR + cK0 + cK1) + cR * (cK0 + cK1) + cK0 * cK1

/-- 8. Инверсионная геометрия выживших слов: где именно между Q-максимумом (inv = 0)
       и Q-минимумом (inv = maxInv) сидят выжившие числа N ∈ [3 .. 2001] -/
def inspectInversionGeometry : IO Unit := do
  IO.println "\n8. Положение выживших слов на решётке инверсий пермутоэдра (0 = Q-max, maxInv = Q-min):"
  --for n in [7, 15, 27, 31, 41, 173, 177, 277, 301, 1987] do
  for m in List.range 40 do
    let n := m --+ 123
    match CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.reconstructPathFromOne n with
    | none => pure ()
    | some (syr, _) =>
        let wPrim := stripLeadingRed (CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.compressToNormalWord syr)
        let (cB, cR, cK0, cK1) := windingVector wPrim
        let inv := invToMax wPrim
        let mInv := maxPermInv cB cR cK0 cK1
        let pct := if mInv == 0 then 0 else (100 * inv) / mInv
        IO.println s!"  • N = {n} | намотка {(cB, cR, cK0, cK1)} | инверсий до Q-max: {inv} / {mInv} ({pct}% глубины решётки)"

/-- Максимальная длина серии одинаковых букв в слове W -/
def maxRunLen : List FreeOp → Nat
  | [] => 0
  | x :: xs =>
      let rec go (cur : FreeOp) (cnt best : Nat) : List FreeOp → Nat
        | [] => Nat.max cnt best
        | y :: ys =>
            if y == cur then go cur (cnt + 1) best ys
            else go y 1 (Nat.max cnt best) ys
      go x 1 1 xs

/-- 9. Обобщающий зонд на N ∈ [3 .. 5001] (2500 нечётных чисел):
       (а) проверяет гипотезу о полосе относительной глубины инверсий на длинных траекториях (L ≥ 20);
       (б) проверяет живые однобуквенные каскады B^k, R^k, K0^k, K1^k по формулам неподвижных точек -/
def inspectCascadeAndInversionBand : IO Unit := do
  IO.println "\n9. Обобщающий зонд на N ∈ [3 .. 5001] (2500 нечётных чисел):"
  let mut longCount : Nat := 0
  let mut minPct : Nat := 100
  let mut maxPct : Nat := 0
  let mut sumPct : Nat := 0
  let mut minN : Nat := 0
  let mut maxN : Nat := 0
  let mut longestRun : Nat := 0
  let mut longestRunN : Nat := 0
  let mut longestRunW : List FreeOp := []
  for k in List.range 8500 do
    let n := 2 * k + 3
    match CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.reconstructPathFromOne n with
    | none => pure ()
    | some (syr, _) =>
        let wPrim := stripLeadingRed (CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent.compressToNormalWord syr)
        let rLen := maxRunLen wPrim
        if rLen > longestRun then
          longestRun := rLen
          longestRunN := n
          longestRunW := wPrim
        if wPrim.length ≥ 20 then
          let (cB, cR, cK0, cK1) := windingVector wPrim
          let inv := invToMax wPrim
          let mInv := maxPermInv cB cR cK0 cK1
          if mInv > 0 then
            let pct := (100 * inv) / mInv
            longCount := longCount + 1
            sumPct := sumPct + pct
            if pct < minPct then
              minPct := pct
              minN := n
            if pct > maxPct then
              maxPct := pct
              maxN := n
  IO.println s!"  • Длинных траекторий (L ≥ 20) на [3 .. 5001]: {longCount} из 2500"
  IO.println s!"  • Полоса глубины инверсий (inv / maxInv) на L ≥ 20: от {minPct}% (N = {minN}) до {maxPct}% (N = {maxN}), среднее = {sumPct / longCount}%"
  IO.println s!"  • Самая длинная однобуквенная серия на [3 .. 5001]: {longestRun} букв подряд при N = {longestRunN}"
  IO.println s!"      слово N = {longestRunN}: {longestRunW}"


def run : IO Unit := do
  IO.println "\n=== 15. Уровень 12: Зонд-загадка на пермутоэдрах намотки ==="
  inspectPermutohedron 1 1 1 1
  inspectPermutohedron 2 1 1 1
  inspectPermutohedron 2 2 1 1

  inspectPrimitiveAtlas
  inspectBlueFreeLayer
  inspectWindingCeiling

  inspectLayer27Spectrum

  inspectCeilingEfficiency
  inspectAffineBackbone
  inspectInversionGeometry

  inspectCascadeAndInversionBand

end CollatzRemake.p15__Graph12_PermutohedronOrder.f064e__Examples
