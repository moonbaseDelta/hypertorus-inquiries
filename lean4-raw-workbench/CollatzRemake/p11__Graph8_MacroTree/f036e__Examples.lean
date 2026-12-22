import CollatzRemake.p11__Graph8_MacroTree.f034d__Defs
import CollatzRemake.p11__Graph8_MacroTree.f037d__Matrix
import CollatzRemake.p11__Graph8_MacroTree.f039t__ExactMemoryMatrix
import CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent

import CollatzRemake.p09__Graph6_Permutohedron.f028d__Defs
import CollatzRemake.p10__Graph7_ResonanceGroup.f031d__Defs

namespace CollatzRemake.p11__Graph8_MacroTree.f036e__Examples

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p11__Graph8_MacroTree

open CollatzRemake.p09__Graph6_Permutohedron
open CollatzRemake.p10__Graph7_ResonanceGroup

/-- Построение слоёв макро-дерева кристаллических фрагментов на глубину `maxMacroDepth` -/
def buildMacroLayers (maxMacroDepth : Nat) : List (List MacroNode) :=
  let rec go (rem : Nat) (curLayer : List MacroNode) (acc : List (List MacroNode)) : List (List MacroNode) :=
    match rem with
    | 0 => acc
    | r + 1 =>
        let nextLayer := curLayer.flatMap (fun u => (macroChildren u).map (·.target))
        go r nextLayer (acc ++ [nextLayer])
  go maxMacroDepth [rootMacroNode] [[rootMacroNode]]

/-- Печать наглядного среза макро-дерева первых 3 макро-этажей -/
def printMacroTreePreview : IO Unit := do
  IO.println "  Корень: 1 (w=[])"
  for s1 in macroChildren rootMacroNode do
    IO.println s!"    ├──({s1.fragment})──▶ {s1.target}"
    for s2 in macroChildren s1.target do
      IO.println s!"    │     ├──({s2.fragment})──▶ {s2.target}"
      for s3 in macroChildren s2.target do
        IO.println s!"    │     │     └──({s3.fragment})──▶ {s3.target}"


/-- Печать точной матрицы переходов `3 * M_h` и вычисление точного спектрального радиуса `λ_h` -/
def analyzeTransitionMatrix : IO Unit := do
  -- 1. Выводим явную 4×4 матрицу 3 * M_1 для горизонта h = 1!
  let (states1, mat1) := f037d__Matrix.buildScaledMatrix 1
  IO.println s!"Горизонт h = 1 (состояния: {states1}):"
  IO.println "  Точная целочисленная матрица 3 * M_1 (умножено на 3 для точных целых коэффициентов):"
  for (st, row) in states1.zip mat1 do
    IO.println s!"    {st}  ──▶  {row}"

  -- 2. Для горизонтов h = 1, 2, 3 вычисляем точное алгебраическое λ_h через Tr(M_h^k) / Tr(M_h^(k-1))
  for h in [1, 2, 3] do
    let (statesH, matH) := f037d__Matrix.buildScaledMatrix h
    -- Возводим (3 * M_h) в 10-ю и 11-ю степени в точных больших целых Nat!
    let mut mPow := matH
    for _ in List.range 9 do
      mPow := f037d__Matrix.matMul mPow matH
    let tr10 := f037d__Matrix.matTrace mPow
    let mPow11 := f037d__Matrix.matMul mPow matH
    let tr11 := f037d__Matrix.matTrace mPow11
    -- Так как matH = 3 * M_h, то λ_h = (tr11 / tr10) / 3 = tr11 / (3 * tr10)
    let num := tr11
    let den := 3 * tr10
    let intPart := num / den
    let fracPart := ((num % den) * 1000000) / den
    IO.println s!"Горизонт h = {h} (размер матрицы {statesH.length}×{statesH.length}): точная рациональная оценка λ_{h} = {num} / {den} ≈ {intPart}.{fracPart}"


/-- Точный символьный вывод характеристических многочленов χ_h(μ) = det(μI - 3 M_h)
    по алгоритму Фаддеева — Леверье для горизонтов h = 1 и h = 2 -/
def analyzeCharacteristicPolys : IO Unit := do
  for h in [1, 2] do
    let (statesH, matH) := f037d__Matrix.buildScaledMatrix h
    let fullPoly := f037d__Matrix.characteristicPolyFaddeev matH
    let (reducedPoly, zeroMult) := f037d__Matrix.stripZeroRoots fullPoly
    let (p, q) := f037d__Matrix.findEigenvalueBisection reducedPoly 24
    let intPart := p / q
    let fracPart := ((p % q) * 10000000) / q
    IO.println s!"Горизонт h = {h} (матрица {statesH.length}×{statesH.length}, нулевых корней μ^{zeroMult}):"
    IO.println s!"  • Ненулевой фактор (степень {reducedPoly.length - 1}): {f037d__Matrix.formatPolyMu reducedPoly} = 0  (где μ = 3·λ_{h})"
    IO.println s!"  • Точный корень из многочлена (24 шага бисекции): λ_{h} ≈ {intPart}.{fracPart}"

/-- Подсчёт вектора намотки `(cB, cR, cK0, cK1)` для слова `w` -/
def wordWindingTuple (w : List FreeOp) : Nat × Nat × Nat × Nat :=
  w.foldl (fun (cB, cR, cK0, cK1) op =>
    match op with
    | .blue   => (cB + 1, cR, cK0, cK1)
    | .red    => (cB, cR + 1, cK0, cK1)
    | .black0 => (cB, cR, cK0 + 1, cK1)
    | .black1 => (cB, cR, cK0, cK1 + 1)
  ) (0, 0, 0, 0)

/-- **Стыковка `Graph7` × `Graph8`:** анализ резонансных мультиплетов и перекрёстных мостов
    между стволами `[K1, K0, ...]` и `[K1, K1, ...]` на макро-этажах `M = 2..8`. -/
def analyzeMacroResonanceFusion (maxMacroDepth : Nat) : IO Unit := do
  let layers := buildMacroLayers maxMacroDepth
  for (layer, mIdx) in layers.zip (List.range layers.length) do
    if mIdx >= 2 then
      let mut groups : List ((Nat × Nat × Nat × Nat) × List MacroNode) := []
      for u in layer do
        let wv := wordWindingTuple u.word
        match groups.find? (fun (k, _) => k == wv) with
        | some (_, _) =>
            groups := groups.map fun (k, v) => if k == wv then (k, v ++ [u]) else (k, v)
        | none =>
            groups := groups ++ [(wv, [u])]
      let totalNodes := layer.length
      let uniqueClasses := groups.length
      let multGroups := groups.filter (fun (_, us) => us.length >= 2)
      let crossTrunkGroups := multGroups.filter fun (_, us) =>
        let hasK0 := us.any (fun u => u.word.take 2 == [.black1, .black0])
        let hasK1 := us.any (fun u => u.word.take 2 == [.black1, .black1])
        hasK0 && hasK1
      IO.println s!"Макро-этаж M={mIdx}: узлов={totalNodes} | резонансных классов={uniqueClasses} | мультиплетов={multGroups.length} (сшивают оба ствола K0↔K1: {crossTrunkGroups.length})"
      for (wv, us) in crossTrunkGroups.take 2 do
        let pairs := us.map fun u =>
          let stem := if u.word.take 2 == [.black1, .black0] then "ствол-13" else "ствол-21"
          s!"{u.val}({stem})"
        IO.println s!"    🌉 Резонансный мост в {wv}: {pairs}"

/-- Сортировка списка пар `(Nat × MacroNode)` по возрастанию числа `val` -/
def sortMacroNodes (xs : List MacroNode) : List MacroNode :=
  xs.foldl (fun acc u =>
    let rec ins (ys : List MacroNode) : List MacroNode :=
      match ys with
      | [] => [u]
      | y :: rest => if u.val <= y.val then u :: ys else y :: ins rest
    ins acc
  ) []

/-- **Анализ плотной упаковки (`analyzeDensePacking`):**
    Ищет на макро-этажах `M = 4..12` все случаи, когда внутри ОДНОГО резонансного класса
    (на одном векторе намотки!) появляются соседние нечётные числа с разницей `ΔN = 2` или `ΔN = 4`,
    и печатает сами слова `w1` и `w2`, чтобы увидеть вживую локальный резонансный сдвиг! -/
def analyzeDensePacking (maxMacroDepth : Nat) : IO Unit := do
  let layers := buildMacroLayers maxMacroDepth
  for (layer, mIdx) in layers.zip (List.range layers.length) do
    if mIdx >= 4 then
      let mut groups : List ((Nat × Nat × Nat × Nat) × List MacroNode) := []
      for u in layer do
        let wv := wordWindingTuple u.word
        match groups.find? (fun (k, _) => k == wv) with
        | some _ =>
            groups := groups.map fun (k, v) => if k == wv then (k, v ++ [u]) else (k, v)
        | none =>
            groups := groups ++ [(wv, [u])]
      let mut closePairs : List ((Nat × Nat × Nat × Nat) × MacroNode × MacroNode) := []
      for (wv, us) in groups do
        let sorted := sortMacroNodes us
        let rec scan (ys : List MacroNode) : List ((Nat × Nat × Nat × Nat) × MacroNode × MacroNode) :=
          match ys with
          | a :: b :: rest =>
              let diff := b.val - a.val
              let tail := scan (b :: rest)
              if diff == 2 || diff == 4 then (wv, a, b) :: tail else tail
          | _ => []
        closePairs := closePairs ++ scan sorted
      IO.println s!"Макро-этаж M={mIdx}: найдено сверхблизких резонансных пар (ΔN ∈ {[2, 4]}): {closePairs.length}"
      for (wv, a, b) in closePairs.take 3 do
        IO.println s!"    ⚡ ΔN = {b.val - a.val} в классе {wv}:  {a.val} ↔ {b.val}"
        IO.println s!"       w1 = {a.word}"
        IO.println s!"       w2 = {b.word}"

/-- Применение суффикса `suffix` к целому числу `n` с проверкой каноничности и целочисленности каждого шага -/
def evalSuffixOnInt (n : Nat) (suffix : List FreeOp) : Option Nat :=
  let rec go (cur : Nat) (prev : Option FreeOp) (rem : List FreeOp) : Option Nat :=
    match rem with
    | [] => some cur
    | op :: rest =>
        if prev == some .blue && op == .black1 then none
        else
          match op with
          | .black1 => go (4 * cur + 1) (some .black1) rest
          | .blue   => if cur % 3 == 2 then go ((2 * cur - 1) / 3) (some .blue) rest else none
          | .red    => if cur % 3 == 1 then go ((4 * cur - 1) / 3) (some .red) rest else none
          | .black0 => if cur % 3 == 2 then go ((8 * cur - 1) / 3) (some .black0) rest else none
  go n none suffix

/-- Генерация всех канонических суффиксов длины `len` -/
def genValidSuffixes (len : Nat) : List (List FreeOp) :=
  let ops := [FreeOp.blue, FreeOp.red, FreeOp.black0, FreeOp.black1]
  let rec go (rem : Nat) (prev : Option FreeOp) : List (List FreeOp) :=
    match rem with
    | 0 => [[]]
    | r + 1 =>
        ops.flatMap fun op =>
          if prev == some .blue && op == .black1 then []
          else (go r (some op)).map (fun tail => op :: tail)
  go len none

/-- **Перепись всех универсальных резонансных диполей длины `L ∈ [3..maxLen]`:**
    находит каждый суффикс-пару `(W1, W2)` с одинаковым составом и точный вычет `n % 3^m = r0`,
    при котором оба пути выживают для любого `n = 3^m * q + r0` и дают постоянный сдвиг `ΔN`! -/
def catalogUniversalDipoles (maxLen : Nat) : IO Unit := do
  for len in List.range (maxLen + 1) do
    if len >= 3 then
      let suffixes := genValidSuffixes len
      -- Группируем суффиксы по вектору намотки `(cB, cR, cK0, cK1)`
      let mut byWind : List ((Nat × Nat × Nat × Nat) × List (List FreeOp)) := []
      for w in suffixes do
        let wv := wordWindingTuple w
        match byWind.find? (fun (k, _) => k == wv) with
        | some _ => byWind := byWind.map fun (k, vs) => if k == wv then (k, vs ++ [w]) else (k, vs)
        | none   => byWind := byWind ++ [(wv, [w])]
      let mut found : List (Nat × Nat × Nat × List FreeOp × List FreeOp) := []
      for ((cB, cR, cK0, _), ws) in byWind do
        if ws.length >= 2 then
          let m := cB + cR + cK0 -- число делений на 3 определяет период 3^m!
          let mod3m := 3 ^ m
          for w1 in ws do
            for w2 in ws do
              if w1 != w2 then
                for r0 in List.range mod3m do
                  let testN := if r0 == 0 then mod3m else r0
                  match evalSuffixOnInt testN w1, evalSuffixOnInt testN w2 with
                  | some v1, some v2 =>
                      if v2 > v1 then
                        found := found ++ [(mod3m, r0, v2 - v1, w1, w2)]
                  | _, _ => pure ()
      IO.println s!"Длина суффикса L={len}: найдено универсальных диполей = {found.length}"
      for (mod3m, r0, delta, w1, w2) in found.take 12 do
        IO.println s!"  • При n ≡ {r0} (mod {mod3m})  ==>  ΔN = +{delta} :  {w1}  ↔  {w2}"

/-- Поиск максимальных непрерывных арифметических гребёнок (`N, N+2, N+4, ...`)
    на макро-этажах `M = 6..12`:
    1) внутри ОДНОГО резонансного класса (строгая монохроматическая цепочка диполей);
    2) по всему макро-этажу `M` в целом (полная гребёнка этажа). -/
def analyzeDipoleChains (maxMacroDepth : Nat) : IO Unit := do
  let layers := buildMacroLayers maxMacroDepth
  for (layer, mIdx) in layers.zip (List.range layers.length) do
    if mIdx >= 6 then
      -- 1. Цепочки внутри ОДНОГО резонансного класса (одинаковый вектор намотки)
      let mut groups : List ((Nat × Nat × Nat × Nat) × List MacroNode) := []
      for u in layer do
        let wv := wordWindingTuple u.word
        match groups.find? (fun (k, _) => k == wv) with
        | some _ => groups := groups.map fun (k, v) => if k == wv then (k, v ++ [u]) else (k, v)
        | none   => groups := groups ++ [(wv, [u])]
      let mut bestMonoChain : (Nat × Nat × Nat × Nat) × List MacroNode := ((0,0,0,0), [])
      for (wv, us) in groups do
        let sorted := sortMacroNodes us
        let rec extractChains (ys : List MacroNode) (cur : List MacroNode) (best : List MacroNode) : List MacroNode :=
          match ys with
          | [] => if cur.length > best.length then cur else best
          | u :: rest =>
              match cur.getLast? with
              | none => extractChains rest [u] best
              | some lastU =>
                  if u.val == lastU.val + 2 then
                    extractChains rest (cur ++ [u]) best
                  else
                    let newBest := if cur.length > best.length then cur else best
                    extractChains rest [u] newBest
        let topChain := extractChains sorted [] []
        if topChain.length > bestMonoChain.2.length then
          bestMonoChain := (wv, topChain)

      -- 2. Полные гребёнки по всему макро-этажу `mIdx`
      let allSorted := sortMacroNodes layer
      -- Удаляем дубликаты значений (если вдруг есть) и ищем самую длинную гребёнку N, N+2, ...
      let rec extractGlobal (ys : List MacroNode) (cur : List MacroNode) (best : List MacroNode) : List MacroNode :=
        match ys with
        | [] => if cur.length > best.length then cur else best
        | u :: rest =>
            match cur.getLast? with
            | none => extractGlobal rest [u] best
            | some lastU =>
                if u.val == lastU.val then extractGlobal rest cur best
                else if u.val == lastU.val + 2 then extractGlobal rest (cur ++ [u]) best
                else
                  let newBest := if cur.length > best.length then cur else best
                  extractGlobal rest [u] newBest
      let bestGlobal := extractGlobal allSorted [] []
      let monoVals := bestMonoChain.2.map (·.val)
      let globVals := bestGlobal.map (·.val)
      IO.println s!"Макро-этаж M={mIdx}: макс. цепочка внутри 1 класса = {monoVals.length} {monoVals} (класс {bestMonoChain.1}) | по всему этажу = {globVals.length} {globVals}"
      if monoVals.length >= 3 then
        for u in bestMonoChain.2 do
          IO.println s!"    🔗 {u.val}  <--  {u.word}"

/-- **Путь А:** Вывод точных $h$-шаговых матриц памяти $3^h T_h$ ($h = 1, 2, 3, 4$)
    и уточняющихся алгебраических показателей роста $\lambda^{(h)}$ без марковского усреднения -/
def analyzeExactMemoryMatrices : IO Unit := do
  for h in [1, 2, 3, 4] do
    let Ah := f039t__ExactMemoryMatrix.buildBlockMemoryMatrix h
    let poly := f037d__Matrix.characteristicPolyFaddeev Ah
    let (redPoly, zMult) := f037d__Matrix.stripZeroRoots poly
    let (num, den) := f039t__ExactMemoryMatrix.estimateBlockGrowth h
    -- Для наглядности печатаем многочлен от μ = (3·λ^(h))^h и значение (λ^(h))^h
    let intPart := num / den
    let fracPart := ((num % den) * 1000000) / den
    IO.println s!"Память h = {h} (модуль 3^{h+1} = {3^(h+1)}):"
    IO.println s!"  • Матрица 3^{h}·T_{h}: {Ah}"
    IO.println s!"  • Многочлен (степень {redPoly.length - 1}, нулей μ^{zMult}): {f037d__Matrix.formatPolyMu redPoly} = 0"
    IO.println s!"  • Значение (λ^({h}))^{h} ≈ {intPart}.{fracPart}"


/-- **Вариант 2:** Детерминированная реконструкция слова $1 \to N$ и цепочки макро-фрагментов
    для классических рекордных траекторий Коллатца (`27`, `871`, `6171`, `77031`) с проверкой
    `resolveWordToNat W == some N`! -/
def analyzeInverseDescent : IO Unit := do
  for n in [27, 871, 6171, 77031] do
    match f040t__InverseDescent.reconstructPathFromOne n with
    | none => IO.println s!"N = {n}: не удалось реконструировать путь"
    | some (word, frags) =>
        let resolved := resolveWordToNat word
        let wv := wordWindingTuple word
        IO.println s!"N = {n}:"
        IO.println s!"  • Сиракузских макро-шагов: {frags.length} | Длина слова L = {word.length} | Намотка = {wv}"
        IO.println s!"  • Проверка resolveWordToNat W = {resolved} (совпадение: {resolved == some n})"
        if n == 27 then
          IO.println s!"  • Полное слово для N = 27: {word}"

        let normWord := f040t__InverseDescent.compressToNormalWord word
        let normResolved := resolveWordToNat normWord
        let normWind := wordWindingTuple normWord
        let isNorm := f040t__InverseDescent.isNormalWord normWord
        IO.println s!"  • После сжатия [B,K1]↦K0: длина = {normWord.length}, намотка = {normWind}, L_norm = {isNorm}, значение = {normResolved}"


/-- Разбивает нормальное слово `w ∈ L_norm` на точные макро-шаги `p11__Graph8_MacroTree`
    (отслеживая текущее значение `cur` и склеивая вынужденные трубки `K1` при `3 ∣ cur`). -/
def traceMacroStepsOnWord (w : List FreeOp) : Option (List (Nat × List FreeOp)) :=
  let rec go (rem : List FreeOp) (cur : Nat) (acc : List (Nat × List FreeOp)) :
      Option (List (Nat × List FreeOp)) :=
    match rem with
    | [] => some acc.reverse
    | op :: rest =>
        let step1 :=
          match op with
          | .black1 => some (4 * cur + 1)
          | .blue   => if cur % 3 == 2 then some ((2 * cur - 1) / 3) else none
          | .red    => if cur % 3 == 1 then some ((4 * cur - 1) / 3) else none
          | .black0 => if cur % 3 == 2 then some ((8 * cur - 1) / 3) else none
        match step1 with
        | none => none
        | some v1 =>
            if v1 % 3 == 0 && op != .blue then
              match rest with
              | .black1 :: rest2 => go rest2 (4 * v1 + 1) ((4 * v1 + 1, [op, .black1]) :: acc)
              | _ => none
            else
              go rest v1 ((v1, [op]) :: acc)
  go w 1 []

/-- **Исследование структурных инвариантов обратного спуска:**
    1) Соотношение сиракузских шагов `S_odd`, 2-адического сдвига `K` и порога `K / S_odd > log₂ 3 ≈ 1.58496`;
    2) Сжатие `S_odd → M` при переходе к макро-этажам `p11__Graph8_MacroTree` за счёт проглатывания трубок `K1`;
    3) Статистика типов макро-фрагментов вдоль реальных траекторий `1 → N`. -/
def analyzeMacroDescentStructure : IO Unit := do
  for n in [27, 871, 6171, 77031, 837799] do
    match f040t__InverseDescent.reconstructPathFromOne n 50000 with
    | none => IO.println s!"N = {n}: превышен лимит шагов"
    | some (syrWord, frags) =>
        let normWord := f040t__InverseDescent.compressToNormalWord syrWord
        let (cB, (cR, (cK0, cK1))) := wordWindingTuple normWord
        let sOdd := cB + cR + cK0
        let kTwo := cB + 2 * cR + 3 * cK0 + 2 * cK1
        let ratioInt := (kTwo * 10000) / sOdd
        match traceMacroStepsOnWord normWord with
        | none => IO.println s!"N = {n}: ошибка трассировки макро-шагов"
        | some mSteps =>
            let pipesCount := (mSteps.filter (fun (_, f) => f.length == 2)).length
            let k1Count    := (mSteps.filter (fun (_, f) => f == [.black1])).length
            let bCount     := (mSteps.filter (fun (_, f) => f == [.blue])).length
            let rCount     := (mSteps.filter (fun (_, f) => f == [.red])).length
            let k0Count    := (mSteps.filter (fun (_, f) => f == [.black0])).length
            IO.println s!"N = {n} (сиракузских шагов = {frags.length}):"
            IO.println s!"  • Инварианты намотки: S_odd = {sOdd}, 2-сдвиг K = {kTwo}, K / S_odd = {ratioInt / 10000}.{ratioInt % 10000} (порог log₂3 ≈ 1.5849)"
            IO.println s!"  • Макро-этаж в Graph8: M = {mSteps.length} (сжато трубок [op, K1] = {pipesCount})"
            IO.println s!"  • Профиль макро-шагов: B={bCount}, R={rCount}, K0={k0Count}, свободных K1={k1Count}"


def run : IO Unit := do
  -- IO.println "=== 1. Срез макро-дерева кристаллических фрагментов (макро-глубина 0..3) ==="
  -- printMacroTreePreview

  -- IO.println "\n=== 2. Статистика роста и верификация узлов макро-дерева (глубина 0..6) ==="
  -- let layers := buildMacroLayers 6
  -- for (layer, idx) in layers.zip (List.range layers.length) do
  --   let deadCount := (layer.filter (·.isDeadEnd)).length
  --   let activeCount := layer.length - deadCount
  --   let allMatch := layer.all (fun u => resolveWordToNat u.word == some u.val)
  --   let nums := (layer.take 10).map (·.val)
  --   IO.println s!"Макро-этаж M={idx}: всего узлов={layer.length} (активных={activeCount}, тупиков={deadCount}) | 100% совпадение с L-системой: {allMatch}"
  --   IO.println s!"    Примеры чисел: {nums}"

  -- IO.println "\n=== 3. Конструктивная матрица переходов M_h и точный вывод λ_h (h = 1..3) ==="
  -- analyzeTransitionMatrix

  -- IO.println "\n=== 4. Точные характеристические многочлены χ_h(μ) по алгоритму Фаддеева — Леверье ==="
  -- analyzeCharacteristicPolys

  -- IO.println "\n=== 5. Стыковка Graph7 × Graph8: резонансные классы и мосты между стволами (M = 2..8) ==="
  -- analyzeMacroResonanceFusion 8

  -- IO.println "\n=== 6. Плотная упаковка: сверхблизкие резонансные пары (ΔN = 2, 4) внутри мультиплетов ==="
  -- analyzeDensePacking 5

  -- IO.println "\n=== 7. Полная перепись универсальных резонансных диполей длины L = 3..5 ==="
  -- catalogUniversalDipoles 5

  --IO.println "\n=== 8. Цепочки диполей: непрерывные гребёнки N, N+2, N+4, ... на макро-этажах (M = 6..12) ==="
  --analyzeDipoleChains 12

  IO.println "\n=== 9. Путь А: Точные h-шаговые матрицы памяти без усреднения (h = 1..4) ==="
  analyzeExactMemoryMatrices

  IO.println "\n=== 10. Вариант 2: Детерминированный обратный спуск N → 1 и реконструкция слова ==="
  analyzeInverseDescent

  IO.println "\n=== 11. Инварианты спуска и макро-профиль траекторий (включая N = 837799) ==="
  analyzeMacroDescentStructure

end CollatzRemake.p11__Graph8_MacroTree.f036e__Examples
