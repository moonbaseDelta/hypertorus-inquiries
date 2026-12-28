import CollatzRemake.q00__HyperCollatz.f080t__MatrixSemigroup

/-!
# Алгебра Табличных Переходов: Наслоение Идеалов, Конгруэнции и Нуллификаторы (`q00__HyperCollatz.f082t__MagmaIdeals`)

Переводит динамику Гиперколлатца в чистую конечную магму с поглощающим нулём $(\Sigma_K^0, \circ)$,
оторванную от конкретных числовых значений:
* `0` — поглощающий ноль (Сток $\mathcal{S}$: $0 \circ x = x \circ 0 = 0$).
* `1 .. M` — абстрактный алфавит упрямых состояний окна $K$.
* **Минимизация конгруэнций:** итеративная склейка эквивалентных строк и столбцов до минимального ядра.
* **Детектор идеалов:** поиск замкнутых поглощающих подмножеств $I \subseteq \Sigma_K^0$.
* **Синтез нуллификаторов:** поиск минимальных слов-аннуляторов $W$, обнуляющих упрямые состояния в `0`.
-/

namespace CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f080t__MatrixSemigroup

/-- Конечная магма с поглощающим нулём `0` на алфавите `{0, 1, ..., size - 1}` -/
structure FiniteZeroMagma where
  size  : Nat                 -- 0 = Сток (поглощающий ноль), 1..size-1 = активные символы
  table : Array (Array Nat)   -- table[x][y] = x ∘ y ∈ {0 .. size - 1}
  deriving Repr

/-- Безопасное умножение `x ∘ y` в магме -/
def FiniteZeroMagma.op (M : FiniteZeroMagma) (x y : Nat) : Nat :=
  if x == 0 || y == 0 then 0
  else (M.table.getD x #[]).getD y 0

/-- Строит магму $(\Sigma_K^0, \circ)$ для окна $K$:
    если композиция двух упрямых состояний $(x, y)$ на минимальном переходе $m_1$
    остаётся упрямой на $2K$ ($3^{s_1 + s_2} > 2^{2K}$), результат — индекс целевого символа $z \in \{1..M_K\}$;
    если же $2^{2K} > 3^{s_1 + s_2}$ (сжимающая над-плитка $2K$), результат — поглощающий ноль `0`! -/
def buildWindowMagma (K : Nat) : FiniteZeroMagma :=
  let mod2 := 2 ^ K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let idxOf (y : Nat) : Nat :=
    match activeCols.idxOf? y with
    | some i => i + 1
    | none => 0
  let mLen := activeCols.length
  let size := mLen + 1
  let rows : Array (Array Nat) := (Array.range size).map fun xIdx =>
    if xIdx == 0 then Array.replicate size 0
    else
      let x := activeCols.getD (xIdx - 1) 0
      (Array.range size).map fun yIdx =>
        if yIdx == 0 then 0
        else
          let y := activeCols.getD (yIdx - 1) 0
          let (cx, sx) := evalWindow K x
          -- 1) Находим множитель m1 < 2^K, склеивающий x -> y
          let rec findM (c s tgt m fuel : Nat) : Nat :=
            match fuel with
            | 0 => 0
            | f + 1 =>
                if (c + (3 ^ s) * m) % mod2 == tgt % mod2 then m
                else findM c s tgt (m + 1) f
          let m1 := findM cx sx y 0 (mod2 + 1)
          let y2K := x + mod2 * m1
          let (c2K, s2K) := evalWindow (2 * K) y2K
          -- 2) Находим минимальное упрямое продолжение m2 < 2^K на 3-м шаге
          let rec findNextActive (m2 fuel : Nat) : Option (Nat × Nat) :=
            match fuel with
            | 0 => none
            | f + 1 =>
                let z := (c2K + (3 ^ s2K) * m2) % mod2
                if activeCols.contains z then some (m2, z)
                else findNextActive (m2 + 1) f
          match findNextActive 0 (mod2 + 1) with
          | none => 0
          | some (m2, z) =>
              -- 3) Проверяем критерий 3-шагового сжатия (нуллификации): 2^{3K} > 3^{s3K}
              let y3K := y2K + (2 ^ (2 * K)) * m2
              let (_, s3K) := evalWindow (3 * K) y3K
              if (2 ^ (3 * K) : Nat) > (3 ^ s3K : Nat) then
                0 -- Схлопывание в поглощающий ноль (Сток 3-го порядка)!
              else
                idxOf z
  { size := size, table := rows }



/-- Проверяет, являются ли два символа `a` и `b` левыми близнецами (`∀ z, a ∘ z = b ∘ z`)
    и правыми близнецами (`∀ z, z ∘ a = z ∘ b`) -/
private def areCongruent (M : FiniteZeroMagma) (a b : Nat) : Bool :=
  (List.range M.size).all fun z =>
    M.op a z == M.op b z && M.op z a == M.op z b

/-- Подсчитывает число уникальных классов конгруэнции (неразличимых близнецов) в магме -/
def countQuotientClasses (M : FiniteZeroMagma) : Nat × List (List Nat) :=
  let elems := (List.range (M.size - 1)).map (· + 1)
  let rec group (fuel : Nat) (rem : List Nat) (acc : List (List Nat)) : List (List Nat) :=
    match fuel, rem with

    | 0, _ | _, [] => acc
    | f + 1, x :: xs =>
        let (same, rest) := xs.partition (areCongruent M x)
        group f rest (acc ++ [x :: same])
  let classes := group (elems.length + 1) elems []
  (classes.length, classes)

/-- Проверяет, является ли подмножество `S ⊆ {0 .. size-1}` двусторонним идеалом магмы -/
def isTwoSidedIdeal (M : FiniteZeroMagma) (S : List Nat) : Bool :=
  S.all fun a =>
    (List.range M.size).all fun x =>
      S.contains (M.op a x) && S.contains (M.op x a)

-- /-- Ищет минимальное слово-нуллификатор $W$ длины $\le 4$, переводящее символ `x` в `0` -/
-- def findNullifierWord (M : FiniteZeroMagma) (x : Nat) : Option (List Nat) :=
--   let syms := (List.range (M.size - 1)).map (· + 1)
--   if M.op x x == 0 then some [x]
--   else
--     match syms.find? (fun z1 => M.op x z1 == 0) with
--     | some z1 => some [z1]
--     | none =>
--         let pairs := syms.flatMap fun z1 => syms.map fun z2 => (z1, z2)
--         match pairs.find? (fun (z1, z2) => M.op (M.op x z1) z2 == 0) with
--         | some (z1, z2) => some [z1, z2]
--         | none => none


/-- Ищет минимальное слово-нуллификатор длины $\le 3$, обнуляющее символ `x` в `0` -/
def findNullifierWord (M : FiniteZeroMagma) (x : Nat) : Option (List Nat) :=
  let syms := (List.range (M.size - 1)).map (· + 1)
  match syms.find? (fun z1 => M.op x z1 == 0) with
  | some z1 => some [z1]
  | none =>
      let pairs := syms.flatMap fun z1 => syms.map fun z2 => (z1, z2)
      match pairs.find? (fun (z1, z2) => M.op (M.op x z1) z2 == 0) with
      | some (z1, z2) => some [z1, z2]
      | none =>
          let triples := pairs.flatMap fun (z1, z2) => syms.map fun z3 => (z1, z2, z3)
          match triples.find? (fun (z1, z2, z3) => M.op (M.op (M.op x z1) z2) z3 == 0) with
          | some (z1, z2, z3) => some [z1, z2, z3]
          | none => none

/-- Печатает абстрактную таблицу магмы $(\Sigma_K^0, \circ)$ в буквенном алфавите `0, A, B, C, ...`
    и проводит её алгебраическую диагностику (конгруэнции, идеалы, нуллификаторы) -/
def inspectMagmaStructure (K : Nat) : IO Unit := do
  let M := buildWindowMagma K
  let symName (i : Nat) : String :=
    if i == 0 then " 0 "
    else
      let ch := Char.ofNat ('A'.toNat + (i - 1) % 26)
      let suffix := if i ≤ 26 then " " else s!"{(i - 1) / 26}"
      s!" {ch}{suffix}"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" АБСТРАКТНАЯ МАГМА С НУЛЁМ (Σ_{K}^0, ∘): АЛФАВИТ ИЗ {M.size - 1} СИМВОЛОВ + НОЛЬ '0'"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  if M.size ≤ 17 then
    let mut hdr := "  ∘ │ "
    for j in List.range M.size do hdr := hdr ++ symName j
    IO.println hdr
    IO.println s!"  ──┼─{String.ofList (List.replicate (M.size * 3) '─')}"
    for i in List.range M.size do
      let mut rowStr := s!" {symName i}│ "
      for j in List.range M.size do
        rowStr := rowStr ++ symName (M.op i j)
      IO.println rowStr

  let (qCnt, classes) := countQuotientClasses M
  IO.println s!"  • Факторизация по конгруэнциям (склейка близнецов): {M.size - 1} символов ──▶ {qCnt} уникальных классов"
  for cls in classes do
    if cls.length > 1 then
      IO.println s!"      └─▶ Склеенный класс близнецов: {cls.map symName}"

  -- Подсчитываем плотность поглощающего нуля '0' в таблице и нуллификаторы
  let mut zeroCells : Nat := 0
  let totalNonZeroPairs := (M.size - 1) * (M.size - 1)
  for i in (List.range (M.size - 1)).map (· + 1) do
    for j in (List.range (M.size - 1)).map (· + 1) do
      if M.op i j == 0 then zeroCells := zeroCells + 1
  IO.println s!"  • Плотность нуллификации (клеток = 0 среди ненулевых пар): {zeroCells} / {totalNonZeroPairs}"

  let mut nullifiedCount : Nat := 0
  for i in (List.range (M.size - 1)).map (· + 1) do
    if (findNullifierWord M i).isSome then nullifiedCount := nullifiedCount + 1
  IO.println s!"  • Символов, имеющих прямой нуллификатор длины ≤ 2: {nullifiedCount} / {M.size - 1}"


/-- Строит РЕАЛЬНУЮ магму гиперграфа $(\Sigma_K^0, \circ)$ без искусственного обхода Стока:
    для активных плиток $x, y$ вычисляет $z = H_K(x + 2^K \cdot y) \bmod 2^K$.
    Если $z$ попадает в Сток ($2^K > 3^{s(z)}$), результат равен `0`; иначе — индекс $z$ в $\Sigma_K$. -/
def buildRealHyperMagma (K : Nat) : FiniteZeroMagma :=
  let mod2 := 2 ^ K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let idxOf (z : Nat) : Nat :=
    match activeCols.idxOf? z with
    | some i => i + 1
    | none => 0
  let mLen := activeCols.length
  let size := mLen + 1
  let rows : Array (Array Nat) := (Array.range size).map fun xIdx =>
    if xIdx == 0 then Array.replicate size 0
    else
      let x := activeCols.getD (xIdx - 1) 0
      (Array.range size).map fun yIdx =>
        if yIdx == 0 then 0
        else
          let y := activeCols.getD (yIdx - 1) 0
          -- Реальный гипершаг над составным 2K-битным числом N = x + 2^K * y
          let nxt := hyperStep K (x + mod2 * y)
          let z := nxt % mod2
          idxOf z
  { size := size, table := rows }

/-- Проверяет, являются ли два ненулевых символа левыми близнецами (`∀ z, a ∘ z = b ∘ z`) -/
private def sameLeftRow (M : FiniteZeroMagma) (a b : Nat) : Bool :=
  (List.range M.size).all fun z => M.op a z == M.op b z

/-- Проверяет, являются ли два ненулевых символа правыми близнецами (`∀ z, z ∘ a = z ∘ b`) -/
private def sameRightCol (M : FiniteZeroMagma) (a b : Nat) : Bool :=
  (List.range M.size).all fun z => M.op z a == M.op z b

/-- Разбивает ненулевые элементы `{1 .. size - 1}` на классы эквивалентности по предикату `eqRel` -/
private def partitionClasses (size : Nat) (eqRel : Nat → Nat → Bool) : List (List Nat) :=
  let elems := (List.range (size - 1)).map (· + 1)
  let rec go (fuel : Nat) (rem : List Nat) (acc : List (List Nat)) : List (List Nat) :=
    match fuel, rem with

    | 0, _ | _, [] => acc
    | f + 1, x :: xs =>
        let (same, rest) := xs.partition (eqRel x)
        go f rest (acc ++ [x :: same])
  go (elems.length + 1) elems []

/-- Один шаг фактор-редукции: склеивает тождественные строки (если `byRow = true`)
    или тождественные столбцы (`byRow = false`), проецируя таблицу на новый алфавит -/
def quotientStep (M : FiniteZeroMagma) (byRow : Bool) : FiniteZeroMagma × Nat :=
  if M.size ≤ 1 then (M, 0)
  else
    let rel := if byRow then sameLeftRow M else sameRightCol M
    let classes := partitionClasses M.size rel
    let newSize := classes.length + 1
    if newSize == M.size then
      (M, 0) -- Неподвижная точка достигнута
    else
      -- Отображение старого индекса -> новый индекс (0 -> 0, элемент класса k -> k + 1)
      let mapOldToNew (oldIdx : Nat) : Nat :=
        if oldIdx == 0 then 0
        else
          let rec findCls (cIdx : Nat) : List (List Nat) → Nat
            | [] => 0
            | cls :: rest => if cls.contains oldIdx then cIdx + 1 else findCls (cIdx + 1) rest
          findCls 0 classes
      let newRows : Array (Array Nat) := (Array.range newSize).map fun i =>
        if i == 0 then Array.replicate newSize 0
        else
          let repX := (classes.getD (i - 1) [0]).headD 0
          (Array.range newSize).map fun j =>
            if j == 0 then 0
            else
              let repY := (classes.getD (j - 1) [0]).headD 0
              mapOldToNew (M.op repX repY)
      ({ size := newSize, table := newRows }, M.size - newSize)

/-- Итеративная минимизация магмы до неподвижной точки (поочерёдное сжатие строк и столбцов) -/
def reduceMagmaFixpoint (M : FiniteZeroMagma) : FiniteZeroMagma × Nat :=
  let rec loop (fuel : Nat) (cur : FiniteZeroMagma) (rounds : Nat) : FiniteZeroMagma × Nat :=
    match fuel with
    | 0 => (cur, rounds)
    | f + 1 =>
        let (m1, d1) := quotientStep cur true
        let (m2, d2) := quotientStep m1 false
        if d1 + d2 == 0 then (m2, rounds)
        else loop f m2 (rounds + 1)
  loop 20 M 0


/-- Печатает реальную таблицу гиперграфа $(\Sigma_K^0, \circ)$, проводит итеративную склейку
    строк/столбцов и анализирует нуллификацию в Сток `0` -/
def inspectRealHyperMagma (K : Nat) : IO Unit := do
  let M := buildRealHyperMagma K
  let symName (i : Nat) : String :=
    if i == 0 then " 0 "
    else
      let ch := Char.ofNat ('A'.toNat + (i - 1) % 26)
      let suffix := if i ≤ 26 then " " else s!"{(i - 1) / 26}"
      s!" {ch}{suffix}"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" РЕАЛЬНАЯ МАГМА ГИПЕРГРАФА (Σ_{K}^0, ∘): H_{K}(x + 2^{K}·y) mod 2^{K} (0 = СТОК)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  if M.size ≤ 17 then
    let mut hdr := "  ∘ │ "
    for j in List.range M.size do hdr := hdr ++ symName j
    IO.println hdr
    IO.println s!"  ──┼─{String.ofList (List.replicate (M.size * 3) '─')}"
    for i in List.range M.size do
      let mut rowStr := s!" {symName i}│ "
      for j in List.range M.size do
        rowStr := rowStr ++ symName (M.op i j)
      IO.println rowStr

  let leftCls := partitionClasses M.size (sameLeftRow M)
  let rightCls := partitionClasses M.size (sameRightCol M)
  let (coreM, rounds) := reduceMagmaFixpoint M
  IO.println s!"  • Склейка строк (левая конгруэнция)   : {M.size - 1} ──▶ {leftCls.length} классов"
  IO.println s!"  • Склейка столбцов (правая конгруэнция): {M.size - 1} ──▶ {rightCls.length} классов"
  IO.println s!"  • Итеративная редукция до ядра         : {M.size - 1} ──▶ {coreM.size - 1} символов (за {rounds} раундов)"

  -- Плотность нуллификации (прямой сброс в Сток '0')
  let mut zeroCells : Nat := 0
  let totalPairs := (M.size - 1) * (M.size - 1)
  for i in (List.range (M.size - 1)).map (· + 1) do
    for j in (List.range (M.size - 1)).map (· + 1) do
      if M.op i j == 0 then zeroCells := zeroCells + 1
  IO.println s!"  • Плотность нуллификации (клеток = 0)  : {zeroCells} / {totalPairs} ({if totalPairs == 0 then 0 else (100 * zeroCells) / totalPairs}%)"

  -- Анализ нуллификаторов длины ≤ 3
  let mut null1 : Nat := 0
  let mut null2 : Nat := 0
  let mut null3 : Nat := 0
  for i in (List.range (M.size - 1)).map (· + 1) do
    match findNullifierWord M i with
    | some [_] => null1 := null1 + 1
    | some [_, _] => null2 := null2 + 1
    | some [_, _, _] => null3 := null3 + 1
    | _ => pure ()
  IO.println s!"  • Нуллификаторы в '0': длина 1 = {null1}, длина 2 = {null2}, длина 3 = {null3} (всего {null1 + null2 + null3} / {M.size - 1})"


private def insertUniqueNat (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: xs => if x == v then x :: xs else x :: insertUniqueNat v xs

private def mergeUniqueList (xs ys : List Nat) : List Nat :=
  ys.foldl (fun acc y => insertUniqueNat y acc) xs

/-- Вычисляет минимальный двусторонний идеал $\langle x \rangle \subseteq \Sigma_K^0$,
    порождённый элементом `x` (замкнутый относительно `a ∘ z` и `z ∘ a` для всех `z`) -/
def generatedTwoSidedIdeal (M : FiniteZeroMagma) (x : Nat) : List Nat :=
  let allElems := List.range M.size
  let rec closeStep (fuel : Nat) (cur : List Nat) : List Nat :=
    match fuel with
    | 0 => cur
    | f + 1 =>
        let expanded := cur.foldl (fun acc a =>
          allElems.foldl (fun acc2 z =>
            insertUniqueNat (M.op a z) (insertUniqueNat (M.op z a) acc2)) acc) cur
        if expanded.length == cur.length then cur
        else closeStep f expanded
  closeStep (M.size + 2) [0, x]

/-- Вычисляет множество «нильпотентных символов» уровня $r$:
    таких $x \in \{1 .. M.\text{size}-1\}$, для которых **ВСЕ** слова длины $r$
    вида $(\dots(x \circ z_1) \circ \dots \circ z_r)$ гарантированно обнуляются в `0`! -/
def nilpotentAtStep (M : FiniteZeroMagma) (r : Nat) : List Nat :=
  let activeSyms := (List.range (M.size - 1)).map (· + 1)
  let rec evalPaths (rem : Nat) (curStates : List Nat) : List Nat :=
    match rem with
    | 0 => curStates
    | f + 1 =>
        let nextStates := curStates.foldl (fun acc st =>
          if st == 0 then insertUniqueNat 0 acc
          else
            activeSyms.foldl (fun acc2 z => insertUniqueNat (M.op st z) acc2) acc) []
        evalPaths f nextStates
  activeSyms.filter fun x =>
    let reachable := evalPaths r [x]
    reachable == [0]

/-- Глубокий алгебраический анализ идеалов и нильпотентного радикала магмы $(\Sigma_K^0, \circ)$ -/
def inspectIdealsAndNilpotency (K : Nat) : IO Unit := do
  let M := buildRealHyperMagma K
  let symName (i : Nat) : String :=
    if i == 0 then "0"
    else
      let ch := Char.ofNat ('A'.toNat + (i - 1) % 26)
      let suffix := if i ≤ 26 then "" else s!"{(i - 1) / 26}"
      s!"{ch}{suffix}"
  IO.println s!"\n════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ИДЕАЛЫ И НИЛЬПОТЕНТНЫЙ РАДИКАЛ МАГМЫ (Σ_{K}^0, ∘) (алфавит {M.size - 1} символов)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  -- 1. Фильтруем левые аннуляторы (строки, полностью состоящие из '0')
  let activeSyms := (List.range (M.size - 1)).map (· + 1)
  let leftAnn := activeSyms.filter fun x =>
    activeSyms.all fun y => M.op x y == 0
  IO.println s!"  • Левые аннуляторы (1-шаговый сброс в '0'): {leftAnn.length} / {M.size - 1} символов ({leftAnn.map symName})"

  -- 2. Идеалы, порождённые символами (ищем собственные идеалы, строго меньшие всей магмы)
  let mut properIdeals : List (Nat × Nat) := []
  for x in activeSyms do
    let idl := generatedTwoSidedIdeal M x
    if idl.length < M.size then
      properIdeals := properIdeals ++ [(x, idl.length)]
  IO.println s!"  • Символов, порождающих СОБСТВЕННЫЙ идеал (< {M.size}): {properIdeals.length}"
  for (x, sz) in properIdeals.take 6 do
    IO.println s!"      └─▶ ⟨{symName x}⟩ имеет размер {sz} / {M.size}"

  -- 3. Башня нильпотентности по шагам r = 1 .. 4
  for r in [1, 2, 3, 4] do
    let nilp := nilpotentAtStep M r
    IO.println s!"  • Нильпотентный радикал шага r = {r}: {nilp.length} / {M.size - 1} символов ({nilp.map symName})"



def run : IO Unit := do
  -- inspectMagmaStructure 4
  -- inspectMagmaStructure 5
  -- inspectMagmaStructure 6
  -- inspectMagmaStructure 7


  -- inspectRealHyperMagma 4
  -- inspectRealHyperMagma 5
  -- inspectRealHyperMagma 6
  -- inspectRealHyperMagma 7

  inspectIdealsAndNilpotency 1
  inspectIdealsAndNilpotency 2
  inspectIdealsAndNilpotency 3
  inspectIdealsAndNilpotency 4
  inspectIdealsAndNilpotency 5
  inspectIdealsAndNilpotency 6
  inspectIdealsAndNilpotency 7
  inspectIdealsAndNilpotency 8
  inspectIdealsAndNilpotency 9

end CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
