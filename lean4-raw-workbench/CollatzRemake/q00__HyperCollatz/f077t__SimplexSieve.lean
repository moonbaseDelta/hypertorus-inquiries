import CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge

/-!
# Адаптивная Факторизация Бесконечных Симплексов (`q00__HyperCollatz.f077t__SimplexSieve`)

Реализует тесселяцию пространства нечётных чисел $\mathbb{N}_{\text{odd}}$ непересекающимися
2-адическими симплексами (ультраметрическими шарами) $\Delta(y, d) = \{y + 2^d m \mid m \in \mathbb{N}\}$:
* `Simplex`: бесконечный арифметический конус с базой `y < 2^d` и глубиной `d`.
* `simplex_exact_bisection`: **Теорема точного расщепления симплекса** —
  каждое число $N \in \Delta(y, d)$ однозначно попадает либо в $\Delta(y, d+1)$ (бит `0`),
  либо в $\Delta(y + 2^d, d+1)$ (бит `1`).
* `runSimplexSieve`: адаптивный алгоритм вырезания сжимающих симплексов ($2^d > 3^{s(d, y)}$),
  вычисляющий точную долю вырезанного бесконечного пространства и строящий ASCII-карту ячеек.
-/

namespace CollatzRemake.q00__HyperCollatz.f077t__SimplexSieve

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge

/-- Бесконечный 2-адический симплекс $\Delta(y, d) = \{y + 2^d \cdot m \mid m \in \mathbb{N}\}$ -/
structure Simplex where
  y : Nat
  d : Nat
  deriving DecidableEq, Repr

/-- Принадлежность числа $N$ бесконечному симплексу $\Delta(y, d)$ -/
def Simplex.contains (S : Simplex) (N : Nat) : Prop :=
  ∃ m : Nat, N = S.y + (2 ^ S.d) * m

/-- **Теорема точного расщепления симплекса (`simplex_exact_bisection`):**
    Бесконечный симплекс $\Delta(y, d)$ распадается в дизъюнктное объединение двух
    дочерних симплексов глубины $d + 1$: $\Delta(y, d+1)$ и $\Delta(y + 2^d, d+1)$. -/
theorem simplex_exact_bisection (y d N : Nat) :
    (Simplex.mk y d).contains N ↔
      (Simplex.mk y (d + 1)).contains N ∨ (Simplex.mk (y + 2 ^ d) (d + 1)).contains N := by
  dsimp only [Simplex.contains]
  have hp : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  constructor
  · rintro ⟨m, rfl⟩
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
    · left
      refine ⟨m / 2, ?_⟩
      rw [hp, Nat.mul_assoc]
      have hm : 2 * (m / 2) = m := by omega
      rw [hm]
    · right
      refine ⟨m / 2, ?_⟩
      rw [hp, Nat.mul_assoc]
      have hm : 2 * (m / 2) + 1 = m := by omega
      have hlin : y + 2 ^ d + 2 ^ d * (2 * (m / 2)) = y + 2 ^ d * (2 * (m / 2) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hlin, hm]
  · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · refine ⟨2 * q, ?_⟩
      rw [hp, Nat.mul_assoc]
    · refine ⟨2 * q + 1, ?_⟩
      rw [hp, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      omega

/-- Считает число нечётных шагов $S_{\text{odd}}(d, y)$ для симплекса глубины $d$ -/
def simplexOddSteps (S : Simplex) : Nat :=
  (evalWindow S.d S.y).2

/-- Критерий схлопывания (вырезания) бесконечного симплекса: $2^d > 3^{s(d, y)}$ -/
def Simplex.isExcised (S : Simplex) : Bool :=
  (2 ^ S.d : Nat) > (3 ^ simplexOddSteps S : Nat)

/-- Статистика адаптивного сита симплексов до глубины `maxDepth` -/
structure SieveResult where
  maxDepth        : Nat
  excisedSimplices : Nat         -- сколько бесконечных симплексов вырезано
  openSimplices    : List Simplex -- оставшиеся невырезанные симплексы на границе maxDepth
  excisedMass      : Nat         -- вырезанная мера (в единицах 2^{-maxDepth})
  totalOddMass     : Nat         -- полная мера N_odd (2^{maxDepth - 1})
  deriving Repr

/-- Адаптивный обход дерева симплексов от корня $\Delta(1, 1)$ до глубины `maxDepth` -/
def runSimplexSieve (maxDepth : Nat) : SieveResult :=
  let rec go (fuel : Nat) (cur : Simplex) : Nat × List Simplex × Nat :=
    match fuel with
    | 0 =>
        if cur.isExcised then
          (1, [], 2 ^ (maxDepth - cur.d))
        else
          (0, [cur], 0)
    | f + 1 =>
        if cur.isExcised then
          (1, [], 2 ^ (maxDepth - cur.d))
        else if cur.d ≥ maxDepth then
          (0, [cur], 0)
        else
          let leftChild  : Simplex := { y := cur.y, d := cur.d + 1 }
          let rightChild : Simplex := { y := cur.y + (2 ^ cur.d), d := cur.d + 1 }
          let (e1, o1, m1) := go f leftChild
          let (e2, o2, m2) := go f rightChild
          (e1 + e2, o1 ++ o2, m1 + m2)
  let (excCnt, openList, excMass) := go (maxDepth + 2) { y := 1, d := 1 }
  {
    maxDepth := maxDepth
    excisedSimplices := excCnt
    openSimplices := openList
    excisedMass := excMass
    totalOddMass := 2 ^ (maxDepth - 1)
  }

private def insertUniquePair (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | x :: xs => if x == p then x :: xs else x :: insertUniquePair p xs

/-- Печать отчёта с учётом слияния ультраметрических шаров (факторизация границы) -/
def inspectSimplexSieve (maxDepth : Nat) : IO Unit := do
  let res := runSimplexSieve maxDepth
  let pct := if res.totalOddMass == 0 then 0 else (10000 * res.excisedMass) / res.totalOddMass
  let pctInt := pct / 100
  let pctFrac := pct % 100
  -- Группируем открытые симплексы по целевой сигнатуре (T^d(y) mod 256, s)
  let mut uniqueTargets : List (Nat × Nat) := []
  for s in res.openSimplices do
    let (c, oddCnt) := evalWindow s.d s.y
    uniqueTargets := insertUniquePair (c % 256, oddCnt) uniqueTargets
  let rawOpen := res.openSimplices.length
  let mergedOpen := uniqueTargets.length
  let compressionRatio := if mergedOpen == 0 then 0 else rawOpen / mergedOpen
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  IO.println s!" АДАПТИВНАЯ ФАКТОРИЗАЦИЯ БЕСКОНЕЧНЫХ СИМПЛЕКСОВ (горизонт D_max = {maxDepth} бит)"
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Вырезано бесконечных симплексов   : {res.excisedSimplices} ячеек"
  IO.println s!"  • Покрытая доля пространства N_odd  : {res.excisedMass} / {res.totalOddMass} ({pctInt}.{if pctFrac < 10 then s!"0{pctFrac}" else s!"{pctFrac}"}%)"
  IO.println s!"  • Сырых открытых симплексов на d={maxDepth}: {rawOpen} ячеек"
  IO.println s!"  • После 2-адического слияния целей  : {mergedOpen} уникальных состояний (сжатие в {compressionRatio}x!)"
  IO.println s!"  • Первые невырезанные «горячие» симплексы:"
  for s in res.openSimplices.take 6 do
    let (c, oddCnt) := evalWindow s.d s.y
    IO.println s!"      [!] Δ(y = {s.y}, d = {s.d}) ──▶ выход c ≡ {c % 256} (mod 256), рост 3^{oddCnt} > 2^{s.d}"

/-- 2D-карта ультраметрической тесселяции Вороного (16 × 32 = 512 нечётных секторов) -/
def renderVoronoiTessellation2D (maxDepth : Nat := 18) : IO Unit := do
  IO.println s!"\n=== 2D-КАРТА УЛЬТРАМЕТРИЧЕСКИХ ЯЧЕЕК ВОРОНОГО (16×32 = 512 секторов, D_max = {maxDepth}) ==="
  IO.println s!"  Ось X: младшие биты (y mod 64) | Ось Y: старшие биты (y / 64)"
  IO.println s!"  Легенда: '.' d=2 | ':' d≤5 | 'o' d≤10 | '#' d≤{maxDepth} | '!' ОТКРЫТЫЙ ХРЕБЕТ"
  for row in List.range 16 do
    let mut line := if row < 10 then s!"  0{row} │ " else s!"  {row} │ "
    for col in List.range 32 do
      let idx := row * 32 + col
      let y := 2 * idx + 1
      let rec findDepth (d fuel : Nat) : Nat :=
        match fuel with
        | 0 => 0
        | f + 1 =>
            if d > maxDepth then 0
            else if (Simplex.mk (y % (2 ^ d)) d).isExcised then d
            else findDepth (d + 1) f
      let dHit := findDepth 2 (maxDepth + 2)
      let ch :=
        if dHit == 0 then "! "
        else if dHit ≤ 2 then ". "
        else if dHit ≤ 5 then ": "
        else if dHit ≤ 10 then "o "
        else "# "
      line := line ++ ch
    IO.println line


/-- Зум внутрь активного столбца `yBase (mod 64)` (по умолчанию `yBase = 27`):
    1) Измеряет точный спектр символов `o / # / !` на полном 18-битном периоде `m ∈ [0 .. 4095]`;
    2) Строит 2D-карту второго этажа (16 × 32 секторов) на глубинах `d ∈ [19 .. 36]` бит! -/
def zoomColumnShaft (yBase : Nat := 27) : IO Unit := do
  let period := 4096 -- 2^(18 - 6)
  let mut cntO : Nat := 0
  let mut cntHash : Nat := 0
  let mut cntBang : Nat := 0
  let mut firstBangs : List Nat := []
  let rec findHit (n dMax d fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        if d > dMax then 0
        else if (Simplex.mk (n % (2 ^ d)) d).isExcised then d
        else findHit n dMax (d + 1) f
  for m in List.range period do
    let n := yBase + 64 * m
    let dHit := findHit n 18 6 20
    if dHit == 0 then
      cntBang := cntBang + 1
      if firstBangs.length < 8 then firstBangs := firstBangs ++ [m]
    else if dHit ≤ 10 then
      cntO := cntO + 1
    else
      cntHash := cntHash + 1
  IO.println s!"\n══════════════════════════════════════════════════════════════════════════"
  IO.println s!" ФРАКТАЛЬНЫЙ ЗУМ В АКТИВНЫЙ СТОЛБЕЦ y ≡ {yBase} (mod 64) (период 4096 строк)"
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Среднее сжатие 'o' (d ∈ [6..10])   : {cntO} / 4096 строк ({(100 * cntO) / period}%)"
  IO.println s!"  • Глубокие острова '#' (d ∈ [11..18]): {cntHash} / 4096 строк ({(100 * cntHash) / period}%)"
  IO.println s!"  • Открытые окна '!' (d > 18)         : {cntBang} / 4096 строк ({(100 * cntBang) / period}%)"
  IO.println s!"  • Первые открытые индексы строк m ('!'): {firstBangs}"

  -- 2D-карта второго этажа (16 × 32 = 512 секторов) внутри yBase = 27 + 2^18 * k
  let step2 := 2 ^ 18
  IO.println s!"\n=== 2D-КАРТА ВТОРОГО ЭТАЖА ВНУТРИ '!' (y = {yBase} + 2^18 · k, глубины d ∈ [19..36]) ==="
  IO.println s!"  Легенда 2-го этажа: '.' d≤20 | ':' d≤23 | 'o' d≤28 | '#' d≤36 | '!' ГЛУБИНА > 36"
  for row in List.range 16 do
    let mut line := if row < 10 then s!"  0{row} │ " else s!"  {row} │ "
    for col in List.range 32 do
      let k := row * 32 + col
      let n := yBase + step2 * k
      let dHit := findHit n 36 19 22
      let ch :=
        if dHit == 0 then "! "
        else if dHit ≤ 20 then ". "
        else if dHit ≤ 23 then ": "
        else if dHit ≤ 28 then "o "
        else "# "
      line := line ++ ch
    IO.println line

/-- Очищенная матрица ТОЛЬКО 8 активных столбцов (после вычёркивания 24 мёртвых столбцов mod 64):
    1) Выводит компактную 2D-таблицу (16 строк × 8 живых столбцов) без шума '.' и ':';
    2) Сравнивает полный 4096-строчный спектр 'o / # / !' для всех 8 активных столбцов! -/
def renderCompactActiveMatrix : IO Unit := do
  let activeCols : List Nat := [7, 27, 31, 39, 47, 55, 59, 63]
  let rec findHit (n dMax d fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        if d > dMax then 0
        else if (Simplex.mk (n % (2 ^ d)) d).isExcised then d
        else findHit n dMax (d + 1) f
  IO.println s!"\n══════════════════════════════════════════════════════════════════════════"
  IO.println s!" ОЧИЩЕННАЯ МАТРИЦА 8 АКТИВНЫХ СТОЛБЦОВ (24 мёртвых столбца mod 64 вычеркнуты)"
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  IO.println s!"  Строка │  7   27   31   39   47   55   59   63   (Легенда: 'o' d≤10 | '#' d≤18 | '!' d>18)"
  IO.println s!"  ───────┼────────────────────────────────────────"
  for row in List.range 16 do
    let mut line := if row < 10 then s!"    0{row}   │ " else s!"    {row}   │ "
    for yBase in activeCols do
      let n := yBase + 64 * row
      let dHit := findHit n 18 6 20
      let ch :=
        if dHit == 0 then " !   "
        else if dHit ≤ 10 then " o   "
        else " #   "
      line := line ++ ch
    IO.println line

  IO.println s!"\n=== СПЕКТР ВЫГОРАНИЯ ВСЕХ 8 АКТИВНЫХ СТОЛБЦОВ НА ПОЛНОМ ПЕРИОДЕ (4096 строк, d ≤ 18) ==="
  let period := 4096
  for yBase in activeCols do
    let mut cntO : Nat := 0
    let mut cntHash : Nat := 0
    let mut cntBang : Nat := 0
    for m in List.range period do
      let n := yBase + 64 * m
      let dHit := findHit n 18 6 20
      if dHit == 0 then cntBang := cntBang + 1
      else if dHit ≤ 10 then cntO := cntO + 1
      else cntHash := cntHash + 1
    let (_, s6) := evalWindow 6 yBase
    IO.println s!"  • Столбец y ≡ {if yBase < 10 then s!" {yBase}" else s!"{yBase}"} (mod 64) [рост 6-бит s={s6}]:  'o' = {cntO} ({(100*cntO)/period}%) | '#' = {cntHash} ({(100*cntHash)/period}%) | '!' = {cntBang} ({(100*cntBang)/period}%)"

/-- Решает сравнение `(c + 3^s * m) % 64 = target` для `m ∈ {0 .. 63}` -/
private def solveMult64 (c s target : Nat) : Nat :=
  let rec go (m fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        if (c + (3 ^ s) * m) % 64 == target % 64 then m
        else go (m + 1) f
  go 0 65

/-- Выпрямленная матрица активных столбцов (после смены координат m ↦ z = (c_y + 3^s m) mod 64)
    и ровный квадрат переходов 8 × 8 между 8 упрямыми классами вычетов! -/
def renderNormalizedSquare8x8 : IO Unit := do
  let activeCols : List Nat := [7, 27, 31, 39, 47, 55, 59, 63]
  let rec findHit (n dMax d fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        if d > dMax then 0
        else if (Simplex.mk (n % (2 ^ d)) d).isExcised then d
        else findHit n dMax (d + 1) f

  IO.println s!"\n══════════════════════════════════════════════════════════════════════════"
  IO.println s!" 1. ВЫПРЯМЛЕННАЯ МАТРИЦА 8 СТОЛБЦОВ (координата z = (c_y + 3^s · m) mod 64)"
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  IO.println s!"   z  │  7   27   31   39   47   55   59   63   (Обрати внимание: s=4 и s=5 идентичны!)"
  IO.println s!"  ────┼────────────────────────────────────────"
  for z in List.range 16 do
    let mut line := if z < 10 then s!"  0{z}  │ " else s!"  {z}  │ "
    for yBase in activeCols do
      let (c, s) := evalWindow 6 yBase
      let m := solveMult64 c s z
      let n := yBase + 64 * m
      let dHit := findHit n 18 6 20
      let ch :=
        if dHit == 0 then " !   "
        else if dHit ≤ 10 then " o   "
        else " #   "
      line := line ++ ch
    IO.println line

  IO.println s!"\n══════════════════════════════════════════════════════════════════════════"
  IO.println s!" 2. РОВНЫЙ КВАДРАТ ПЕРЕХОДОВ 8 × 8 (множитель склейки m: y_src ──(m)──▶ y_dst)"
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  IO.println s!"  src\\dst │   7    27    31    39    47    55    59    63"
  IO.println s!"  ────────┼───────────────────────────────────────────────"
  for ySrc in activeCols do
    let (cSrc, sSrc) := evalWindow 6 ySrc
    let srcLbl := if ySrc < 10 then s!"    {ySrc}   │ " else s!"   {ySrc}   │ "
    let mut line := srcLbl
    for yDst in activeCols do
      let m := solveMult64 cSrc sSrc yDst
      let cell := if m < 10 then s!"  0{m}  " else s!"  {m}  "
      line := line ++ cell
    IO.println line

/-- Форматирует нечётный вычет y ∈ {1..63} в разметке нижней половины [1..31] + зеркало с чертой сверху (ȳ = 64 - y) -/
private def fmtMirror64 (y : Nat) : String :=
  if y < 32 then
    if y < 10 then s!"  {y} " else s!" {y} "
  else
    let base := 64 - y
    if base < 10 then s!"  {base}̄" else s!" {base}̄"

/-- Визуализация в стиле таблиц классов вычетов с разметкой зеркальных/обратных элементов [1..31] ∪ [31̄..1̄]:
    1) Карта 16 зеркальных пар (y vs 64 - y) mod 64 — демонстрирует закон «не более одного живого в паре»;
    2) Квадрат переходов 8 × 8 в канонической зеркальной нотации [7, 27, 31, 25̄, 17̄, 9̄, 5̄, 1̄]! -/
def renderMirroredResidueTable : IO Unit := do
  let activeCols : List Nat := [7, 27, 31, 39, 47, 55, 59, 63]
  let isStubborn64 (y : Nat) : Bool := activeCols.contains (y % 64)

  IO.println s!"\n══════════════════════════════════════════════════════════════════════════"
  IO.println s!" 1. ЗЕРКАЛЬНАЯ РАЗМЕТКА ВЫЧЕТОВ mod 64: НИЖНЯЯ ПОЛОВИНА [1..31] vs ВЕРХНЯЯ [31̄..1̄]"
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  IO.println s!"  Нижний (y) │ Статус     ║ Зеркало (64-y) │ Статус     │ Примечание"
  IO.println s!"  ───────────┼────────────╫────────────────┼────────────┼──────────────────────"
  for i in List.range 16 do
    let yLo := 2 * i + 1
    let yHi := 64 - yLo
    let stLo := if isStubborn64 yLo then "ЖИВОЙ [!]" else "сжат  (.)"
    let stHi := if isStubborn64 yHi then "ЖИВОЙ [!]" else "сжат  (.)"
    let note :=
      if isStubborn64 yLo then s!"активен НИЗ ({fmtMirror64 yLo})"
      else if isStubborn64 yHi then s!"активен ВЕРХ ({fmtMirror64 yHi})"
      else "оба сжаты (мёртвая пара)"
    IO.println s!"     {fmtMirror64 yLo}    │ {stLo}  ║      {fmtMirror64 yHi}      │ {stHi}  │ {note}"

  IO.println s!"\n══════════════════════════════════════════════════════════════════════════"
  IO.println s!" 2. КВАДРАТ ПЕРЕХОДОВ 8 × 8 В ЗЕРКАЛЬНОЙ РАЗМЕТКЕ [ 7, 27, 31, 25̄, 17̄, 9̄, 5̄, 1̄ ]"
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  IO.println s!"  src\\dst │   7     27     31     25̄     17̄      9̄      5̄      1̄"
  IO.println s!"  ────────┼────────────────────────────────────────────────────────"
  for ySrc in activeCols do
    let (cSrc, sSrc) := evalWindow 6 ySrc
    let mut line := s!"   {fmtMirror64 ySrc}   │ "
    for yDst in activeCols do
      let m := solveMult64 cSrc sSrc yDst
      -- Показываем сам множитель m в той же зеркальной разметке (чётные — как числа, нечётные — как x или x̄)!
      let cell :=
        if m < 32 then
          if m < 10 then s!"  0{m}   " else s!"  {m}   "
        else
          let invM := 64 - m
          if invM < 10 then s!" -0{invM}   " else s!" -{invM}   "
      line := line ++ cell
    IO.println line


/-- Находит минимальное `m2 ∈ {0 .. 63}` такое, что число `Y = x + 64 * m_{x→y} + 4096 * m2`
    после 12 тактов Терраса остаётся в одном из 8 активных столбцов `A`, и возвращает этот столбец `z ∈ A`! -/
private def composeActivePair (activeCols : List Nat) (x y : Nat) : Nat :=
  let (cx, sx) := evalWindow 6 x
  let m1 := solveMult64 cx sx y
  let y12 := x + 64 * m1
  let (c12, s12) := evalWindow 12 y12
  let rec go (m2 fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        let z := (c12 + (3 ^ s12) * m2) % 64
        if activeCols.contains z then z
        else go (m2 + 1) f
  go 0 65

/-- 3. ЗАМКНУТАЯ ТАБЛИЦА КОМПОЗИЦИИ 8 × 8 НА МНОЖЕСТВЕ A = {7, 27, 31, 25̄, 17̄, 9̄, 5̄, 1̄}:
       и строки, и столбцы, и содержимое ВСЕХ 64 клеток таблицы принадлежат одному и тому же
       8-элементному множеству A! -/
def renderClosedCayleySquare8x8 : IO Unit := do
  let activeCols : List Nat := [7, 27, 31, 39, 47, 55, 59, 63]
  IO.println s!"\n══════════════════════════════════════════════════════════════════════════"
  IO.println s!" 3. ЗАМКНУТАЯ ТАБЛИЦА КОМПОЗИЦИИ (x ∘ y = z) НА МНОЖЕСТВЕ A (8 × 8)"
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  IO.println s!"   x \\ y  │   7     27     31     25̄     17̄      9̄      5̄      1̄"
  IO.println s!"  ────────┼────────────────────────────────────────────────────────"
  for x in activeCols do
    let mut line := s!"   {fmtMirror64 x}   │ "
    for y in activeCols do
      let z := composeActivePair activeCols x y
      line := line ++ s!"  {fmtMirror64 z} "
    IO.println line


/-- Универсальная зеркальная форматировка вычета y ∈ {1 .. 2^K - 1} относительно середины 2^{K-1} -/
private def fmtMirrorPow2 (K y : Nat) : String :=
  let half := 2 ^ (K - 1)
  if y < half then
    if y < 10 then s!"  {y} " else s!" {y} "
  else
    let base := (2 ^ K) - y
    if base < 10 then s!"  {base}̄" else s!" {base}̄"

private def solveMultPow2 (K c s target : Nat) : Nat :=
  let mod2 := 2 ^ K
  let tgt := target % mod2
  let rec go (m fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        if (c + (3 ^ s) * m) % mod2 == tgt then m
        else go (m + 1) f
  go 0 (mod2 + 1)

private def composeActivePairPow2 (K : Nat) (activeCols : List Nat) (x y : Nat) : Nat :=
  let mod2 := 2 ^ K
  let (cx, sx) := evalWindow K x
  let m1 := solveMultPow2 K cx sx y
  let y2K := x + mod2 * m1
  let (c2K, s2K) := evalWindow (2 * K) y2K
  let rec go (m2 fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        let z := (c2K + (3 ^ s2K) * m2) % mod2
        if activeCols.contains z then z
        else go (m2 + 1) f
  go 0 (mod2 + 1)

private def insertUniqueList (col : List Nat) : List (List Nat) → List (List Nat)
  | [] => [col]
  | c :: cs => if c == col then c :: cs else c :: insertUniqueList col cs

/-- Зонд эволюции замкнутых таблиц Кэли при росте базового параметра окна K = 2 .. 8:
    показывает размер таблицы M_K × M_K, ранг (число уникальных столбцов) и печатает сами таблицы для K = 4, 5 -/
def inspectCayleyEvolution : IO Unit := do
  IO.println s!"\n══════════════════════════════════════════════════════════════════════════"
  IO.println s!" ЭВОЛЮЦИЯ ТАБЛИЦ КЭЛИ УПРЯМЫХ ОСТАТКОВ ПРИ РОСТЕ ОКНА K = 2 .. 8"
  IO.println s!"══════════════════════════════════════════════════════════════════════════"
  for idx in List.range 7 do
    let K := idx + 2
    let totalOdd := 2 ^ (K - 1)
    let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
      (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
    let mK := activeCols.length
    -- Собираем все столбцы таблицы композиции M_K × M_K
    let colsData := activeCols.map fun y =>
      activeCols.map fun x => composeActivePairPow2 K activeCols x y
    let uniqueCols := colsData.foldl (fun acc col => insertUniqueList col acc) []
    let mirrorList := activeCols.map (fmtMirrorPow2 K)
    IO.println s!"  • Окно K = {K} (mod {2^K}): размер {mK} × {mK} | уникальных столбцов = {uniqueCols.length} | элементы: {mirrorList}"

  -- Детальная печать замкнутых таблиц для K = 4 и K = 5
  for K in [4, 5,6,7] do
    let totalOdd := 2 ^ (K - 1)
    let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
      (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
    IO.println s!"\n--- Замкнутая таблица композиции для K = {K} (mod {2^K}) ---"
    let mut hdr := "   x \\ y  │ "
    for y in activeCols do hdr := hdr ++ s!"  {fmtMirrorPow2 K y} "
    IO.println hdr
    for x in activeCols do
      let mut line := s!"   {fmtMirrorPow2 K x}   │ "
      for y in activeCols do
        let z := composeActivePairPow2 K activeCols x y
        line := line ++ s!"  {fmtMirrorPow2 K z} "
      IO.println line


def run : IO Unit := do
  -- inspectSimplexSieve 12
  -- inspectSimplexSieve 16
  -- inspectSimplexSieve 20
  --renderVoronoiTessellation2D 18
  --zoomColumnShaft 27
  --renderCompactActiveMatrix
  --renderMirroredResidueTable
  --renderNormalizedSquare8x8
  renderClosedCayleySquare8x8
  inspectCayleyEvolution

end CollatzRemake.q00__HyperCollatz.f077t__SimplexSieve
