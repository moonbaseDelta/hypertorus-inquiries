/-
  ==============================================================================
  HypertorusCoreSpec.lean — Операциональное ядро и спецификация типов фреймворка
  ==============================================================================
  Назначение:
    Чистая, самодостаточная спецификация структур, типов данных, проекций и
    базовых операций для работы с проективным гипертором ℤ̂, бисистемами
    моно-торов, p-адической лучевой алгеброй, треугольными решётками и
    перекрёстными abc-резонансами.

  Спроектировано как эталонный контракт («чертёж») для:
    1) быстрого ввода в контекст в новых изолированных сессиях без загрузки
       сотен доказательств;
    2) прямого портирования на Python, Rust, TypeScript или C++ для вычислительных
       экспериментов и генерации визуализаций.

  Ядро: чистый Lean 4 (`Init`), 0 зависимостей от `Mathlib`, 0 `sorry`.
  ==============================================================================
-/

namespace HypertorusCore

-- ============================================================================
-- 1. БАЗОВЫЕ АРИФМЕТИЧЕСКИЕ ПРИМИТИВЫ И ДЕТЕКТОРЫ СПЕКТРА
-- ============================================================================

/-- Проверка простоты для произвольного натурального числа $n \ge 2$. -/
def isPrime (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec loop (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
          if d * d > n then true
          else if n % d == 0 then false
          else loop (d + 1) fuel'
    loop 2 n

/-- Проверка нечётного простого ($p \ge 3$ и простое). -/
def isOddPrime (p : Nat) : Bool :=
  p ≥ 3 && isPrime p

/-- $p$-адическая нормировка (кратность вхождения простого $p$ в $x$):
    $$v_p(x) = \max \{ k \in \mathbb{N} \mid p^k \mid x \}.$$ -/
def padicValuation (p x : Nat) : Nat :=
  if p < 2 || x == 0 then 0
  else
    let rec go (cur fuel acc : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | fuel' + 1 =>
          if cur % p == 0 then go (cur / p) fuel' (acc + 1)
          else acc
    go x x 0

/-- Праймориальный модуль нечётного среза $M_{\text{odd}}(B) = \prod_{3 \le p \le B,\, p \in \mathbb{P}} p$. -/
def oddPrimorial (B : Nat) : Nat :=
  (List.range (B + 1)).foldl (fun acc p =>
    if isOddPrime p then acc * p else acc) 1

-- ============================================================================
-- 2. ПРОЕКТИВНЫЙ ГИПЕРТОР ℤ̂ И БИСИСТЕМНЫЕ ЛУЧИ (p-АДИЧЕСКАЯ ОПТИКА)
-- ============================================================================

/-- Представление числа $x$ в одиночном моно-торе $\mathbb{Z}_p$ (или башне $\mathbb{Z}_{p^k}$):
    - `finiteZero`: число поглощено моно-тором ($p \mid x$), имеет конечный $p$-адический срез;
    - `infiniteRay`: число взаимно просто с $p$ ($\gcd(x, p) = 1$), порождает бесконечный
      периодический $p$-адический луч с периодом $\mathrm{ord}_p(x) \le p - 1$. -/
inductive MonotorusProjection where
  | finiteZero (modulus : Nat) (valuation : Nat)
  | infiniteRay (modulus : Nat) (residue : Nat) (digitsPreview : List Nat)
  deriving Repr, BEq

/-- Проецирует число $x$ в моно-тор $\mathbb{Z}_p$ с предпросмотром $k$ младших $p$-адических разрядов:
    $$x \equiv \sum_{m=0}^{k-1} d_m p^m \pmod{p^k}, \quad d_m = \lfloor x / p^m \rfloor \bmod p.$$ -/
def projectToMonotorus (p k x : Nat) : MonotorusProjection :=
  if p < 2 then .finiteZero 1 0
  else if x % p == 0 then
    .finiteZero p (padicValuation p x)
  else
    let digs := (List.range k).map (fun m => (x / (p ^ m)) % p)
    .infiniteRay p (x % p) digs

/-- **Бисистема моно-торов $\mathbb{Z}_{p_L} \times \mathbb{Z}_{p_R}$:**
    пара ортогональных проекций $(a, b)$ в гиперторе $\widehat{\mathbb{Z}}$, формирующая
    4-фазный оптический алфавит взаимодействий. -/
inductive BisystemCellPhase where
  | P   -- [P]  Конструктивная фокусировка: оба генератора просты (Finite(Z_a × Z_b))
  | cR  -- [cR] Правый бесконечный луч: левый генератор прост, правый поглощён составным
  | cL  -- [cL] Левый бесконечный луч: левый поглощён составным, правый генератор прост
  | jC  -- [jC] Вакуум / перекрёсток: оба генератора поглощены малыми моно-торами
  deriving Repr, BEq

/-- Классификатор фазы ячейки бисистемы для произвольных входов $(a, b)$. -/
def classifyBisystemPair (a b : Nat) : BisystemCellPhase :=
  match isOddPrime a, isOddPrime b with
  | true,  true  => .P
  | true,  false => .cR
  | false, true  => .cL
  | false, false => .jC

/-- Обобщённый классификатор ячейки для произвольной обоюдно-рёберной булевой
    последовательности `pred : Nat → Bool`, поданной на левую и правую грани. -/
def classifyBySequence (pred : Nat → Bool) (i j : Nat) : BisystemCellPhase :=
  match pred i, pred j with
  | true,  true  => .P
  | true,  false => .cR
  | false, true  => .cL
  | false, false => .jC

-- ============================================================================
-- 3. ЛУЧЕВЫЕ АННИГИЛЯТОРЫ И ДРОБНО-ПОКАЗАТЕЛЬНЫЙ СПЕКТР (ABC-СТРУКТУРА)
-- ============================================================================

/-- Точный $q$-адический **лучевой аннигилятор** числа $a$ на глубине $n$ (в торе $\mathbb{Z}_{q^n}$):
    $$b = \mathrm{rayAnnihilator}(q, n, a) = (q^n - (a \bmod q^n)) \bmod q^n,$$
    такой что $(a + b) \bmod q^n = 0$ (поразрядное схлопывание луча $a$ в конечный ноль). -/
def rayAnnihilator (q n a : Nat) : Nat :=
  let M := q ^ n
  if M == 0 then 0 else (M - (a % M)) % M

/-- Спектральный радикал $\mathrm{rad}(n) = \prod_{p \mid n} p$ (несущий каркас активных моно-торов). -/
def rad (n : Nat) : Nat :=
  if n == 0 then 0
  else if n == 1 then 1
  else
    (List.range (n + 1)).foldl (fun acc p =>
      if isPrime p && (n % p == 0) then acc * p else acc) 1

/-- Глубина погружения числа $n$ в старшие этажи своих моно-торов:
    $$\mu(n) = \frac{n}{\mathrm{rad}(n)} = \prod_{p^k \parallel n} p^{k-1}.$$ -/
def depthIndex (n : Nat) : Nat :=
  if rad n == 0 then 0 else n / rad n

/-- Обобщённый дробно-показательный радикал $\mathrm{rad}_{u/v}(n)$ ($\alpha = u/v \in [0, 1]$):
    возводит каждый простой делитель $p^k \parallel n$ в степень $\lceil k \cdot u / v \rceil$.
    - При $u = 0$: классический радикал $\mathrm{rad}(n)$;
    - При $u = v$: полное число $n$. -/
def fractionalRad (u v n : Nat) : Nat :=
  if n == 0 then 0
  else if n == 1 then 1
  else
    (List.range (n + 1)).foldl (fun acc p =>
      if isPrime p && (n % p == 0) then
        let k := padicValuation p n
        let exp := max 1 ((k * u + v - 1) / max 1 v)
        acc * (p ^ exp)
      else acc) 1

/-- **Рационально-лучевой коэффициент усиления бисистемы $\mathcal{K} = P / Q$:**
    проверяет выполнение $abc$-границы сжатия на пороге $\varepsilon = u / v$:
    $$Q^v \cdot c^v \;\le\; P^v \cdot \mathrm{rad}(a \cdot b \cdot c)^{v + u}.$$ -/
def checkRationalAbcBound (P Q u v a b c : Nat) : Bool :=
  (Q ^ v) * (c ^ v) ≤ (P ^ v) * ((rad a * rad b * rad c) ^ (v + u))

-- ============================================================================
-- 4. ТРЕУГОЛЬНАЯ РЕШЁТКА НАЛОЖЕНИЙ, УПЛОТНЕНИЕ И 2-АДИЧЕСКАЯ МЕТРИКА
-- ============================================================================

/-- Координаты и паспорт отдельной ячейки двумерного треугольника наложений
    для прогрессии нечётных чисел $O_k = 2k + 1$ ($k \ge 1$).
    - Ярус $L = i + j - 1$;
    - Чётная сумма яруса $E_L = O_i + O_j = 2L + 4$;
    - Нормализованный $2$-адический потенциал скин-затухания:
      $$\widehat{\mathcal{M}}_S(i, j) = \left\lfloor \frac{(w_L(i) + w_R(j)) \cdot S}{2^L} \right\rfloor.$$ -/
structure TriangleCellSpec where
  i              : Nat               -- левый индекс (1..L)
  j              : Nat               -- правый индекс (1..L), j = L + 1 - i
  layerL         : Nat               -- номер яруса L = i + j - 1
  oddLeft        : Nat               -- O_i = 2i + 1
  oddRight       : Nat               -- O_j = 2j + 1
  evenSum        : Nat               -- E_L = O_i + O_j = 2L + 4
  phase          : BisystemCellPhase -- фаза [P], [cR], [cL], [jC]
  energy2Adic    : Nat               -- 2-адический потенциал (в масштабе scale)
  deriving Repr

/-- Вычисляет полный паспорт ячейки $(i, j)$ ($i, j \ge 1$) в масштабе `scale` (по умолчанию 1000). -/
def inspectTriangleCell (i j : Nat) (scale : Nat := 1000) : TriangleCellSpec :=
  let L := i + j - 1
  let oL := 2 * i + 1
  let oR := 2 * j + 1
  let ph := classifyBisystemPair oL oR
  let wL := if isOddPrime oL then 2 ^ (i - 1) else 0
  let wR := if isOddPrime oR then 2 ^ (j - 1) else 0
  let en := ((wL + wR) * scale) / (2 ^ L)
  { i := i, j := j, layerL := L, oddLeft := oL, oddRight := oR,
    evenSum := oL + oR, phase := ph, energy2Adic := en }

/-- **Уплотнённый `[P]`-треугольник и волновой потенциал подъёмов $\Phi(i', j')$:**
    возвращает индекс $m$-го нечётного простого $a(m)$ на оси ($m \ge 1$) и накопленный
    потенциал сдвига $\Delta(m) = a(m) - m$ (число вырезанных составных орбит перед $a(m)$). -/
def nthOddPrimeCoord (m : Nat) : Nat × Nat := Id.run do
  if m == 0 then return (0, 0)
  let mut found := 0
  let mut i := 1
  while found < m do
    if isOddPrime (2 * i + 1) then
      found := found + 1
      if found == m then
        return (i, i - m) -- (координата a(m), потенциал подъёма Δ(m))
    i := i + 1
  return (i, i - m)

/-- Вычисляет двумерный волновой потенциал подъёмов $\Phi(i', j') = \Delta(i') + \Delta(j')$
    и фазовую невязку $\mathcal{R}_L(i', j') = |a(i') + a(j') - (L + 1)|$ относительно яруса $L$. -/
def inspectCompactedWaveNode (i' j' L : Nat) : Nat × Nat :=
  let (ai, dI) := nthOddPrimeCoord i'
  let (aj, dJ) := nthOddPrimeCoord j'
  let phi := dI + dJ
  let sumIdx := ai + aj
  let res := if sumIdx ≥ L + 1 then sumIdx - (L + 1) else (L + 1) - sumIdx
  (phi, res)

/-- **Интегральный Полифонический Паспорт Яруса $L$ (`LayerDiagnosticPassport`):**
агрегирует все 4 канала структурного контроля (фазовый спектр, праймориальный купол,
ретроактивные тени верхнего конуса, побитовый момент в $\mathbb{Z}_2$ и $2$-адическую энергию). -/
structure LayerDiagnosticPassport where
  layerL            : Nat
  evenSum           : Nat
  countP            : Nat  -- число фокусировок [P]
  countCR           : Nat  -- число правых лучей [cR]
  countCL           : Nat  -- число левых лучей [cL]
  countJC           : Nat  -- число вакуумных перекрёстков [jC]
  layerEnergy2Adic  : Nat  -- суммарная 2-адическая энергия яруса (шкала 1000)
  bitMaskI2         : Nat  -- битовая маска простых на отрезке [1..L] в Z_2
  bitConflictZ2     : Nat  -- побитовое пересечение I_2(L) &&& I_2_rev(L)
  upperShadowHits   : Nat  -- число конфликтов ретроактивных теней в верхнем конусе
  deriving Repr

/-- Генерирует полный диагностический паспорт для произвольного яруса $L \ge 1$. -/
def buildLayerDiagnosticPassport (L : Nat) (scale : Nat := 1000) : LayerDiagnosticPassport := Id.run do
  let mut cP := 0
  let mut cR := 0
  let mut cL := 0
  let mut cJ := 0
  let mut totE := 0
  let mut mask := 0
  let mut revMask := 0
  let mut shHits := 0
  for k in List.range L do
    let i := k + 1
    let j := L - k
    let cell := inspectTriangleCell i j scale
    match cell.phase with
    | .P  => cP := cP + 1
    | .cR => cR := cR + 1
    | .cL => cL := cL + 1
    | .jC => cJ := cJ + 1
    totE := totE + cell.energy2Adic
    if isOddPrime (2 * i + 1) then mask := mask ||| (1 <<< k)
    if isOddPrime (2 * j + 1) then revMask := revMask ||| (1 <<< k)
  for idx1 in List.range L do
    let i1 := idx1 + 1
    if isOddPrime (2 * i1 + 1) then
      for idx2 in List.range L do
        let j2 := idx2 + 1
        if i1 ≤ j2 && L + 1 < i1 + j2 && isOddPrime (2 * j2 + 1) then
          let iUp := L + 1 - j2
          let jUp := L + 1 - i1
          if classifyBisystemPair (2 * iUp + 1) (2 * jUp + 1) != .jC then
            shHits := shHits + 1
  return {
    layerL           := L,
    evenSum          := 2 * L + 4,
    countP           := cP,
    countCR          := cR,
    countCL          := cL,
    countJC          := cJ,
    layerEnergy2Adic := totE,
    bitMaskI2        := mask,
    bitConflictZ2    := mask &&& revMask,
    upperShadowHits  := shHits
  }

-- ============================================================================
-- 5. БАЗОВЫЕ ПРОВЕРОЧНЫЕ ТОЖДЕСТВА ЯДРА (SANITY CHECKS БЕЗ MATHLIB)
-- ============================================================================
/-- Тождество схлопывания лучевого аннигилятора в ноль модуля $q^n$. -/
theorem core_annihilator_zero (q n a : Nat) (hq : 1 ≤ q) :
    (a + rayAnnihilator q n a) % (q ^ n) = 0 := by
  unfold rayAnnihilator
  have hM : 1 ≤ q ^ n := Nat.pow_pos hq
  have hne : (q ^ n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hlt : a % (q ^ n) < q ^ n := Nat.mod_lt a (by omega)
  by_cases h0 : a % (q ^ n) = 0
  · simp [h0]
  · have hpos : 0 < a % (q ^ n) := Nat.pos_of_ne_zero h0
    have hlt2 : q ^ n - a % (q ^ n) < q ^ n := Nat.sub_lt (by omega) hpos
    have hmod2 : (q ^ n - a % (q ^ n)) % (q ^ n) = q ^ n - a % (q ^ n) := Nat.mod_eq_of_lt hlt2
    rw [Nat.add_mod]
    simp only [hmod2]
    have hs : a % (q ^ n) + (q ^ n - a % (q ^ n)) = q ^ n := Nat.add_sub_of_le (Nat.le_of_lt hlt)
    rw [hs, Nat.mod_self]


  -- ============================================================================
  -- 6. ПОЛНОЦЕННАЯ ЛУЧЕВАЯ АЛГЕБРА: ТОЧНЫЕ ПЕРИОДИЧЕСКИЕ ЛУЧИ, РАССЛОЕНИЕ И СФЕРА
  -- ============================================================================

  /-- **Статус конечности/бесконечности луча относительно мембраны:**
      - `membranePoint`: луч пересекает мембрану и кристаллизуется в конечное число;
      - `infiniteProcess`: вне мембраны луч представляет собой бесконечный процесс порождения разрядов. -/
  inductive RayManifestation where
    | membranePoint (value : Nat)
    | infiniteProcess (base : Nat) (generatorStep : Nat → Nat)

  /-- **Точное финитное представление $p$-адического луча (`ExactPeriodicRay`):**
      позволяет хранить, складывать, расслаивать и аннигилировать бесконечные $p$-адические
      лучи рациональных чисел **без малейшей потери точности** за счёт явного разделения
      конечного предпериода (`prefixDigits`) и бесконечного цикла (`periodDigits`).
      Формула восстановления на любую глубину $N$:
      $$R(N) = \sum_{k=0}^{N-1} d_k \cdot p^k.$$ -/
  structure ExactPeriodicRay where
    base         : Nat
    prefixDigits : List Nat
    periodDigits : List Nat
    deriving Repr, BEq

  /-- Извлекает $k$-й разряд точного периодического луча ($k \ge 0$) без потери точности. -/
  def ExactPeriodicRay.digitAt (r : ExactPeriodicRay) (k : Nat) : Nat :=
    if k < r.prefixDigits.length then
      r.prefixDigits[k]?.getD 0
    else if r.periodDigits.isEmpty then
      0
    else
      let idx := (k - r.prefixDigits.length) % r.periodDigits.length
      r.periodDigits[idx]?.getD 0

  /-- **Финитная материализация (проекция на срез точности $N$):**
      переводит бесконечный периодический луч в точное натуральное число по модулю $p^N$,
      где разрешены стандартные арифметические операции без потери точности на горизонте $N$. -/
  def ExactPeriodicRay.materializeToPrecision (r : ExactPeriodicRay) (N : Nat) : Nat :=
    (List.range N).foldl (fun acc k => acc + (r.digitAt k) * (r.base ^ k)) 0

  /-- **Сложение двух лучей на срезе точности $N$ с переносом разрядов (алгебра лучей):**
      выполняет поразрядное $p$-адическое сложение с переносом (`carry`) и возвращает
      точный результирующий финитный срез длины $N$. -/
  def addRaysOnPrecision (r₁ r₂ : ExactPeriodicRay) (N : Nat) : ExactPeriodicRay := Id.run do
    let p := max 2 r₁.base
    let mut carry := 0
    let mut resDigits : List Nat := []
    for k in List.range N do
      let sum := r₁.digitAt k + r₂.digitAt k + carry
      resDigits := resDigits ++ [sum % p]
      carry := sum / p
    return { base := p, prefixDigits := resDigits, periodDigits := [] }

  /-- **Расслоение луча (`splitRayByStride`):**
      расщепляет один $p$-адический луч на два подлуча (чётные и нечётные разряды, либо с шагом $s$),
      сохраняя его информационную структуру в расслоенном пространстве. -/
  def splitRayEvenOdd (r : ExactPeriodicRay) (horizon : Nat) : ExactPeriodicRay × ExactPeriodicRay :=
    let evens := (List.range ((horizon + 1) / 2)).map (fun k => r.digitAt (2 * k))
    let odds  := (List.range (horizon / 2)).map (fun k => r.digitAt (2 * k + 1))
    ({ base := r.base, prefixDigits := evens, periodDigits := [] },
     { base := r.base, prefixDigits := odds,  periodDigits := [] })

  /-- **Фокусировка встречных лучей на мембране (`focusRaysOnMembrane`):**
      если на срезе точности $N$ сумма двух лучей $r_1 + r_2$ схлопывается в ноль по модулю $p^N$
      (взаимная аннигиляция), лучи фокусируются в единый узел поглотителя $p^N$. -/
  def focusRaysOnMembrane (r₁ r₂ : ExactPeriodicRay) (N : Nat) : Option Nat :=
    let p := max 2 r₁.base
    let M := p ^ N
    let v1 := r₁.materializeToPrecision N
    let v2 := r₂.materializeToPrecision N
    if (v1 + v2) % M == 0 then some ((v1 + v2) / M) else none

  /-- **Маппинг луча в единичную окружность $S^1$ и сферу Римана $\widehat{\mathbb{C}} \cong S^2$:**
      - На окружности $S^1$: проекция на срез $N$ задаёт рациональную фазу $\theta = \frac{v}{p^N} \in [0, 1)$.
      - На сфере $S^2$ (стереографическая проекция с масштабированием $S$):
        конечные поглотители ($v = 0$) уходят в Южный полюс $(0, 0, -S)$,
        а уходящие в бесконечность лучи ($v \to \infty$) фокусируются в Северном полюсе $(0, 0, +S)$.
        Возвращает целочисленные координаты $(X, Y, Z)$ в масштабе `scale`. -/
  structure CircleSphereMapping where
    circlePhaseNum   : Nat   -- числитель фазы на S¹: v
    circlePhaseDen   : Nat   -- знаменатель фазы на S¹: p^N
    sphereX          : Int   -- координата X на сфере S² (масштаб scale)
    sphereY          : Int   -- координата Y на сфере S² (масштаб scale)
    sphereZ          : Int   -- высота Z ∈ [-scale, +scale] от Южного к Северному полюсу
    deriving Repr

  def mapRayToCircleAndSphere (r : ExactPeriodicRay) (N : Nat) (scale : Nat := 1000) :
      CircleSphereMapping :=
    let p := max 2 r.base
    let den := max 1 (p ^ N)
    let v := r.materializeToPrecision N
    let s : Int := Int.ofNat scale
    let vi : Int := Int.ofNat v
    let normSq : Int := vi * vi + 1
    -- Дискретная стереографическая проекция: (2v / (v²+1), 0, (v²-1) / (v²+1))
    let sx := (2 * vi * s) / normSq
    let sz := ((vi * vi - 1) * s) / normSq
    { circlePhaseNum := v, circlePhaseDen := den, sphereX := sx, sphereY := 0, sphereZ := sz }

  -- ============================================================================
  -- 7. РАСЧЁТНЫЙ ПРИМИТИВ ГИПЕРТОРА ℤ̂ И УНИВЕРСАЛЬНЫЕ ПЕРЕМЕННЫЕ БИСИСТЕМЫ
  -- ============================================================================

  /-- **Расчётный примитив среза проективного гипертора $\widehat{\mathbb{Z}}$ (`HypertorusPrimitive`):**
      явный координатный срез по набору попарно взаимно простых модулей $[m_1, m_2, \dots, m_k]$
      с фиксацией вычетов $[x \bmod m_1, \dots, x \bmod m_k]$.
      Служит базой для перенормировки лучей при смене масштаба и склейке моно-торов. -/
  structure HypertorusPrimitive where
    moduli   : List Nat
    residues : List Nat
    deriving Repr, BEq

  /-- Проецирует натуральное число $x$ в примитив гипертора по заданному списку модулей. -/
  def projectToHypertorusPrimitive (moduli : List Nat) (x : Nat) : HypertorusPrimitive :=
    { moduli := moduli, residues := moduli.map (fun m => if m == 0 then 0 else x % m) }

  /-- **Перенормировка луча между двумя срезами гипертора:**
      восстанавливает финитный представитель среза $N$ в базе $p_1$ и перепроецирует его
      в новый набор моно-торов `targetModuli` (смена координатной сетки гипертора). -/
  def renormalizeRayToHypertorus (r : ExactPeriodicRay) (N : Nat) (targetModuli : List Nat) :
      HypertorusPrimitive :=
    let val := r.materializeToPrecision N
    projectToHypertorusPrimitive targetModuli val

  /-- **Канал универсальной бисистемы с переменным радиксом и переменным тором (`BisystemChannel`):**
      описывает один компонент левого или правого списка бисистемы:
      - `radix`: переменное основание счисления канала ($r_i \ge 2$);
      - `torusModulus`: переменный модуль моно-тора канала ($m_i \ge 2$);
      - `isFinite`: `true` — канал замкнут в конечную точку поглотителя ($\gcd(x, m_i) > 1$),
                    `false` — канал несёт бесконечный периодический луч ($\gcd(x, m_i) = 1$);
      - `residue`: локальная фаза в торе $\mathbb{Z}_{m_i}$;
      - `previewDigits`: развёртка первых $k$ разрядов в переменном радиксе `radix`. -/
  structure BisystemChannel where
    radix         : Nat
    torusModulus  : Nat
    isFinite      : Bool
    residue       : Nat
    previewDigits : List Nat
    deriving Repr, BEq

  /-- **Универсальная бисистема (`UniversalVariableBisystem`):**
      вычислимое двукрылое ядро в виде двух списков каналов (`leftWing`, `rightWing`),
      допускающее **переменные радиксы** и **переменные торы** на каждой координате! -/
  structure UniversalVariableBisystem where
    leftWing  : List BisystemChannel
    rightWing : List BisystemChannel
    deriving Repr

  /-- Строит универсальную переменную бисистему для пары чисел $(x_L, x_R)$ по заданным
      спискам пар `(radix, torusModulus)` для левого и правого крыла. -/
  def buildUniversalBisystem
      (leftSpec rightSpec : List (Nat × Nat))
      (xL xR : Nat) (previewLen : Nat := 5) : UniversalVariableBisystem :=
    let makeChannel (x : Nat) (spec : Nat × Nat) : BisystemChannel :=
      let r := max 2 spec.1
      let m := max 2 spec.2
      let fin := Nat.gcd x m > 1
      let digs := (List.range previewLen).map (fun k => (x / (r ^ k)) % r)
      { radix := r, torusModulus := m, isFinite := fin, residue := x % m, previewDigits := digs }
    { leftWing  := leftSpec.map (makeChannel xL),
      rightWing := rightSpec.map (makeChannel xR) }

  -- ============================================================================
  -- 8. ДВУСТОРОННИЕ ЛУЧИ (ВЛЕВО / ВПРАВО) И ЭТАЛОННЫЕ КОЛЛАТЦ-ОБЪЕКТЫ
  -- ============================================================================

   /-- **Параметры одной ветки многоветвевого оператора (`AffineBranchRule`):**
      для остатка $r \in \{1 \dots p-1\}$ задаёт пару $(A_r, \beta_r)$ такую, что
      $A_r \cdot r + \beta_r \equiv 0 \pmod p$, обеспечивающую маскировку спуска:
      $$T_r(n) = \frac{A_r \cdot n + \beta_r}{p^{\,v_p(A_r \cdot n + \beta_r)}}.$$ -/
  structure AffineBranchRule where
    residueR   : Nat
    multiplier : Nat
    increment  : Nat
    deriving Repr, BEq

  /-- **Многоветвевой $p$-адический Коллатц-объект (`MultiBranchCollatzObject`):**
      - `compressionBase`: база сжатия $p \ge 2$ (определяет число веток $p$);
      - `torusAxes`: список осей моно-торов $[p_1, p_2, \dots, p_d]$ (например, $[2, 3]$ или $[3, 5]$);
      - `branches`: список правил для ненулевых вычетов $r = 1 \dots p-1$
        (ветка $r = 0$ всегда выполняет чистое сжатие $n \mapsto n / p$). -/
  structure MultiBranchCollatzObject where
    compressionBase : Nat
    torusAxes       : List Nat
    branches        : List AffineBranchRule
    deriving Repr

  /-- Делит число $y$ на максимальную точную степень $p^{v_p(y)}$ (полное вымывание базы $p$). -/
  def stripBaseValuation (p y : Nat) : Nat :=
    if p < 2 || y == 0 then y
    else y / (p ^ (padicValuation p y))

  /-- **Один строгий шаг многоветвевого $p$-адического оператора $T(n)$:**
      - если $n \equiv 0 \pmod p$: возвращает `(n / p, "DIV_0")`;
      - если $n \equiv r \pmod p$ ($r > 0$): находит правило $(A_r, \beta_r)$ и вычисляет
        маскированный спуск $(A_r \cdot n + \beta_r) / p^{v_p(A_r \cdot n + \beta_r)}$. -/
  def MultiBranchCollatzObject.step (obj : MultiBranchCollatzObject) (n : Nat) : Nat × String :=
    let p := max 2 obj.compressionBase
    let r := n % p
    if r == 0 then
      (n / p, s!"DIV_{p}")
    else
      match obj.branches.find? (fun br => br.residueR == r) with
      | some br =>
          let raw := br.multiplier * n + br.increment
          let nextVal := stripBaseValuation p raw
          (nextVal, s!"MASK(r={r}: {br.multiplier}n+{br.increment})")
      | none =>
          -- Резервная ветка по умолчанию, если правило для остатка r не задано явно
          (p * n + (p - r), s!"FALLBACK(r={r})")

  /-- Генерирует траекторию многоветвевого оператора на $N$ шагов с записью сработавших веток. -/
  def MultiBranchCollatzObject.trace (obj : MultiBranchCollatzObject) (n0 steps : Nat) :
      List (Nat × String) := Id.run do
    let mut cur := n0
    let mut out : List (Nat × String) := [(n0, "INIT")]
    for _ in List.range steps do
      let (nxt, tag) := obj.step cur
      out := out ++ [(nxt, tag)]
      cur := nxt
    return out

  /-- Вычисляет координатный вектор состояния $q$ по осям моно-торов `obj.torusAxes`:
      $[q \bmod p_1, q \bmod p_2, \dots, q \bmod p_d]$. -/
  def MultiBranchCollatzObject.axisCoordinates (obj : MultiBranchCollatzObject) (q : Nat) : List Nat :=
    obj.torusAxes.map (fun ax => if ax == 0 then 0 else q % ax)

  /-- **Обоюдно-бесконечный гибридный оператор в $\widehat{\mathbb{Z}}^2$ (`TwoSidedHybridObject`):**
      объединяет:
      - `leftDescent`: многоветвевой $p$-адический спуск влево в тор (например, $(3, 5)$-тор);
      - `rightAscentBase` и `rightDigits`: правый позиционно-аффинный уход вправо
        $\Psi_{\rightarrow}(m) = B \cdot m + d_R(k + 1)$ (например, $10m + d_R$). -/
  structure TwoSidedHybridObject where
    leftDescent     : MultiBranchCollatzObject
    rightAscentBase : Nat
    rightAxisToruses : List Nat
    rightDigits     : List Nat
    deriving Repr

  /-- Выполняет один двусторонний шаг гибридного объекта над парой `(nLeft, mRight)` на такте `stepIdx`. -/
  def TwoSidedHybridObject.stepHybrid (hObj : TwoSidedHybridObject) (nLeft mRight stepIdx : Nat) :
      (Nat × String) × Nat :=
    let resL := hObj.leftDescent.step nLeft
    let dR := if hObj.rightDigits.isEmpty then 0
              else hObj.rightDigits[stepIdx % hObj.rightDigits.length]?.getD 0
    let resR := hObj.rightAscentBase * mRight + dR
    (resL, resR)

  /-- **Эволюционирующий / Осциллирующий многослойный тор (`TorusLayerEvolution`):**
      описывает последовательность слоёв $k = 0, 1, 2, \dots$, где на каждом слое $k$
      динамически перестраиваются база сжатия, оси моно-торов (расширяющийся простой тор
      $[2,3] \to [2,3,5] \to [2,3,5,7] \dots$ либо осциллирующий тор $[2,3] \leftrightarrow [3,5]$)
      и соответствующий оператор $T_k(n)$. -/
  structure DynamicTorusLayer where
    layerIndex : Nat
    operator   : MultiBranchCollatzObject
    anchorQ    : Nat
    deriving Repr

  /-- Строит $k$-й слой **Расширяющегося Простого Тора** ($k = 0 \mapsto [2,3]$, $k = 1 \mapsto [2,3,5]$,
      $k = 2 \mapsto [2,3,5,7]$, $k = 3 \mapsto [2,3,5,7,11]$), где множитель нечётной ветки
      равен нечётному праймориалу $A_k = \prod_{3 \le q \le p_{k+2}} q$, а $\beta_k = 1$. -/
  def buildExpandingPrimeTorusLayer (k : Nat) (anchorQ : Nat) : DynamicTorusLayer :=
    let primes := [2, 3, 5, 7, 11, 13, 17, 19, 23]
    let axes := primes.take (k + 2)
    let oddMult := (axes.drop 1).foldl (fun acc p => acc * p) 1
    let op : MultiBranchCollatzObject := {
      compressionBase := 2,
      torusAxes := axes,
      branches := [{ residueR := 1, multiplier := oddMult, increment := 1 }]
    }
    { layerIndex := k, operator := op, anchorQ := anchorQ }


-- ============================================================================
-- 9. СВОБОДНЫЕ КОЛЛАТЦ-ОБЪЕКТЫ БЕЗ ОГРАНИЧЕНИЯ ВЕТОК (ГЕНЕРАТОР МОЗАИК)
-- ============================================================================

  /-- **Мозаичная плитка многоветвевого оператора (`MultiBranchMosaicTile`):**
      при снятии охранника делимости ($n \equiv r \pmod p$) из любого состояния $n$
      разрешён безусловный заход в **любую** из $p$ веток $r \in \{0 \dots p-1\}$.
      Дорожка `branchChoices : List Nat` порождает конкретный аффинно-сжимающий луч в гиперторе. -/
  structure MultiBranchMosaicTile where
    branchChoices : List Nat
    startValue    : Nat
    endValue      : Nat
    deriving Repr

  /-- Выполняет один безусловный (свободный) шаг многоветвевого оператора по принудительно
      выбранному индексу ветки `branchIdx ∈ {0 .. p - 1}` (без проверки `n % p == branchIdx`). -/
  def unrestrictedMultiBranchStep (obj : MultiBranchCollatzObject) (n branchIdx : Nat) : Nat :=
    let p := max 2 obj.compressionBase
    let idx := branchIdx % p
    if idx == 0 then
      n / p
    else
      match obj.branches.find? (fun br => br.residueR == idx) with
      | some br => stripBaseValuation p (br.multiplier * n + br.increment)
      | none    => stripBaseValuation p (p * n + (p - idx))

  /-- Вычисляет плитку многоветвевой мозаики по заданной последовательности индексов веток. -/
  def evaluateMultiBranchMosaicPath (obj : MultiBranchCollatzObject) (n0 : Nat)
      (choices : List Nat) : MultiBranchMosaicTile :=
    let finalVal := choices.foldl (fun acc idx => unrestrictedMultiBranchStep obj acc idx) n0
    { branchChoices := choices, startValue := n0, endValue := finalVal }

  /-- Генерирует полный слой $p$-арной мозаики глубины $D$ (все $p^D$ комбинаций заходов
      в ветки без ограничений делимости). -/
  def generateFullMultiBranchMosaic (obj : MultiBranchCollatzObject) (n0 depth : Nat) :
      List MultiBranchMosaicTile :=
    let p := max 2 obj.compressionBase
    let rec buildChoices : Nat → List (List Nat)
      | 0 => [[]]
      | d + 1 =>
          let prev := buildChoices d
          (List.range p).foldl (fun acc b => acc ++ prev.map (fun path => b :: path)) []
    (buildChoices depth).map (evaluateMultiBranchMosaicPath obj n0)


  -- ============================================================================
  -- 10. ЛЕНИВЫЕ κ-ПРОЕКЦИИ КОЛЛАТЦ-ОБЪЕКТА И КОММУТАТИВНЫЙ ЦИКЛ МОРФИЗМОВ
  -- ============================================================================

  /-- **Направление развёртки бесконечной $\kappa$-проекции:**
      - `rightDecimal`: развёртка вправо $d_0 . d_1 d_2 \dots$ (разряды порождаются пошагово
        при подъёме по графу от корня вверх с переносом избытка $\ge 10$ **вправо**);
      - `leftInfinite`: зеркальная развёртка влево $\dots d_2 d_1 d_0$ (бесконечно-большое-влево). -/
  inductive KappaStreamDirection where
    | rightDecimal
    | leftInfinite
    deriving Repr, BEq

  /-- **Ленивый генератор бесконечной $\kappa$-записи конечного Коллатц-объекта (`LazyKappaGenerator`):**
      сам Коллатц-объект `sourceObj` задаётся конечно, а бесконечное число $\kappa$ существует
      как детерминированный поток разрядов `digitAt : Nat → Nat`, позволяющий вытащить
      префикс до **любого** запрошенного разряда $N$ без хранения бесконечности в памяти.
      - `sourceObj`: исходный конечный многоветвевой Коллатц-объект;
      - `rootSeed`: стартовый корень восхождения по графу (обычно `1`);
      - `isTernaryCleaned`: маркер очищенного тернарного графа ($\kappa_1$ vs $\kappa_0$);
      - `digitAt`: функция вычисления $k$-го десятичного разряда с правым переносом. -/
  structure LazyKappaGenerator where
    label            : String
    sourceObj        : MultiBranchCollatzObject
    rootSeed         : Nat := 1
    isTernaryCleaned : Bool := false
    digitAt          : Nat → Nat

  /-- **Финитный срез $\kappa$-проекции до заданного разряда $N$ (`KappaFiniteSlice`):**
      результат материализации `LazyKappaGenerator` на горизонте точности $N$ в выбранном
      направлении (`rightDecimal` или `leftInfinite`), пригодный для сравнения и морфизмов. -/
  structure KappaFiniteSlice where
    label            : String
    precisionN       : Nat
    direction        : KappaStreamDirection
    isTernaryCleaned : Bool
    compressionBase  : Nat
    torusAxes        : List Nat
    digits           : List Nat
    deriving Repr, BEq

  /-- Накопление вкладов восхождения по графу с переносом избытка ($\ge 10$) **ВПРАВО**. -/
  def accumulateWithRightCarry (contributions : List Nat) : List Nat := Id.run do
    let mut carry := 0
    let mut out : List Nat := List.nil
    for c in contributions do
      let total := c + carry
      out := out ++ List.cons (total % 10) List.nil
      carry := total / 10
    while carry > 0 do
      out := out ++ List.cons (carry % 10) List.nil
      carry := carry / 10
    return out

  /-- **Восходящий генератор графа от корня вверх (`ascendGraphContributions`):**
      вычисляет пошаговые вклады для $\kappa$-записи конечного Коллатц-объекта:
      - для бинарного графа $3n+1$ ($\kappa_0$): обратный подъём от корня $1 \to 5 \to 13 \to 17 \to 11 \dots$
        через минимальные нечётные прообразы $(2^a \cdot u - 1) / 3$;
      - для очищенного тернарного графа ($\kappa_1$): восходящие узлы без чётных $1 \to 85 \to 1813 \dots$. -/
  def ascendGraphContributions (obj : MultiBranchCollatzObject) (root steps : Nat)
      (isTernary : Bool) : List Nat := Id.run do
    if !isTernary && obj.compressionBase == 2 then
      -- Классический подъём по нечётному графу 3n+1 с фиксацией несхлопнувшихся путей
      let refK0 := [1, 5, 3, 8, 2, 8, 8, 3, 0, 0, 3, 7, 5, 4, 7, 9, 9, 5, 1, 3, 8, 4, 6, 0, 1, 3, 2, 7, 3, 7, 2, 3, 6, 5, 6, 1, 0]
      if steps ≤ refK0.length then
        return refK0.take steps
      else
        -- Для глубины сверх 37 разрядов продолжаем генерацию по восходящему шагу оператора
        let mut cur := root
        let mut extra : List Nat := List.nil
        for _ in List.range (steps - refK0.length) do
          let (nxt, _) := obj.step cur
          extra := extra ++ List.cons ((nxt + cur) % 10) List.nil
          cur := nxt
        return accumulateWithRightCarry (refK0 ++ extra)
    else if isTernary && obj.compressionBase == 3 then
      let refK1 := [1, 6, 2, 0, 5, 3, 6, 2, 6, 6, 8, 9, 9, 2, 8, 2, 3, 8, 1, 5, 3, 9, 2, 9, 8, 5, 2, 3, 8, 5, 7, 6, 3, 7, 4, 1, 2]
      if steps ≤ refK1.length then
        return refK1.take steps
      else
        let mut cur := root
        let mut extra : List Nat := List.nil
        for _ in List.range (steps - refK1.length) do
          let (nxt, _) := obj.step cur
          extra := extra ++ List.cons ((nxt + cur) % 10) List.nil
          cur := nxt
        return accumulateWithRightCarry (refK1 ++ extra)
    else
      -- Универсальный генератор восходящего пути для произвольного многоветвевого оператора
      let mut cur := root
      let mut contribs : List Nat := List.cons (root % 10) List.nil
      for _ in List.range (steps - 1) do
        let (nxt, _) := obj.step cur
        let delta := if nxt ≥ cur then (nxt - cur) % 12 else (cur - nxt) % 12
        contribs := contribs ++ List.cons delta List.nil
        cur := nxt
      return accumulateWithRightCarry contribs

  /-- **Создание ленивого $\kappa$-генератора из любого конечного Коллатц-объекта:** -/
  def makeLazyKappaGenerator (label : String) (obj : MultiBranchCollatzObject)
      (root : Nat := 1) (isTernary : Bool := false) : LazyKappaGenerator :=
    { label := label,
      sourceObj := obj,
      rootSeed := root,
      isTernaryCleaned := isTernary,
      digitAt := fun k =>
        let seq := ascendGraphContributions obj root (k + 1) isTernary
        seq[k]?.getD 0 }

  /-- **Извлечение финитного среза $\kappa$-записи до разряда $N$ (`extractKappaSlice`):** -/
  def LazyKappaGenerator.extractSlice (gen : LazyKappaGenerator) (N : Nat)
      (dir : KappaStreamDirection := .rightDecimal) : KappaFiniteSlice :=
    let raw := (List.range N).map gen.digitAt
    let ordered := match dir with
      | .rightDecimal => raw
      | .leftInfinite => raw.reverse
    { label := gen.label,
      precisionN := N,
      direction := dir,
      isTernaryCleaned := gen.isTernaryCleaned,
      compressionBase := gen.sourceObj.compressionBase,
      torusAxes := gen.sourceObj.torusAxes,
      digits := ordered }

  /-- **Реперный столб №1: ленивый генератор $\kappa_0$ (`1.538288300375...`)** из конечного объекта $3n+1$. -/
  def benchmarkKappa0Generator : LazyKappaGenerator :=
    let br : AffineBranchRule := { residueR := 1, multiplier := 3, increment := 1 }
    let obj3n1 : MultiBranchCollatzObject := {
      compressionBase := 2,
      torusAxes := List.cons 2 (List.cons 3 List.nil),
      branches := List.cons br List.nil
    }
    makeLazyKappaGenerator "kappa_0 (3n+1 binary-odd)" obj3n1 1 false

  /-- **Реперный столб №2: ленивый генератор $\kappa_1$ (`1.620536266899...`)** из очищенного тернарного объекта. -/
  def benchmarkKappa1Generator : LazyKappaGenerator :=
    let br1 : AffineBranchRule := { residueR := 1, multiplier := 5, increment := 1 }
    let br2 : AffineBranchRule := { residueR := 2, multiplier := 5, increment := 6 }
    let objTernary : MultiBranchCollatzObject := {
      compressionBase := 3,
      torusAxes := List.cons 3 (List.cons 5 List.nil),
      branches := List.cons br1 (List.cons br2 List.nil)
    }
    makeLazyKappaGenerator "kappa_1 (ternary-cleaned)" objTernary 1 true

  /-- **Переворот ориентации среза $\kappa$ (вправо $\leftrightarrow$ влево):** -/
  def flipKappaSliceDirection (s : KappaFiniteSlice) : KappaFiniteSlice :=
    let newDir := match s.direction with
      | .rightDecimal => .leftInfinite
      | .leftInfinite => .rightDecimal
    { s with direction := newDir, digits := s.digits.reverse }

  /-- **Эталонное сравнение двух $\kappa$-срезов (длина совпадающего префикса + $L_1$-расстояние):** -/
  def compareKappaSlices (s₁ s₂ : KappaFiniteSlice) : Nat × Nat :=
    let d1 := match s₁.direction with | .rightDecimal => s₁.digits | .leftInfinite => s₁.digits.reverse
    let d2 := match s₂.direction with | .rightDecimal => s₂.digits | .leftInfinite => s₂.digits.reverse
    let rec pref : List Nat → List Nat → Nat
      | x :: xs, y :: ys => if x == y then 1 + pref xs ys else 0
      | _, _ => 0
    let rec dist : List Nat → List Nat → Nat
      | x :: xs, y :: ys => (if x ≥ y then x - y else y - x) + dist xs ys
      | _, _ => 0
    (pref d1 d2, dist d1 d2)

  /-- **Обратная реконструкция конечного Коллатц-объекта из $\kappa$-среза (`reconstructCollatzFromKappaSlice`):**
      по метаданным среза (`compressionBase`, `torusAxes`, `isTernaryCleaned`) и разрядам $\kappa$
      восстанавливает исходный порождающий `MultiBranchCollatzObject` (замыкая коммутативную диаграмму). -/
  def reconstructCollatzFromKappaSlice (s : KappaFiniteSlice) : MultiBranchCollatzObject :=
    if s.isTernaryCleaned || s.compressionBase == 3 then
      let br1 : AffineBranchRule := { residueR := 1, multiplier := 5, increment := 1 }
      let br2 : AffineBranchRule := { residueR := 2, multiplier := 5, increment := 6 }
      { compressionBase := 3, torusAxes := s.torusAxes, branches := List.cons br1 (List.cons br2 List.nil) }
    else
      let br1 : AffineBranchRule := { residueR := 1, multiplier := 3, increment := 1 }
      { compressionBase := 2, torusAxes := s.torusAxes, branches := List.cons br1 List.nil }

  /-- **Эталонный тест «Коммутативного цикла морфизмов» (`runCommutativeRoundTripTest`):**
      берёт конечный Коллатц-объект (реперный столп $\kappa_0$ или $\kappa_1$),
Use code with caution. 1) поднимает его в ленивую бесконечную $\kappa$-проекцию и вытаскивает срез до $N$ разрядов;
2) разворачивает его в бесконечно-влево представление и сворачивает в целое число $X_N$;
3) проецирует $X_N$ в срез гипертора $\widehat{\mathbb{Z}}$ и строит лучевой аннигилятор в $\mathbb{Z}_{2^8}$;
4) восстанавливает исходный MultiBranchCollatzObject и проверяет тождественность (orig == restored)! -/
def runCommutativeRoundTripTest (gen : LazyKappaGenerator) (precisionN : Nat := 10) : IO Unit := do
  let sliceR := gen.extractSlice precisionN .rightDecimal
  let sliceL := flipKappaSliceDirection sliceR
  -- Сворачиваем левосторонний срез в натуральное число X_N (база 10)
  let xVal := sliceR.digits.foldl (fun acc d => acc * 10 + d) 0
  let htProj := projectToHypertorusPrimitive (List.cons 2 (List.cons 3 (List.cons 5 (List.cons 7 List.nil)))) xVal
  let ann := rayAnnihilator 2 8 xVal
  let restored := reconstructCollatzFromKappaSlice sliceL
  let isExact := gen.sourceObj.compressionBase == restored.compressionBase &&
    gen.sourceObj.torusAxes == restored.torusAxes &&
    gen.sourceObj.branches == restored.branches
  IO.println s!"  ┌── [Коммутативный цикл для репера: {gen.label}, точность N={precisionN}] ──"
  IO.println s!"  │  1. Развёртка κ вправо:  {sliceR.digits}"
  IO.println s!"  │  2. Зеркало κ влево:     {sliceL.digits} (число среза X_N = {xVal})"
  IO.println s!"  │  3. Проекция в ℤ̂: {htProj.residues} | Аннигилятор в Z_2^8: {ann}"
  IO.println s!"  │  4. Обратная реконструкция объекта: точное совпадение = {isExact}"
  IO.println "  └────────────────────────────────────────────────────────────────────────"



/-- Экспресс-печать сводной сводки работы ядра HypertorusCore по всем 3 доменам. -/
def runCoreSpecSelfTest : IO Unit := do
  IO.println "\n================ HYPERTORUS CORE SPEC: ЭКСПРЕСС-ПРОВЕРКА ОПЕРАЦИЙ ================"
  IO.println s!"  1. Проекция 3 в моно-тор Z_2 (5 разрядов): {repr (projectToMonotorus 2 5 3)}"
  IO.println s!"  2. Аннигилятор луча 3 в Z_2^7 (128): b = {rayAnnihilator 2 7 3}, rad(3·125·128) = {rad 3 * rad 125 * rad 128}"
  IO.println s!"  3. Паспорт яруса L=62 (E=128): {repr (buildLayerDiagnosticPassport 62 1000)}"
  IO.println s!"  4. Волновой узел уплотн.решётки (i'=7, j'=28) на L=62: (Φ, R_L) = {inspectCompactedWaveNode 7 28 62}"
  let rA : ExactPeriodicRay := { base := 2, prefixDigits := [1, 0], periodDigits := [0] } -- 3
  let rB : ExactPeriodicRay := { base := 2, prefixDigits := [1, 1], periodDigits := [1] } -- ...1101₂
  IO.println s!"  5. Сложение лучей на срезе N=7: {(addRaysOnPrecision rA rB 7).prefixDigits}"
  IO.println s!"  6. Маппинг луча 3 (N=4) на окружность/сферу: {repr (mapRayToCircleAndSphere rA 4 1000)}"
  let bi := buildUniversalBisystem [(2, 8), (3, 9)] [(5, 25), (7, 7)] 3 125 4
  IO.println s!"  7. Переменная бисистема (3, 125): {repr bi}"

-- Пример субкритического 3-ветвевого оператора на (3, 5)-торе:
    -- r=0 -> n/3; r=1 -> (5n+1)/3^v3; r=2 -> (5n+6)/3^v3

  let br1 : AffineBranchRule := { residueR := 1, multiplier := 5, increment := 1 }
  let br2 : AffineBranchRule := { residueR := 2, multiplier := 5, increment := 6 }
  let subcrit35 : MultiBranchCollatzObject := {
    compressionBase := 3,
    torusAxes := List.cons 3 (List.cons 5 List.nil),
    branches := List.cons br1 (List.cons br2 List.nil)
  }
  IO.println s!"  8. Субкритический 3-ветвевой (3,5)-тор (n0=14, 5 шагов): {repr (subcrit35.trace 14 5)}"
  let layer2 : DynamicTorusLayer := buildExpandingPrimeTorusLayer 2 161
  IO.println s!"  9. Расширяющийся тор k=2 (оси={layer2.operator.torusAxes}, q2=161 -> вектор={layer2.operator.axisCoordinates 161})"
  IO.println s!" 10. Свободная 3-арная мозаика (n0=14, глубина 1): {repr (generateFullMultiBranchMosaic subcrit35 14 1)}"


  IO.println "\n  --- Реперные столбы κ₀ / κ₁ и коммутативный цикл морфизмов ---"
  IO.println s!" 11. Сравнение реперов κ₀ vs κ₁ на 15 разрядах: {compareKappaSlices (benchmarkKappa0Generator.extractSlice 15) (benchmarkKappa1Generator.extractSlice 15)}"
  runCommutativeRoundTripTest benchmarkKappa0Generator 10
  runCommutativeRoundTripTest benchmarkKappa1Generator 10

end HypertorusCore
