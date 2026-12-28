import CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge

/-!
# Полугруппа Масштабных Матриц $2 \times 2$ с Поглощающим Нулём (`q00__HyperCollatz.f080t__MatrixSemigroup`)

Формально задаёт алгебраический пресс Гиперколлатца:
* `ScaleAffMat`: матрица $\begin{pmatrix} 3^b & c \\ 0 & 2^a \end{pmatrix}$, кодирующая точное аффинное
  преобразование $2^a \cdot y = 3^b \cdot x + c$.
* `scaleAffMat_mul_assoc`: строгая ассоциативность умножения масштабных матриц.
* `scaleAffMat_step_exact`: точное соответствие матрицы `(K, s, C)` $K$-кратному шагу Терраса,
  где накопленный сдвиг $C = 2^K \cdot c_{\text{out}} - 3^s \cdot y_{\text{res}}$.
* `SemigroupElem`: расширение полугруппы поглощающим нулём $\mathbf{0}$ (Стоком),
  в который схлопываются все произведения с $2^a > 3^b$ или 2-адической несовместимостью.
* `inspectMatrixSemigroup`: зонд перемножения матриц-генераторов на глубинах $r = 1 \dots 4$
  с датчиками выживания и дефекта резонанса цикла $\delta_{\text{cycle}}$.
-/

namespace CollatzRemake.q00__HyperCollatz.f080t__MatrixSemigroup

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge

/-- Масштабная верхнетреугольная матрица $2 \times 2$: $\begin{pmatrix} 3^b & c \\ 0 & 2^a \end{pmatrix}$ -/
structure ScaleAffMat where
  a : Nat -- показатель знаменателя 2^a (число тактов Терраса)
  b : Nat -- показатель числителя 3^b (число нечётных подъёмов)
  c : Nat -- точный накопленный целочисленный сдвиг: 2^a * T^a(x) = 3^b * x + c
  deriving DecidableEq, Repr

/-- Единичная матрица $\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ -/
def ScaleAffMat.one : ScaleAffMat := { a := 0, b := 0, c := 0 }

/-- Умножение масштабных матриц $M_2 \otimes M_1$ (композиция: сначала $M_1$, затем $M_2$):
    $$\begin{pmatrix} 3^{b_2} & c_2 \\ 0 & 2^{a_2} \end{pmatrix}
      \begin{pmatrix} 3^{b_1} & c_1 \\ 0 & 2^{a_1} \end{pmatrix}
      = \begin{pmatrix} 3^{b_1 + b_2} & 3^{b_2} c_1 + 2^{a_1} c_2 \\ 0 & 2^{a_1 + a_2} \end{pmatrix}.$$ -/
def ScaleAffMat.mul (M2 M1 : ScaleAffMat) : ScaleAffMat :=
  { a := M1.a + M2.a
    b := M1.b + M2.b
    c := (3 ^ M2.b) * M1.c + (2 ^ M1.a) * M2.c }

/-- **Теорема 1 (Ассоциативность умножения масштабных матриц `scaleAffMat_mul_assoc`):**
    Для любых трёх матриц $M_3, M_2, M_1$ выполняется $(M_3 \otimes M_2) \otimes M_1 = M_3 \otimes (M_2 \otimes M_1)$. -/
theorem scaleAffMat_mul_assoc (M3 M2 M1 : ScaleAffMat) :
    (M3.mul M2).mul M1 = M3.mul (M2.mul M1) := by
  dsimp only [ScaleAffMat.mul]
  congr 1
  · omega
  · omega
  · have h3 : 3 ^ (M2.b + M3.b) * M1.c = 3 ^ M3.b * (3 ^ M2.b * M1.c) := by
      rw [Nat.pow_add, Nat.mul_comm (3 ^ M2.b) (3 ^ M3.b), Nat.mul_assoc]
    have h2 : 2 ^ (M1.a + M2.a) * M3.c = 2 ^ M1.a * (2 ^ M2.a * M3.c) := by
      rw [Nat.pow_add, Nat.mul_assoc]
    rw [h3, h2, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc (3 ^ M3.b) (2 ^ M1.a) M2.c,
        Nat.mul_comm (3 ^ M3.b) (2 ^ M1.a), Nat.mul_assoc (2 ^ M1.a) (3 ^ M3.b) M2.c]
    omega

/-- Предикат вырождения матрицы в Сток (сжимающий режим $2^a > 3^b$) -/
def ScaleAffMat.isContracting (M : ScaleAffMat) : Bool :=
  (2 ^ M.a : Nat) > (3 ^ M.b : Nat)

/-- **Теорема 3 (Отсутствие делителей нуля внутри чистой полугруппы $\Sigma_K$):**
    Если две матрицы $M_1, M_2$ не являются сжимающими ($3^{b_1} \ge 2^{a_1}$ и $3^{b_2} \ge 2^{a_2}$),
    то их произведение $M_2 \otimes M_1$ также не сжимающее ($3^{b_1 + b_2} \ge 2^{a_1 + a_2}$).
    Следовательно, сброс в поглощающий ноль $\mathbf{0}$ происходит **исключительно** на смешанных
    произведениях с матрицами из Стока. -/
theorem stubborn_mul_stays_stubborn (M2 M1 : ScaleAffMat)
    (h1 : M1.isContracting = false) (h2 : M2.isContracting = false) :
    (M2.mul M1).isContracting = false := by
  dsimp only [ScaleAffMat.isContracting, ScaleAffMat.mul] at h1 h2 ⊢
  have hge1 : 2 ^ M1.a ≤ 3 ^ M1.b := by
    by_cases hgt : 2 ^ M1.a > 3 ^ M1.b
    · simp [hgt] at h1
    · omega
  have hge2 : 2 ^ M2.a ≤ 3 ^ M2.b := by
    by_cases hgt : 2 ^ M2.a > 3 ^ M2.b
    · simp [hgt] at h2
    · omega
  have hprod : 2 ^ (M1.a + M2.a) ≤ 3 ^ (M1.b + M2.b) := by
    rw [Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul hge1 hge2
  have hnot : ¬ (2 ^ (M1.a + M2.a) > 3 ^ (M1.b + M2.b)) := by omega
  simp [hnot]



/-- Точное матричное уравнение траектории: $2^a \cdot y_{\text{out}} = 3^b \cdot x_{\text{in}} + c$ -/
def ScaleAffMat.relates (M : ScaleAffMat) (xIn yOut : Nat) : Prop :=
  (2 ^ M.a) * yOut = (3 ^ M.b) * xIn + M.c

/-- **Теорема 2 (Гомоморфизм композиции траектории `scaleAffMat_mul_relates`):**
    Если $M_1$ переводит $x_0 \mapsto x_1$, а $M_2$ переводит $x_1 \mapsto x_2$,
    то произведение $M_2 \otimes M_1$ переводит $x_0 \mapsto x_2$. -/
theorem scaleAffMat_mul_relates (M2 M1 : ScaleAffMat) (x0 x1 x2 : Nat)
    (h1 : M1.relates x0 x1) (h2 : M2.relates x1 x2) :
    (M2.mul M1).relates x0 x2 := by
  dsimp only [ScaleAffMat.relates, ScaleAffMat.mul] at h1 h2 ⊢
  calc 2 ^ (M1.a + M2.a) * x2
      = 2 ^ M1.a * (2 ^ M2.a * x2) := by rw [Nat.pow_add, Nat.mul_assoc]
    _ = 2 ^ M1.a * (3 ^ M2.b * x1 + M2.c) := by rw [h2]
    _ = 3 ^ M2.b * (2 ^ M1.a * x1) + 2 ^ M1.a * M2.c := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ M1.a) (3 ^ M2.b), Nat.mul_assoc]
    _ = 3 ^ M2.b * (3 ^ M1.b * x0 + M1.c) + 2 ^ M1.a * M2.c := by rw [h1]
    _ = 3 ^ (M1.b + M2.b) * x0 + (3 ^ M2.b * M1.c + 2 ^ M1.a * M2.c) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (3 ^ M1.b) (3 ^ M2.b)]
          omega

/-- Элемент полугруппы с поглощающим нулём $\mathbf{0}$ (Стоком) -/
inductive SemigroupElem where
  | zero : SemigroupElem                 -- поглощающий Сток (2^a > 3^b или несовместимость)
  | mat  : ScaleAffMat → SemigroupElem   -- активная матрица (3^b > 2^a)
  deriving DecidableEq, Repr

/-- Генерирует базовый набор активных матриц-генераторов для окна $K$ тактов -/
def buildGenerators (K : Nat) : List (Nat × ScaleAffMat) :=
  let totalOdd := 2 ^ (K - 1)
  ((List.range totalOdd).map (fun i => 2 * i + 1)).filterMap fun y =>
    let (cOut, s) := evalWindow K y
    if (2 ^ K : Nat) > (3 ^ s : Nat) then
      none
    else
      -- Из 2^K * cOut = 3^s * y + C восстанавливаем точный сдвиг C
      let cShift := (2 ^ K) * cOut - (3 ^ s) * y
      some (y, { a := K, b := s, c := cShift })

/-- Перемножение двух матричных узлов `(y1, M1)` и `(y2, M2)` с проверкой 2-адической склейки
    и автоматическим обнулением при вырождении в Сток ($2^{a_1 + a_2} > 3^{b_1 + b_2}$) -/
def multiplyCompatible (K : Nat) (u1 u2 : Nat × ScaleAffMat) : Option (Nat × ScaleAffMat) :=
  let (y1, M1) := u1
  let (y2, M2) := u2
  let mod2 := 2 ^ K
  let step1 := 2 ^ M1.a
  -- Выход узла u1 на минимальном представителе y1: c1Out = (3^{b1} * y1 + c1) / 2^{a1}
  let c1Out := ((3 ^ M1.b) * y1 + M1.c) / step1
  -- Находим единственный множитель m ∈ {0 .. 2^K - 1}, склеивающий выход u1 с остатком y2 (mod 2^K)
  let rec findM (m fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | f + 1 =>
        if (c1Out + (3 ^ M1.b) * m) % mod2 == y2 % mod2 then some m
        else findM (m + 1) f
  match findM 0 (mod2 + 1) with
  | none => none
  | some m =>
      let prod := M2.mul M1
      if prod.isContracting then
        none -- выродилось в поглощающий ноль 0 (Сток)!
      else
        some (y1 + step1 * m, prod)

/-- Вычисляет минимальный дефект резонанса цикла $\delta_{\text{cycle}} = C \bmod |2^a - 3^b|$ -/
private def minSemigroupCycleDefect (elems : List (Nat × ScaleAffMat)) : Nat :=
  elems.foldl (fun best (_, M) =>
    let p2 := 2 ^ M.a
    let p3 := 3 ^ M.b
    let diff := if p3 > p2 then p3 - p2 else p2 - p3
    let defect := if diff == 0 then 0 else M.c % diff
    if best == 0 || (defect > 0 && defect < best) then defect else best) 0

/-- Зонд перемножения матриц-генераторов полугруппы на глубины $r = 1 \dots maxR$
    с трекингом вырождения в поглощающий ноль $\mathbf{0}$ и детектором циклов -/
def inspectMatrixSemigroup (K : Nat := 6) (maxR : Nat := 3) : IO Unit := do
  let gens := buildGenerators K
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" МАТРИЧНАЯ ПОЛУГРУППА ScaleAffMat (окно K = {K}, генераторов |Σ_{K}| = {gens.length})"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  let rec go (r : Nat) (curLayer : List (Nat × ScaleAffMat)) : IO Unit := do
    if r > maxR then pure ()
    else
      let totPairs := curLayer.length * gens.length
      let aliveCnt := curLayer.length
      let totSpace := 2 ^ (r * K - 1)
      let pct := if totSpace == 0 then 0 else (10000 * aliveCnt) / totSpace
      let minDef := minSemigroupCycleDefect curLayer
      IO.println s!"  [Степень слова r = {r} | матрица 2×2: (2^{r*K}, 3^S, C)]"
      IO.println s!"    • Живых (ненулевых) матриц : {aliveCnt} / {totSpace} (μ_open = {pct/100}.{if pct%100 < 10 then s!"0{pct%100}" else s!"{pct%100}"}%)"
      IO.println s!"    • Мин. дефект цикла δ_cycle: {minDef}"
      if r < maxR then
        let nextLayer := curLayer.flatMap fun u1 =>
          gens.filterMap fun u2 => multiplyCompatible K u1 u2
        let zeroed := totPairs - nextLayer.length
        IO.println s!"    └─▶ Умножение на Σ_{K}: из {totPairs} произведений обнулено в СТОК (0): {zeroed} ({if totPairs == 0 then 0 else (100 * zeroed) / totPairs}%)"
        go (r + 1) nextLayer
  go 1 gens


/-- Строит полный набор ВСЕХ $2^{K-1}$ масштабных матриц окна $K$ (включая сжимающие матрицы Стока) -/
def buildAllWindowMatrices (K : Nat) : List (Nat × ScaleAffMat) :=
  let totalOdd := 2 ^ (K - 1)
  ((List.range totalOdd).map (fun i => 2 * i + 1)).map fun y =>
    let (cOut, s) := evalWindow K y
    let cShift := (2 ^ K) * cOut - (3 ^ s) * y
    (y, { a := K, b := s, c := cShift })

/-- Зонд ПОЛНОЙ матричной алгебры со Стоком: умножает выжившие матрицы на ВСЕ $2^{K-1}$ матриц окна $K$
    и измеряет точный процент обнуления в поглощающий ноль $\mathbf{0}$ на смешанных переходах -/
def inspectFullAlgebraWithSink (K : Nat := 6) (maxR : Nat := 3) : IO Unit := do
  let fullAlphabet := buildAllWindowMatrices K
  let gens := buildGenerators K
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ПОЛНАЯ МАТРИЧНАЯ АЛГЕБРА СО СТОКОМ (окно K = {K}, полный алфавит = {fullAlphabet.length} матриц)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  let rec go (r : Nat) (curLayer : List (Nat × ScaleAffMat)) : IO Unit := do
    if r > maxR then pure ()
    else
      let totPairs := curLayer.length * fullAlphabet.length
      let aliveCnt := curLayer.length
      let totSpace := 2 ^ (r * K - 1)
      let pct := if totSpace == 0 then 0 else (10000 * aliveCnt) / totSpace
      let minDef := minSemigroupCycleDefect curLayer
      IO.println s!"  [Степень слова r = {r} | горизонт {r * K} тактов]"
      IO.println s!"    • Выжило ненулевых матриц  : {aliveCnt} / {totSpace} (μ_open = {pct/100}.{if pct%100 < 10 then s!"0{pct%100}" else s!"{pct%100}"}%)"
      IO.println s!"    • Мин. дефект цикла δ_cycle: {minDef}"
      if r < maxR then
        let nextLayer := curLayer.flatMap fun u1 =>
          fullAlphabet.filterMap fun u2 => multiplyCompatible K u1 u2
        let zeroed := totPairs - nextLayer.length
        IO.println s!"    └─▶ Умножение на полный алфавит ({fullAlphabet.length}): из {totPairs} произведений обнулено в 0: {zeroed} ({if totPairs == 0 then 0 else (100 * zeroed) / totPairs}%)"
        go (r + 1) nextLayer
  go 1 gens

def run : IO Unit := do
  -- inspectMatrixSemigroup 4 4
  -- inspectMatrixSemigroup 6 3

  -- inspectMatrixSemigroup 7 4
  -- inspectMatrixSemigroup 7 3

  -- inspectMatrixSemigroup 4 3
  --inspectMatrixSemigroup 4 6
  -- inspectFullAlgebraWithSink 6 1
  -- inspectFullAlgebraWithSink 6 2
  -- inspectFullAlgebraWithSink 6 3
  -- inspectFullAlgebraWithSink 4 6
  -- inspectFullAlgebraWithSink 5 5
  inspectFullAlgebraWithSink 6 4
  --inspectFullAlgebraWithSink 7 3

end CollatzRemake.q00__HyperCollatz.f080t__MatrixSemigroup
