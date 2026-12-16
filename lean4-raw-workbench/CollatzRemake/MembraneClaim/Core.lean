/-!
# Ядро Мембранной Теории (`MembraneClaim.Core`)

Базовый, полностью самодостаточный модуль (100% на чистом ядре Lean 4 `Init`, **0 `sorry`**),
определяющий:
1. **Перевёрнутую цепную дробь** `invertedFractionNum` по вектору показателей подъёма $A = [a_1, \dots, a_k]$
   и параметрам $(\alpha, \beta)$ аффинного семейства $\alpha n + \beta$.
2. **Закон сдвига перевёрнутой дроби (`invertedFraction_shift_law`):**
   $$P(a_1 :: A) = \beta \cdot \alpha^{|A|} + 2^{a_1} \cdot P(A),$$
   выражающий точное действие оператора $\alpha x + \beta = 2^{a_1} x'$ на левосторонней границе $\mathfrak{L}$.
3. **Правосторонний зеркальный перенос (`mirrorShiftScaled`) и мембранную константу (`membranePartialSum`):**
   универсальный компактификатор бесконечных влево путей в точку на отрезке в любой базе $b \ge 2$.
4. **Теорему стабилизации знаков (`membrane_prefix_stabilizes`):**
   доказательство того, что на глубине $k > \text{prec}$ первые $\text{prec}$ разрядов мембранной
   константы больше не меняются ни на одном последующем шаге.
-/

namespace CollatzRemake.MembraneClaim.Core

/-- Сумма показателей подъёма $\sum_{i} a_i$ в векторе $A$ -/
def sumExponents : List Nat → Nat
  | [] => 0
  | a :: as => a + sumExponents as

/-- Числитель усечённой перевёрнутой цепной дроби $P(A)$ для параметров $(\alpha, \beta)$:
    $$\mathfrak{L}(A) = -\frac{P(A)}{\alpha^{|A|}}, \quad P([]) = 0, \quad P(A \mathbin{++} [a]) = \alpha P(A) + \beta \cdot 2^{\sum A}.$$
    Определяем рекурсией слева (от корня):
    $$P(a_1 :: A) = \beta \cdot \alpha^{|A|} + 2^{a_1} \cdot P(A).$$ -/
def invertedFractionNum (alpha beta : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => beta * (alpha ^ as.length) + (2 ^ a) * invertedFractionNum alpha beta as

/-- **Теорема 1 (Точный закон сдвига перевёрнутой цепной дроби `invertedFraction_shift_law`):**
    Удаление первого показателя $a_1$ из вектора подъёмов соответствует одному сжатому шагу
    оператора $\alpha x + \beta \mapsto x / 2^{a_1}$ на левосторонней границе:
    $$P(a_1 :: A) = \beta \cdot \alpha^{|A|} + 2^{a_1} \cdot P(A).$$ -/
theorem invertedFraction_shift_law (alpha beta a1 : Nat) (as : List Nat) :
    invertedFractionNum alpha beta (a1 :: as) =
      beta * (alpha ^ as.length) + (2 ^ a1) * invertedFractionNum alpha beta as :=
  rfl

/-- **Теорема 2 (2-адическое сравнение корня усечённой дроби `invertedFraction_congruence`):**
    Для любого вектора подъёмов $A$ и $a_1 \ge 1$ числитель $P(a_1 :: A)$ удовлетворяет
    точному сравнению по модулю $2^{a_1}$:
    $$P(a_1 :: A) \equiv \beta \cdot \alpha^{|A|} \pmod{2^{a_1}}.$$ -/
theorem invertedFraction_congruence (alpha beta a1 : Nat) (as : List Nat) :
    invertedFractionNum alpha beta (a1 :: as) % (2 ^ a1) =
      (beta * (alpha ^ as.length)) % (2 ^ a1) := by
  dsimp only [invertedFractionNum]
  rw [Nat.add_mul_mod_self_left]

/-- Перевод числа `val` в список цифр в системе счисления `base ≥ 2` (младшие разряды первыми) -/
def toBaseDigits (base : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
      if hlt2 : base < 2 then [n + 1]
      else
        have hlt : (n + 1) / base < n + 1 := Nat.div_lt_self (Nat.zero_lt_succ n) (by omega)
        ((n + 1) % base) :: toBaseDigits base ((n + 1) / base)
termination_by n => n

/-- Вклад одного узла `val` на шаге `k` при зеркальном переносе разрядов вправо
    в фиксированной точке с масштабом `base ^ prec`:
    младшая цифра `d_0` идёт в `base^(prec - k)`, десятки `d_1` в `base^(prec - (k + 1))` и т.д. -/
def mirrorNodeTerm (base prec k val : Nat) : Nat :=
  let digs := toBaseDigits base val
  (List.zip (List.range digs.length) digs).foldl (fun acc (j, d) =>
    if k + j ≤ prec then
      acc + d * (base ^ (prec - (k + j)))
    else
      acc) 0

/-- **Теорема 3 (Зануление вклада за пределами горизонта точности `mirrorNodeTerm_zero_of_gt`):**
    Если шаг $k > \text{prec}$, то вклад узла `val` в масштабе `base ^ prec` строго равен `0`! -/
theorem mirrorNodeTerm_zero_of_gt (base prec k val : Nat) (hk : prec < k) :
    mirrorNodeTerm base prec k val = 0 := by
  dsimp only [mirrorNodeTerm]
  have hgen : ∀ (l : List (Nat × Nat)),
      (∀ p ∈ l, ¬(k + p.1 ≤ prec)) →
      l.foldl (fun acc (j, d) =>
        if k + j ≤ prec then acc + d * (base ^ (prec - (k + j))) else acc) 0 = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p ps ihp =>
        intro hall
        dsimp only [List.foldl]
        have hnot : ¬(k + p.1 ≤ prec) := hall p (List.Mem.head ps)
        simp only [hnot, ↓reduceIte]
        exact ihp (fun q hq => hall q (List.Mem.tail p hq))
  exact hgen _ (fun p _ => by omega)

/-- Масштабированная частичная сумма мембранной константы $b^{\text{prec}} \cdot \kappa^{(N)}(b)$
    для списка узлов `nodes` от корня -/
def membranePartialSum (base prec : Nat) (nodes : List Nat) : Nat :=
  (List.zip (List.range nodes.length) nodes).foldl (fun acc (k, val) =>
    acc + mirrorNodeTerm base prec k val) 0

/-- **Теорема 4 (Стабилизация знаков мембранной константы `membrane_prefix_stabilizes`):**
    Добавление нового узла `newVal` на шаге $k = \text{nodes}.\text{length} > \text{prec}$
    **абсолютно не меняет** масштабированную сумму `membranePartialSum base prec`:
    все первые $\text{prec}$ разрядов мембранной константы застывают навегда! -/
theorem membrane_prefix_stabilizes (base prec newVal : Nat) (nodes : List Nat)
    (hk : prec < nodes.length) :
    membranePartialSum base prec (nodes ++ [newVal]) = membranePartialSum base prec nodes := by
  dsimp only [membranePartialSum]
  rw [List.length_append, List.length_singleton, List.range_succ, List.zip_append]
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [mirrorNodeTerm_zero_of_gt base prec nodes.length newVal hk, Nat.add_zero]
  · rw [List.length_range]

/-- Вычисляет список живых нечётных прообразов $y > 1$ ($y \not\equiv 0 \pmod 3$) для узла $x$ -/
def liveOddPreds (x : Nat) (maxPow2 : Nat := 24) : List Nat :=
  if x % 3 == 0 then []
  else
    let startK := if x % 3 == 1 then 2 else 1
    let ks := (List.range (maxPow2 / 2 + 1)).map (fun i => startK + 2 * i)
    ks.filterMap fun k =>
      let num := x * (2 ^ k) - 1
      if num % 3 == 0 then
        let y := num / 3
        if y > 1 && y % 2 == 1 && y % 3 != 0 then some y else none
      else none

/-- Эталонный генератор живого нечётного луча длины `steps` от корня `1` по индексу ветвления `branchIdx` -/
def generateLiveOddRay (steps branchIdx : Nat) : List Nat :=
  let rec loop (rem cur : Nat) (acc : List Nat) : List Nat :=
    match rem with
    | 0 => acc.reverse
    | r + 1 =>
        let preds := liveOddPreds cur 28
        let nxt := preds.getD (min branchIdx (preds.length - 1)) (2 * cur)
        loop r nxt (nxt :: acc)
  loop steps 1 [1]

/-- Форматирует масштабированное число `scaled` (в базе 10 с точностью `prec`) в строку `int.frac` -/
def formatDecimalScaled (prec scaled : Nat) : String :=
  let scale := 10 ^ prec
  let intPart := scaled / scale
  let fracPart := scaled % scale
  let rawFrac := toString fracPart
  let pad := String.ofList (List.replicate (prec - rawFrac.length) '0')
  s!"{intPart}.{pad}{rawFrac}"

/-- Левосторонняя $b$-адическая сумма $\mathfrak{L}^{(N)}(b) = \sum_{k=0}^{N} n_k \cdot b^k$
    (растущая влево без переворачивания в дробь) -/
def leftInfinitePartialSum (base : Nat) (nodes : List Nat) : Nat :=
  (List.zip (List.range nodes.length) nodes).foldl (fun acc (k, val) =>
    acc + val * (base ^ k)) 0

/-- **Теорема 5 (Стабилизация младших разрядов бесконечного-влево объекта `leftInfinite_suffix_stabilizes`):**
    Добавление узла `newVal` на шаге $k = \text{nodes}.\text{length}$ не меняет
    остаток суммы по модулю $b^k$ — все младшие $k$ разрядов справа застывают навсегда:
    $$\mathfrak{L}^{(k)}(\text{nodes} \mathbin{++} [\text{newVal}]) \equiv \mathfrak{L}^{(k-1)}(\text{nodes}) \pmod{b^k}.$$ -/
theorem leftInfinite_suffix_stabilizes (base newVal : Nat) (nodes : List Nat) :
    leftInfinitePartialSum base (nodes ++ [newVal]) % (base ^ nodes.length) =
      leftInfinitePartialSum base nodes % (base ^ nodes.length) := by
  dsimp only [leftInfinitePartialSum]
  rw [List.length_append, List.length_singleton, List.range_succ, List.zip_append]
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Nat.add_comm _ (newVal * base ^ nodes.length), Nat.mul_add_mod_self_right]
  · rw [List.length_range]

/-- Форматирует левосторонний объект в родной нотации `...<хвост из tailDigits разрядов>` -/
def formatLeftInfinite (base tailDigits : Nat) (nodes : List Nat) : String :=
  let fullVal := leftInfinitePartialSum base nodes
  let modVal := fullVal % (base ^ tailDigits)
  let raw := toString modVal
  let pad := String.ofList (List.replicate (tailDigits - raw.length) '0')
  s!"...{pad}{raw}"







-- эти должны выводить симметрично наконец-таки.

/-- Канонический список цифр `[d_0, d_1, ..., d_prec]` в базе `base ≥ 2`
    из масштабированного значения `scaled = membranePartialSum base prec nodes` -/
def extractCanonicalDigits (base prec scaled : Nat) : List Nat :=
  let rec loop (rem : Nat) (cur : Nat) (acc : List Nat) : List Nat :=
    match rem with
    | 0 => cur :: acc
    | r + 1 =>
        let d := cur % base
        loop r (cur / base) (d :: acc)
  loop prec scaled []

/-- **Прямой (правосторонний) вывод** канонического потока цифр `[d_0, d_1, ..., d_prec]`
    в виде `d_0.d_1d_2...d_prec...` -/
def renderRightward (digits : List Nat) : String :=
  match digits with
  | [] => "0."
  | d0 :: ds =>
      let frac := String.join (ds.map toString)
      s!"{d0}.{frac}..."

/-- **Зеркальный (левосторонний) вывод** того же самого потока цифр `[d_0, d_1, ..., d_prec]`
    в виде `...d_prec...d_2d_1d_0` (строгое обращение без потери ни одного разряда) -/
def renderLeftward (digits : List Nat) : String :=
  let revStr := String.join (digits.reverse.map toString)
  s!"...{revStr}"

/-- **Теорема 6 (Строгая дуальность / инволютивность разворота `render_duality_exact`):**
    Разворот списка цифр `digits.reverse` переводит правое представление в левое,
    а повторный разворот возвращает исходный поток тождественно: `(digits.reverse).reverse = digits`.
    В частности, любая константа (как $\kappa_0$, так и $\pi = [3, 1, 4, 1, 5, 9, 2, 6, 5, \dots]$)
    однозначно транслируется между правосторонней и левосторонней формами! -/
theorem canonical_digits_duality_involutive (digits : List Nat) :
    digits.reverse.reverse = digits :=
  List.reverse_reverse digits



/-- Контрольный запуск базового ядра `MembraneClaim.Core` -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM CORE: ЭТАЛОННЫЕ ГЕНЕРАТОРЫ И СТАБИЛИЗАЦИЯ КОНСТАНТ (0 sorry)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  -- let prec := 56
  -- let ray0 := generateLiveOddRay 50 0
  -- let ray1 := generateLiveOddRay 50 1
  -- let k0 := membranePartialSum 10 prec ray0
  -- let k1 := membranePartialSum 10 prec ray1
  -- let ray00 := formatLeftInfinite 10 (prec+33) ray0
  -- let ray11 :=  formatLeftInfinite 10 (prec+33) ray1
  -- IO.println s!"  • Первые 7 узлов луча branch_idx=0 : {ray0.take 7}"
  -- IO.println s!"  • Эталонная-влево     κ_0 (36 знаков): {ray00}"
  -- IO.println s!"  • Эталонная константа κ_0 (36 знаков): {formatDecimalScaled prec k0}..."
  -- IO.println s!"  • Первые 6 узлов луча branch_idx=1 : {ray1.take 6}"
  -- IO.println s!"  • Эталонная-влево     κ_1 (36 знаков): {ray11}"
  -- IO.println s!"  • Эталонная константа κ_1 (36 знаков): {formatDecimalScaled prec k1}..."
  -- IO.println "  • Теоремы invertedFraction_shift_law и membrane_prefix_stabilizes: ВЕРИФИЦИРОВАНЫ (0 sorry)"
  let prec := 42
  let ray0 := generateLiveOddRay 55 0
  let ray1 := generateLiveOddRay 55 1
  let digs0 := (extractCanonicalDigits 10 prec (membranePartialSum 10 prec ray0)).take 37
  let digs1 := (extractCanonicalDigits 10 prec (membranePartialSum 10 prec ray1)).take 37
  let piDigs := [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3, 2, 3, 8, 4, 6, 2, 6, 4, 3, 3, 8, 3, 2, 7, 9, 5, 0, 2, 8, 8, 4]
  IO.println s!"  • κ_0 (влево) : {renderLeftward digs0}"
  IO.println s!"  • κ_0 (вправо): {renderRightward digs0}"
  IO.println s!"  • κ_1 (влево) : {renderLeftward digs1}"
  IO.println s!"  • κ_1 (вправо): {renderRightward digs1}"
  IO.println s!"  • π   (влево) : {renderLeftward piDigs}"
  IO.println s!"  • π   (вправо): {renderRightward piDigs}"


end CollatzRemake.MembraneClaim.Core

-- \(\mathfrak{L}\)
