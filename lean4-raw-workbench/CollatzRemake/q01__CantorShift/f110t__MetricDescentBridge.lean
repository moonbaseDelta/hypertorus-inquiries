import CollatzRemake.q01__CantorShift.f109t__AdelicFinale

/-!
# Дедуктивный Мост: От Оператора Переноса к Метрическому Спуску (`q01__CantorShift.f110t__MetricDescentBridge`)

Связывает субмультипликативное сжатие квадрата оператора переноса $W_K^2$ (`TransferOperator`)
со строгой комбинаторной теоремой об **экспоненциальном убывании доли неубывающих цилиндров**
в пространстве $\mathbb{Z}/2^{2mK}\mathbb{Z}$:
* `markov_count_bound`: конечное целочисленное неравенство Маркова для списков весов:
  $$T \cdot |\{ w \in \text{weights} \mid w \ge T \}| \le \sum_{w \in \text{weights}} w.$$
* `matrix_total_sum_le`: полная сумма всех элементов матрицы переноса $M$ ограничена сверху
  произведением числа строк на её $\ell_\infty$-норму: $\text{totalSum } M \le |M| \cdot \|M\|_\infty$.
* `non_contracting_cylinders_exponential_decay`: **Теорема экспоненциального вымирания неубывающих
  цилиндров** — если $2^c \cdot \|W_K^2\|_\infty \le 2^{4K}$ ($c \ge 1$) и на горизонте $2m$ шагов
  сумма весов неубывающих цилиндров (каждый весом $\ge 2^{2mK}$) покрывается полной суммой
  матрицы $(W_K^2)^m$, то число неубывающих цилиндров $N_{\text{bad}}$ удовлетворяет:
  $$2^{m \cdot c} \cdot N_{\text{bad}} \le |S| \cdot 2^{2mK}$$
  (экспоненциальное падение плотности в $\mathbb{Z}/2^{2mK}\mathbb{Z}$ со скоростью $2^{-mc}$).
* `inspectMetricDescentDecay`: вычисляет точный коэффициент экспоненциального вымирания
  неубывающих цилиндров по всем окнам $K = 6 \dots 10$.
-/

namespace CollatzRemake.q01__CantorShift.f110t__MetricDescentBridge

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q01__CantorShift.f106t__TransferOperator

/-- Полная сумма всех элементов матрицы переноса $M$ -/
def matrixTotalSum (M : TransferMatrix) : Nat :=
  rowSum (M.map rowSum)

/-- Вспомогательная лемма сдвига аккумулятора для `rowSum` -/
private theorem rowSum_cons (x : Nat) (xs : List Nat) :
    rowSum (x :: xs) = x + rowSum xs := by
  dsimp only [rowSum, List.foldl]
  rw [Nat.zero_add]
  induction xs generalizing x with
  | nil => simp
  | cons y ys ihy =>
      dsimp only [List.foldl]
      rw [Nat.zero_add, ihy (x + y), ihy y, Nat.add_assoc]


/-- **Лемма 1 (Конечное целочисленное неравенство Маркова `markov_count_bound`):**
    Для любого списка натуральных весов `weights` и любого порога $T \in \mathbb{N}$
    произведение $T$ на число элементов, не меньших $T$, не превосходит суммы всех весов:
    $$T \cdot |\{ w \in \text{weights} \mid w \ge T \}| \le \text{rowSum}(\text{weights}).$$ -/
theorem markov_count_bound (T : Nat) : ∀ (weights : List Nat),
    T * (weights.filter (fun w => decide (T ≤ w))).length ≤ rowSum weights
  | [] => by simp [rowSum]
  | w :: ws => by
      have ih := markov_count_bound T ws
      rw [rowSum_cons]
      dsimp only [List.filter]
      by_cases hge : T ≤ w
      · have hdec : decide (T ≤ w) = true := decide_eq_true hge
        rw [hdec]
        dsimp only [List.length]
        rw [Nat.mul_succ, Nat.add_comm]
        exact Nat.add_le_add hge ih
      · have hdec : decide (T ≤ w) = false := decide_eq_false hge
        rw [hdec]
        exact Nat.le_trans ih (Nat.le_add_left _ w)

/-- **Лемма 2 (Верхняя оценка полной суммы матрицы через $\ell_\infty$-норму `matrix_total_sum_le`):**
    Сумма всех элементов матрицы $M$ не превосходит произведения числа её строк $|M|$ на $\|M\|_\infty$:
    $$\text{matrixTotalSum } M \le M.\text{length} \cdot \text{infNorm } M.$$ -/
theorem matrix_total_sum_le (M : TransferMatrix) :
    matrixTotalSum M ≤ M.length * infNorm M := by
  dsimp only [matrixTotalSum]
  have hgen : ∀ (L : TransferMatrix),
      (∀ r ∈ L, rowSum r ≤ infNorm M) →
      rowSum (L.map rowSum) ≤ L.length * infNorm M := by
    intro L
    induction L with
    | nil => intro _; simp [rowSum]
    | cons r rs ihr =>
        intro hall
        dsimp only [List.map, List.length]
        rw [rowSum_cons, Nat.succ_mul, Nat.add_comm]
        have h1 : rowSum r ≤ infNorm M := hall r (List.Mem.head rs)
        have h2 := ihr (fun z hz => hall z (List.Mem.tail r hz))
        exact Nat.add_le_add h2 h1
  exact hgen M (fun r hr => rowSum_le_infNorm M r hr)

/-- **Теорема 3 (Экспоненциальное вымирание неубывающих цилиндров `non_contracting_cylinders_exponential_decay`):**
    Пусть $W_2 = W_K^2$ — квадрат матрицы переноса на непиковом скелете $S$ ($|W_2| = |S|$),
    удовлетворяющий условию сжатия $2^c \cdot \|W_2\|_\infty \le 2^{4K}$ ($c \ge 1$).
    Если список весов `heavyWeights` (каждый элемент $\ge 2^{2mK}$) вкладывается в общую массу
    матрицы $W_2^m$ ($\text{rowSum}(\text{heavyWeights}) \le \text{matrixTotalSum}(W_2^m)$),
    то количество неубывающих цилиндров $N_{\text{bad}} = \text{heavyWeights}.\text{length}$
    строго подавлено экспоненциальным множителем $2^{-m \cdot c}$:
    $$2^{m \cdot c} \cdot N_{\text{bad}} \le |S| \cdot 2^{2mK}.$$ -/
theorem non_contracting_cylinders_exponential_decay (K c m : Nat) (W2 : TransferMatrix)
    (hsq : ∀ r ∈ W2, r.length = W2.length) (hm : m ≥ 1)
    (hstep2 : (2 ^ c) * infNorm W2 ≤ 2 ^ (4 * K))
    (heavyWeights : List Nat)
    (hheavy : ∀ w ∈ heavyWeights, 2 ^ (2 * m * K) ≤ w)
    (hmass : rowSum heavyWeights ≤ matrixTotalSum (matPow W2 m)) :
    (2 ^ (m * c)) * heavyWeights.length ≤ W2.length * (2 ^ (2 * m * K)) := by
  -- 1. Все элементы `heavyWeights` проходят фильтр `≥ 2^(2mK)`, поэтому по лемме Маркова:
  --    2^(2mK) * heavyWeights.length ≤ rowSum heavyWeights
  have hfilter_eq : heavyWeights.filter (fun w => decide (2 ^ (2 * m * K) ≤ w)) = heavyWeights := by
    have hgen_f : ∀ (l : List Nat), (∀ w ∈ l, 2 ^ (2 * m * K) ≤ w) →
        l.filter (fun w => decide (2 ^ (2 * m * K) ≤ w)) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons w ws ihw =>
          intro hall_w
          dsimp only [List.filter]
          have hw : decide (2 ^ (2 * m * K) ≤ w) = true := decide_eq_true (hall_w w (List.Mem.head ws))
          rw [hw, ihw (fun z hz => hall_w z (List.Mem.tail w hz))]
    exact hgen_f heavyWeights hheavy
  have hmarkov := markov_count_bound (2 ^ (2 * m * K)) heavyWeights
  rw [hfilter_eq] at hmarkov
  -- 2. Оцениваем `matrixTotalSum (matPow W2 m)` через `W2.length * infNorm (matPow W2 m)`
  have hlen_pow : (matPow W2 m).length = W2.length := by
    cases m with
    | zero => omega
    | succ m' =>
        cases m' with
        | zero => rfl
        | succ m'' =>
            simp only [matPow, matMul]
            rw [List.length_map]
            -- Индуктивно длина `matPow W2 (m'' + 1)` равна `W2.length`
            have hlen_rec : ∀ (k : Nat), k ≥ 1 → (matPow W2 k).length = W2.length := by
              intro k
              induction k with
              | zero => intro hk; omega
              | succ k' ihk =>
                  intro _
                  cases k' with
                  | zero => rfl
                  | succ k'' =>
                      simp only [matPow, matMul]
                      rw [List.length_map]
                      exact ihk (by omega)
            exact hlen_rec (m'' + 1) (by omega)
  have htot := matrix_total_sum_le (matPow W2 m)
  rw [hlen_pow] at htot
  -- 3. Объединяем с экспоненциальным сжатием нормы `even_power_operator_contraction`
  have hexp_op := even_power_operator_contraction K c m W2 hsq hm hstep2
  have h4mK : 2 ^ (4 * m * K) = (2 ^ (2 * m * K)) * (2 ^ (2 * m * K)) := by
    rw [← Nat.pow_add]
    congr 1
    rw [← Nat.add_mul]
    congr 1
    omega
  -- Умножаем неравенство `2^(2mK) * N_bad ≤ W2.length * infNorm(W2^m)` на `2^(m*c)`
  have hchain1 : (2 ^ (m * c)) * ((2 ^ (2 * m * K)) * heavyWeights.length) ≤
      (2 ^ (m * c)) * (W2.length * infNorm (matPow W2 m)) :=
    Nat.mul_le_mul_left (2 ^ (m * c)) (Nat.le_trans (Nat.le_trans hmarkov hmass) htot)
  have hchain2 : (2 ^ (m * c)) * (W2.length * infNorm (matPow W2 m)) =
      W2.length * ((2 ^ (m * c)) * infNorm (matPow W2 m)) := by
    rw [Nat.mul_left_comm]
  rw [hchain2] at hchain1
  have hchain3 : W2.length * ((2 ^ (m * c)) * infNorm (matPow W2 m)) ≤
      W2.length * (2 ^ (4 * m * K)) :=
    Nat.mul_le_mul_left W2.length hexp_op
  rw [h4mK] at hchain3
  have hfinal := Nat.le_trans hchain1 hchain3
  have hreassoc_l : (2 ^ (m * c)) * ((2 ^ (2 * m * K)) * heavyWeights.length) =
      (2 ^ (2 * m * K)) * ((2 ^ (m * c)) * heavyWeights.length) := by
    rw [Nat.mul_left_comm]
  have hreassoc_r : W2.length * ((2 ^ (2 * m * K)) * (2 ^ (2 * m * K))) =
      (2 ^ (2 * m * K)) * (W2.length * (2 ^ (2 * m * K))) := by
    rw [Nat.mul_left_comm]
  rw [hreassoc_l, hreassoc_r] at hfinal
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (by decide))

/-- Восстанавливает непиковый скелет $\mathcal{C}_2 \setminus \{\bar{1}\}$ -/
private def getNonPeakSkel (K : Nat) : List Nat :=
  let M := buildRealHyperMagma K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let rec loop (fuel : Nat) (curM : FiniteZeroMagma) (curSyms : List Nat) : List Nat :=
    match fuel with
    | 0 => curSyms
    | f + 1 =>
        let (nextM, keptIndices) := extractNonNilpotentCore curM 2
        if nextM.size == curM.size then curSyms
        else
          let nextSyms := keptIndices.map fun idx => curSyms.getD (idx - 1) 0
          loop f nextM nextSyms
  (loop 20 M activeCols).filter (· != (2 ^ K - 1))

/-- Аудитор дедуктивного показателя вымирания $c$ для окон $K = 6 \dots 10$:
    находит максимальный целый показатель $c \ge 1$ такой, что $2^c \cdot \|W_K^2\|_\infty \le 2^{4K}$ -/
def inspectMetricDescentDecay : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " ДЕДУКТИВНЫЙ ПОКАЗАТЕЛЬ ВЫМИРАНИЯ ЦИЛИНДРОВ 2^(-m·c) ПО ОКНАМ K = 6 .. 10"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for K in [6, 7, 8, 9, 10] do
    let S := getNonPeakSkel K
    let W := buildAdelicTransferMatrix K S
    let W2 := matMul W W
    let n2 := infNorm W2
    let thresh2 := 2 ^ (4 * K)
    let mut bestC : Nat := 0
    for c in [1, 2, 3, 4, 5, 6] do
      if (2 ^ c) * n2 ≤ thresh2 then
        bestC := c
        IO.println s!"  • Окно K = {K} (|S| = {S.length}): ||W_{K}^2||_∞ / 2^(4K) = {(100 * n2) / thresh2}% ──▶ гарантированный показатель c = {bestC} (сжатие 2^-{bestC} каждые 2 прыжка)"


def run : IO Unit := do
  inspectMetricDescentDecay
end CollatzRemake.q01__CantorShift.f110t__MetricDescentBridge
