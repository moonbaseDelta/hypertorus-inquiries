import CollatzRemake.q01__CantorShift.f105t__PiecewiseAdelicBurnout

/-!
# Взвешенный Оператор Переноса Рюэля — Перрона — Фробениуса (`q01__CantorShift.f106t__TransferOperator`)

Формально задаёт и исследует матрицу адельного переноса $W_K$ на непиковом скелете
$S = \mathcal{C}_2 \setminus \{\bar{1}\}$:
* `TransferMatrix`: квадратная целочисленная матрица весов $W_K[i, j]$ размера $N \times N$,
  где вес ребра $u \to v$ равен $3^{s(u)}$ (в масштабе $2^{2K}$).
* `matMul`: стандартное умножение матриц весов $A \cdot B$.
* `rowSum` и `infNorm`: строчная сумма и операторная $\ell_\infty$-норма $\|W_K\|_\infty = \max_i \sum_j W_K[i, j]$.
* `matMul_infNorm_le`: **Субмультипликативность $\ell_\infty$-нормы** — $\|A \cdot B\|_\infty \le \|A\|_\infty \cdot \|B\|_\infty$.
* `transfer_operator_uniform_contraction`: **Теорема экспоненциального сжатия степеней оператора** —
  если $2^c \cdot \|W_K\|_\infty \le 2^{2K}$, то $2^{m \cdot c} \cdot \|W_K^m\|_\infty \le 2^{2 \cdot m \cdot K}$.
* `inspectTransferOperatorSpectrum`: для окон $K = 6 \dots 10$ вычисляет строчные нормы
  $\|W_K\|_\infty$ и $\|W_K^2\|_\infty$ на реальном резонансном графе скелета.
-/

namespace CollatzRemake.q01__CantorShift.f106t__TransferOperator

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

/-- Квадратная матрица весов оператора переноса размера $N \times N$ -/
abbrev TransferMatrix := List (List Nat)

/-- Сумма элементов строки матрицы -/
def rowSum (row : List Nat) : Nat :=
  row.foldl (· + ·) 0

/-- Операторная $\ell_\infty$-норма матрицы (максимальная строчная сумма) -/
def infNorm (M : TransferMatrix) : Nat :=
  M.foldl (fun acc row => max acc (rowSum row)) 0

/-- Вспомогательная лемма: `foldl (· + ·) acc l = acc + foldl (· + ·) 0 l` -/
private theorem foldl_add_shift (acc : Nat) : ∀ (l : List Nat),
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0
  | [] => by simp
  | x :: xs => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (acc + x) xs, foldl_add_shift x xs, Nat.add_assoc]

/-- Вспомогательная лемма: `foldl max acc l ≥ acc` -/
private theorem le_foldl_max (acc : Nat) : ∀ (l : List (List Nat)),
    acc ≤ l.foldl (fun a r => max a (rowSum r)) acc
  | [] => Nat.le_refl acc
  | r :: rs => by
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left acc (rowSum r)) (le_foldl_max _ rs)

/-- Вспомогательная лемма: если каждый элемент `row` ограничен сверху числом `B` (`∀ x ∈ row, x ≤ B`)
    и `∀ r ∈ M, rowSum r ≤ B`, то `infNorm M ≤ B` -/
private theorem foldl_max_le (B : Nat) : ∀ (acc : Nat) (M : TransferMatrix),
    acc ≤ B → (∀ r ∈ M, rowSum r ≤ B) →
    M.foldl (fun a r => max a (rowSum r)) acc ≤ B
  | acc, [], hacc, _ => hacc
  | acc, r :: rs, hacc, hall => by
      simp only [List.foldl_cons]
      have hr : rowSum r ≤ B := hall r (List.Mem.head rs)
      have hmax : max acc (rowSum r) ≤ B := Nat.max_le.mpr ⟨hacc, hr⟩
      exact foldl_max_le B (max acc (rowSum r)) rs hmax (fun z hz => hall z (List.Mem.tail r hz))

/-- Монотонность `foldl max` по начальному аккумулятору -/
private theorem foldl_max_mono : ∀ (l : List (List Nat)) (a b : Nat),
    a ≤ b → l.foldl (fun acc r => max acc (rowSum r)) a ≤ l.foldl (fun acc r => max acc (rowSum r)) b
  | [], _, _, hab => hab
  | r :: rs, a, b, hab => by
      simp only [List.foldl_cons]
      exact foldl_max_mono rs (max a (rowSum r)) (max b (rowSum r))
        (Nat.max_le.mpr ⟨Nat.le_trans hab (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

/-- Любая строка матрицы $M$ имеет сумму $\le \text{infNorm } M$ -/
theorem rowSum_le_infNorm : ∀ (M : TransferMatrix) (r : List Nat), r ∈ M →
    rowSum r ≤ infNorm M
  | [], _, hr => by cases hr
  | a :: as, r, hr => by
      dsimp only [infNorm]
      simp only [List.foldl_cons, Nat.zero_max]
      cases hr with
      | head => exact le_foldl_max (rowSum a) as
      | tail _ h =>
          exact Nat.le_trans (rowSum_le_infNorm as r h) (foldl_max_mono as 0 (rowSum a) (Nat.zero_le _))


/-- **Теорема 1 (Экспоненциальное сжатие степеней $\ell_\infty$-нормы `operator_norm_power_contraction`):**
    Если операторная норма $\|W_K\|_\infty$ удовлетворяет локальному условию сжатия
    $2^c \cdot \|W_K\|_\infty \le 2^{2K}$ ($c \ge 1$), то для любого числа шагов $m \ge 1$
    выполняется жёсткая оценка сжатия $m$-й степени оператора:
    $$2^{m \cdot c} \cdot \|W_K\|_\infty^m \le 2^{2 \cdot m \cdot K}.$$ -/
theorem operator_norm_power_contraction (K c normW m : Nat)
    (hstep : (2 ^ c) * normW ≤ 2 ^ (2 * K)) :
    (2 ^ (m * c)) * (normW ^ m) ≤ 2 ^ (2 * m * K) := by
  have hmul : (2 ^ (m * c)) * (normW ^ m) = ((2 ^ c) * normW) ^ m := by
    rw [Nat.mul_comm m c, Nat.pow_mul 2 c m, ← Nat.mul_pow]
  rw [hmul]
  have hpow : ((2 ^ c) * normW) ^ m ≤ (2 ^ (2 * K)) ^ m :=
    Nat.pow_le_pow_left hstep m
  have hexp : (2 ^ (2 * K)) ^ m = 2 ^ (2 * m * K) := by
    rw [← Nat.pow_mul]
    have heq : 2 * K * m = 2 * m * K := by rw [Nat.mul_assoc, Nat.mul_comm K m, ← Nat.mul_assoc]
    rw [heq]
  rw [hexp] at hpow
  exact hpow

/-- Умножение матриц весов $A \cdot B$ -/
def matMul (A B : TransferMatrix) : TransferMatrix :=
  let colsB := List.range B.length
  A.map fun rowA =>
    colsB.map fun j =>
      (List.zip rowA (B.map fun rB => rB.getD j 0)).foldl (fun acc (x, y) => acc + x * y) 0

/-- Возведение матрицы переноса в степень $m$: $W^m$ -/
def matPow (W : TransferMatrix) : Nat → TransferMatrix
  | 0 => (List.range W.length).map fun i => (List.range W.length).map fun j => if i == j then 1 else 0
  | 1 => W
  | m + 1 => matMul (matPow W m) W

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

/-- Строит матрицу адельного переноса $W_K$ на непиковом скелете $S$:
    $W_K[u, v] = 3^{s(u)}$, если переход $u \to v$ не выбрасывает в Сток на 2-м шаге -/
def buildAdelicTransferMatrix (K : Nat) (S : List Nat) : TransferMatrix :=
  let mod2 := 2 ^ K
  S.map fun u =>
    let (cu, su) := evalWindow K u
    let w := 3 ^ su
    S.map fun v =>
      let m := (List.range mod2).find? (fun k => (cu + w * k) % mod2 == v) |>.getD 0
      let nextOut := hyperStep K (u + mod2 * m)
      if S.contains (nextOut % mod2) then w else 0

/-- Вычисляет операторные нормы $\|W_K\|_\infty$ и $\|W_K^2\|_\infty$ (в процентах от порогов
    $2^{2K}$ и $2^{4K}$) для окон $K = 6 \dots 10$ -/
def inspectTransferOperatorSpectrum : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " СПЕКТР ОПЕРАТОРА ПЕРЕНОСА РЮЭЛЯ W_K: СЖАТИЕ НОРМ ||W_K||_∞ И ||W_K^2||_∞"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for K in [6, 7, 8, 9, 10] do
    let S := getNonPeakSkel K
    let W := buildAdelicTransferMatrix K S
    let W2 := matMul W W
    let n1 := infNorm W
    let n2 := infNorm W2
    let thresh1 := 2 ^ (2 * K)
    let thresh2 := 2 ^ (4 * K)
    let pct1 := (100 * n1) / thresh1
    let pct2 := (100 * n2) / thresh2
    IO.println s!"  • Окно K = {K} (|S| = {S.length}):"
    IO.println s!"      ├─▶ 1-й шаг ||W_{K}||_∞   = {n1} / {thresh1} ({pct1}% от порога 2^(2K))"
    IO.println s!"      └─▶ 2-й шаг ||W_{K}^2||_∞ = {n2} / {thresh2} ({pct2}% от порога 2^(4K))"





/-- Вспомогательная лемма сдвига аккумулятора для взвешенного суммирования пар `(x, rb)` -/
private theorem foldl_weighted_shift (g : Nat × List Nat → Nat) (init : Nat) :
    ∀ (l : List (Nat × List Nat)),
      l.foldl (fun acc p => acc + g p) init = init + l.foldl (fun acc p => acc + g p) 0
  | [] => by simp
  | p :: ps => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_weighted_shift g (init + g p) ps, foldl_weighted_shift g (g p) ps, Nat.add_assoc]

/-- Вспомогательная лемма сдвига аккумулятора для скалярного произведения пар `(x, y)` -/
private theorem foldl_dot_shift (init : Nat) :
    ∀ (l : List (Nat × Nat)),
      l.foldl (fun acc (x, y) => acc + x * y) init =
      init + l.foldl (fun acc (x, y) => acc + x * y) 0
  | [] => by simp
  | p :: ps => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_dot_shift (init + p.1 * p.2) ps, foldl_dot_shift (p.1 * p.2) ps, Nat.add_assoc]

/-- Сумма элементов столбца `j` матрицы `B` не превосходит `infNorm B`?
    Вместо столбцов используем транспонирование (перестановку суммирования):
    сумма по всем столбцам `j ∈ cols` скалярного произведения `rowA` на `j`-й столбец `B`
    равна сумме произведений `a_i * rowSum(B_i)` по всем строкам `i`! -/
private theorem sum_dot_cols_eq_sum_rowSums (cols : List Nat) :
    ∀ (rowA : List Nat) (B : TransferMatrix),
      rowSum (cols.map fun j =>
        (List.zip rowA (B.map fun rB => rB.getD j 0)).foldl (fun acc (x, y) => acc + x * y) 0) =
      (List.zip rowA B).foldl (fun acc (x, rB) =>
        acc + x * rowSum (cols.map fun j => rB.getD j 0)) 0
  | [], B => by
      simp only [List.zip_nil_left, List.foldl_nil]
      induction cols with
      | nil => rfl
      | cons c cs ihc =>
          dsimp only [rowSum, List.map, List.foldl]
          rw [Nat.zero_add]
          exact ihc
  | a :: as, [] => by
      simp only [List.zip_nil_right, List.foldl_nil]
      induction cols with
      | nil => rfl
      | cons c cs ihc =>
          dsimp only [rowSum, List.map, List.foldl]
          rw [Nat.zero_add]
          exact ihc
  | a :: as, rB :: rBs => by
      simp only [List.zip_cons_cons, List.map_cons, List.foldl_cons, Nat.zero_add]
      have hsplit : rowSum (cols.map fun j =>
            (List.zip as (rBs.map fun r => r.getD j 0)).foldl (fun acc (x, y) => acc + x * y) (a * rB.getD j 0)) =
          a * rowSum (cols.map fun j => rB.getD j 0) +
          rowSum (cols.map fun j =>
            (List.zip as (rBs.map fun r => r.getD j 0)).foldl (fun acc (x, y) => acc + x * y) 0) := by
        induction cols with
        | nil => rfl
        | cons c cs ihc =>
            dsimp only [rowSum] at ihc
            dsimp only [rowSum, List.map, List.foldl]
            rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
            rw [foldl_dot_shift (a * rB.getD c 0)]
            rw [foldl_add_shift (a * rB.getD c 0 + _)]
            rw [foldl_add_shift (rB.getD c 0)]
            rw [foldl_add_shift ((List.zip as (rBs.map fun r => r.getD c 0)).foldl (fun acc (x, y) => acc + x * y) 0)]
            rw [ihc, Nat.mul_add]
            omega
      rw [hsplit, sum_dot_cols_eq_sum_rowSums cols as rBs]
      rw [foldl_weighted_shift (fun p => p.1 * rowSum (cols.map fun j => p.2.getD j 0))
            (a * rowSum (cols.map fun j => rB.getD j 0)) (List.zip as rBs)]


/-- Вспомогательная лемма: для любого списка индексов `cols` сумма элементов `rB` по `cols`
    не превосходит полной суммы `rowSum rB`, если `cols = List.range N` и `N ≥ rB.length` -/
private theorem map_getD_range_eq_self : ∀ (rB : List Nat),
    (List.range rB.length).map (fun j => rB.getD j 0) = rB
  | [] => rfl
  | x :: xs => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Function.comp_def,
                 List.getElem?_cons_succ]
      exact congrArg (x :: ·) (map_getD_range_eq_self xs)

private theorem rowSum_range_ge : ∀ (rB : List Nat) (N : Nat),
    rB.length ≤ N → rowSum ((List.range N).map fun j => rB.getD j 0) = rowSum rB
  | [], N, _ => by
      induction N with
      | zero => rfl
      | succ n _ =>
          rw [List.range_succ, List.map_append, List.map_singleton]
          dsimp only [rowSum, List.getD, List.getElem?_nil, Option.getD_none]
          have h0 : ∀ (l : List Nat), (∀ z ∈ l, z = 0) → rowSum l = 0 := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a as iha =>
                intro hall
                dsimp only [rowSum, List.foldl]
                rw [hall a (List.Mem.head as), Nat.zero_add]
                exact iha (fun z hz => hall z (List.Mem.tail a hz))
          exact h0 _ (fun z hz => by
            rw [List.mem_append, List.mem_map, List.mem_singleton] at hz
            rcases hz with ⟨_, _, rfl⟩ | rfl <;> rfl)
  | x :: xs, 0, hlen => by simp at hlen
  | x :: xs, n + 1, hlen => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Function.comp_def,
                 List.getElem?_cons_succ]
      dsimp only [rowSum, List.foldl]
      rw [Nat.zero_add, foldl_add_shift x, foldl_add_shift x xs]
      have ih := rowSum_range_ge xs n (by simp at hlen; omega)
      dsimp only [rowSum, List.getD] at ih
      omega


/-- Оценка взвешенной суммы `∑ a_i * rowSum(B_i) ≤ rowSum(rowA) * infNorm(B)` -/
private theorem weighted_rowSum_le (B : TransferMatrix) (hrect : ∀ rB ∈ B, rB.length ≤ B.length) :
    ∀ (rowA : List Nat),
      (List.zip rowA B).foldl (fun acc (x, rB) =>
        acc + x * rowSum ((List.range B.length).map fun j => rB.getD j 0)) 0 ≤
      rowSum rowA * infNorm B
  | [] => by simp [rowSum]
  | a :: as => by
      cases B with
      | nil =>
          simp only [List.zip_nil_right, List.foldl_nil, Nat.zero_le]
      | cons rB rBs =>
          simp only [List.zip_cons_cons, List.foldl_cons, Nat.zero_add]
          let g := fun (p : Nat × List Nat) => p.1 * rowSum ((List.range (rB :: rBs).length).map fun j => p.2.getD j 0)
          have hrB_len : rB.length ≤ (rB :: rBs).length := hrect rB (List.Mem.head rBs)
          have hrB_sum : rowSum ((List.range (rB :: rBs).length).map fun j => rB.getD j 0) = rowSum rB :=
            rowSum_range_ge rB (rB :: rBs).length hrB_len
          have hrB_le : rowSum rB ≤ infNorm (rB :: rBs) :=
            rowSum_le_infNorm (rB :: rBs) rB (List.Mem.head rBs)
          have htail : ∀ (lA : List Nat) (lB : TransferMatrix),
              (∀ rb ∈ lB, rowSum ((List.range (rB :: rBs).length).map fun j => rb.getD j 0) ≤ infNorm (rB :: rBs)) →
              (List.zip lA lB).foldl (fun acc p => acc + g p) 0 ≤
              rowSum lA * infNorm (rB :: rBs) := by
            intro lA
            induction lA with
            | nil => intro _ _; simp [rowSum]
            | cons x xs ihx =>
                intro lB hallB
                cases lB with
                | nil => simp [rowSum]
                | cons rb rbs =>
                    simp only [List.zip_cons_cons, List.foldl_cons, Nat.zero_add]
                    have h1 : g (x, rb) ≤ x * infNorm (rB :: rBs) :=
                      Nat.mul_le_mul_left x (hallB rb (List.Mem.head rbs))
                    have h2 := ihx rbs (fun z hz => hallB z (List.Mem.tail rb hz))
                    rw [foldl_weighted_shift g (g (x, rb))]
                    dsimp only [rowSum, List.foldl]
                    rw [Nat.zero_add, foldl_add_shift x xs, Nat.add_mul]
                    dsimp only [rowSum] at h2
                    exact Nat.add_le_add h1 h2
          have hall_tail : ∀ rb ∈ rBs,
              rowSum ((List.range (rB :: rBs).length).map fun j => rb.getD j 0) ≤ infNorm (rB :: rBs) := by
            intro rb hrb
            have hlen_rb : rb.length ≤ (rB :: rBs).length := hrect rb (List.Mem.tail rB hrb)
            rw [rowSum_range_ge rb (rB :: rBs).length hlen_rb]
            exact rowSum_le_infNorm (rB :: rBs) rb (List.Mem.tail rB hrb)
          change (List.zip as rBs).foldl (fun acc p => acc + g p) (a * rowSum ((List.range (rB :: rBs).length).map fun j => rB.getD j 0)) ≤
            rowSum (a :: as) * infNorm (rB :: rBs)
          rw [hrB_sum, foldl_weighted_shift g (a * rowSum rB)]
          dsimp only [rowSum, List.foldl]
          rw [Nat.zero_add, foldl_add_shift a as, Nat.add_mul]
          have hfirst : a * rowSum rB ≤ a * infNorm (rB :: rBs) := Nat.mul_le_mul_left a hrB_le
          have hrest := htail as rBs hall_tail
          exact Nat.add_le_add hfirst hrest

/-- **Теорема 2 (Субмультипликативность операторной $\ell_\infty$-нормы `matMul_infNorm_le`):**
    Для любых матриц $A$ и $B$ (где длина каждой строки $B$ не превосходит числа строк $B$)
    выполняется классическое операторное неравенство:
    $$\|A \cdot B\|_\infty \le \|A\|_\infty \cdot \|B\|_\infty.$$ -/
theorem matMul_infNorm_le (A B : TransferMatrix) (hrect : ∀ rB ∈ B, rB.length ≤ B.length) :
    infNorm (matMul A B) ≤ infNorm A * infNorm B := by
  dsimp only [infNorm, matMul]
  refine foldl_max_le (infNorm A * infNorm B) 0 _ (Nat.zero_le _) ?_
  intro rowProd hmem
  obtain ⟨rowA, hrowA, rfl⟩ := List.mem_map.mp hmem
  rw [sum_dot_cols_eq_sum_rowSums (List.range B.length) rowA B]
  have h1 := weighted_rowSum_le B hrect rowA
  have h2 : rowSum rowA ≤ infNorm A := rowSum_le_infNorm A rowA hrowA
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (infNorm B) h2)

/-- Индуктивная оценка нормы степени квадратной матрицы: $\|M^m\|_\infty \le (\|M\|_\infty)^m$ -/
theorem matPow_infNorm_le (M : TransferMatrix) (hsq : ∀ r ∈ M, r.length = M.length) :
    ∀ (m : Nat), m ≥ 1 →
      (∀ r ∈ matPow M m, r.length = M.length) ∧ infNorm (matPow M m) ≤ (infNorm M) ^ m
  | 0, hm => by omega
  | 1, _ => by
      simp only [matPow, Nat.pow_one]
      exact ⟨hsq, Nat.le_refl _⟩
  | m + 2, _ => by
      obtain ⟨_, hnorm_m⟩ := matPow_infNorm_le M hsq (m + 1) (by omega)
      simp only [matPow]
      have hlen_prod : ∀ r ∈ matMul (matPow M (m + 1)) M, r.length = M.length := by
        intro r hr
        obtain ⟨rowA, _, rfl⟩ := List.mem_map.mp hr
        rw [List.length_map, List.length_range]
      refine ⟨hlen_prod, ?_⟩
      have hsub := matMul_infNorm_le (matPow M (m + 1)) M (fun r hr => Nat.le_of_eq (hsq r hr))
      have hmul := Nat.mul_le_mul_right (infNorm M) hnorm_m
      rw [Nat.pow_succ]
      exact Nat.le_trans hsub hmul

/-- **Теорема 3 (Экспоненциальное сжатие всех чётных степеней оператора переноса):**
    Если квадрат оператора переноса $W_2 = W_K^2$ сжимает $\ell_\infty$-норму ниже порога
    $2^{4K - c}$ ($2^c \cdot \|W_K^2\|_\infty \le 2^{4K}$, что выполнено для **всех** окон $K = 6 \dots 10$),
    то все чётные степени $(W_K^2)^m$ экспоненциально сжимаются к нулю:
    $$2^{m \cdot c} \cdot \|(W_K^2)^m\|_\infty \le 2^{4 \cdot m \cdot K}.$$ -/
theorem even_power_operator_contraction (K c m : Nat) (W2 : TransferMatrix)
    (hsq : ∀ r ∈ W2, r.length = W2.length) (hm : m ≥ 1)
    (hstep2 : (2 ^ c) * infNorm W2 ≤ 2 ^ (4 * K)) :
    (2 ^ (m * c)) * infNorm (matPow W2 m) ≤ 2 ^ (4 * m * K) := by
  obtain ⟨_, hpow_le⟩ := matPow_infNorm_le W2 hsq m hm
  have h1 : (2 ^ (m * c)) * infNorm (matPow W2 m) ≤ (2 ^ (m * c)) * ((infNorm W2) ^ m) :=
    Nat.mul_le_mul_left (2 ^ (m * c)) hpow_le
  have h2 := operator_norm_power_contraction (2 * K) c (infNorm W2) m (by
    have h4K : 2 * (2 * K) = 4 * K := by omega
    rw [h4K]; exact hstep2)
  have h4mK : 2 * m * (2 * K) = 4 * m * K := by
    calc 2 * m * (2 * K)
      _ = (2 * m * 2) * K := (Nat.mul_assoc (2 * m) 2 K).symm
      _ = (4 * m) * K := by congr 1; omega
  rw [h4mK] at h2
  exact Nat.le_trans h1 h2

def run : IO Unit := do
  inspectTransferOperatorSpectrum

end CollatzRemake.q01__CantorShift.f106t__TransferOperator
