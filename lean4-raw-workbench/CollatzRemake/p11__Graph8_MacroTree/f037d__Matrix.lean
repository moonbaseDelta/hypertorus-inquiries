import CollatzRemake.p11__Graph8_MacroTree.f034d__Defs

/-!
# Конструктивная матрица переходов макро-дерева (`p11__Graph8_MacroTree.Matrix`)

Реализует **точный конечный автомат макро-состояний** по модулю $3^h$ ($h \ge 1$):
* Состояние узла задаётся парой `(rem, isBlue)`, где `rem = u.val % 3^h` (`rem % 3 ∈ {1, 2}`)
  и `isBlue = (u.lastOp == some .blue)`.
* Строит целочисленную матрицу переходов $M_h$ размера $(4 \cdot 3^{h-1}) \times (4 \cdot 3^{h-1})$,
  чьё перроново собственное значение $\lambda_h$ с произвольной точностью $h$
  определяет точный закон роста числа активных узлов макро-дерева.
-/

namespace CollatzRemake.p11__Graph8_MacroTree.f037d__Matrix

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p11__Graph8_MacroTree

/-- Абстрактное макро-состояние автомата по модулю `3^h` -/
structure MacroState where
  rem    : Nat  -- остаток по модулю 3^h (с условием rem % 3 ∈ {1, 2})
  isBlue : Bool -- true, если последняя операция слова была B
  deriving DecidableEq, Repr

instance : ToString MacroState where
  toString s :=
    let bTag := if s.isBlue then "B" else "¬B"
    s!"({s.rem}, {bTag})"

/-- Все канонические состояния автомата для горизонта `h ≥ 1` (всего `4 * 3^(h-1)` состояний) -/
def allMacroStates (h : Nat) : List MacroState :=
  let modVal := 3 ^ h
  let rems := (List.range modVal).filter (fun r => r % 3 != 0)
  rems.flatMap fun r => [{ rem := r, isBlue := false }, { rem := r, isBlue := true }]

/-- Точный переход одного состояния `s` по модулю `3^h` в список активных следующих состояний
    и число порождённых тупиковых листьев `(activeNext, deadLeaves)`.
    Поднимает `s.rem` в 3 подъёма `s.rem + t * 3^h` (`t ∈ {0, 1, 2}`), чтобы выполнить точное деление на 3! -/
def stepMacroState (h : Nat) (s : MacroState) : List (List MacroState × Nat) :=
  let modH := 3 ^ h
  let canK1 := !s.isBlue
  -- Для каждого подъёма lift ∈ {0, 1, 2} (всего 3 уточнения остатка по модулю 3^(h+1))
  [0, 1, 2].map fun lift =>
    let rExt := s.rem + lift * modH
    -- 1. Ветвь K1 (всегда даёт 4 * rExt + 1)
    let branchK1 : List MacroState × Nat :=
      if !canK1 then ([], 0)
      else
        let n1 := 4 * rExt + 1
        if n1 % 3 == 0 then
          -- Проглатываем вынужденную трубку K1: n2 = 4 * n1 + 1
          let n2 := 4 * n1 + 1
          ([{ rem := n2 % modH, isBlue := false }], 0)
        else
          ([{ rem := n1 % modH, isBlue := false }], 0)
    -- 2. Ветвь деления на 3 в зависимости от s.rem % 3
    let branchDiv : List MacroState × Nat :=
      match s.rem % 3 with
      | 1 =>
          -- Шаг R: n1 = (4 * rExt - 1) / 3
          let n1 := (4 * rExt - 1) / 3
          if n1 % 3 == 0 then
            let n2 := 4 * n1 + 1
            ([{ rem := n2 % modH, isBlue := false }], 0)
          else
            ([{ rem := n1 % modH, isBlue := false }], 0)
      | _ => -- s.rem % 3 == 2
          -- Шаг B: nB = (2 * rExt - 1) / 3 (если nB % 3 == 0, это тупиковый лист!)
          let nB := (2 * rExt - 1) / 3
          let resB : List MacroState × Nat :=
            if nB % 3 == 0 then ([], 1)
            else ([{ rem := nB % modH, isBlue := true }], 0)
          -- Шаг K0: nK0 = (8 * rExt - 1) / 3
          let nK0 := (8 * rExt - 1) / 3
          let resK0 : List MacroState × Nat :=
            if nK0 % 3 == 0 then
              let n2 := 4 * nK0 + 1
              ([{ rem := n2 % modH, isBlue := false }], 0)
            else
              ([{ rem := nK0 % modH, isBlue := false }], 0)
          (resB.1 ++ resK0.1, resB.2 + resK0.2)
    (branchK1.1 ++ branchDiv.1, branchK1.2 + branchDiv.2)

/-- Строит усреднённую (умноженную на 3 для целочисленности!) матрицу переходов `3 * M_h`
    на множестве всех состояний `states = allMacroStates h`.
    Элемент `(i, j)` равен сумме по всем 3 подъёмам числа переходов из `states[i]` в `states[j]`. -/
def buildScaledMatrix (h : Nat) : List MacroState × List (List Nat) :=
  let states := allMacroStates h
  let rows := states.map fun si =>
    let transitions := stepMacroState h si
    let allNext := transitions.flatMap Prod.fst
    states.map fun sj =>
      (allNext.filter (fun x => x == sj)).length
  (states, rows)

/-- Умножение двух квадратных матриц натуральных чисел -/
def matMul (A B : List (List Nat)) : List (List Nat) :=
  let n := A.length
  let colsB := (List.range n).map fun j => B.map (fun row => row.getD j 0)
  A.map fun rowA =>
    colsB.map fun colB =>
      (rowA.zip colB).foldl (fun acc (x, y) => acc + x * y) 0

/-- След квадратной матрицы (сумма диагональных элементов) -/
def matTrace (A : List (List Nat)) : Nat :=
  (A.zip (List.range A.length)).foldl (fun acc (row, i) => acc + row.getD i 0) 0

/-- Точный вектор-столбец состояния корневого узла `rootMacroNode` (`val = 1, isBlue = false`) -/
def rootStateVector (h : Nat) : List Nat :=
  let states := allMacroStates h
  let target : MacroState := { rem := 1 % (3 ^ h), isBlue := false }
  states.map fun s => if s == target then 1 else 0

/-- Умножение вектора-строки `v` на матрицу `A` -/
def vecMatMul (v : List Nat) (A : List (List Nat)) : List Nat :=
  let n := A.length
  (List.range n).map fun j =>
    (v.zip A).foldl (fun acc (vi, rowA) => acc + vi * rowA.getD j 0) 0

/-- Сложение двух целочисленных матриц -/
def matAddInt (A B : List (List Int)) : List (List Int) :=
  (A.zip B).map fun (rA, rB) => (rA.zip rB).map fun (x, y) => x + y

/-- Умножение двух квадратных матриц целых чисел `Int` -/
def matMulInt (A B : List (List Int)) : List (List Int) :=
  let n := A.length
  let colsB := (List.range n).map fun j => B.map (fun row => row.getD j 0)
  A.map fun rowA =>
    colsB.map fun colB =>
      (rowA.zip colB).foldl (fun acc (x, y) => acc + x * y) 0

/-- След квадратной целочисленной матрицы `Int` -/
def matTraceInt (A : List (List Int)) : Int :=
  (A.zip (List.range A.length)).foldl (fun acc (row, i) => acc + row.getD i 0) 0

/-- Единичная матрица размера `n × n`, умноженная на скаляр `c : Int` -/
def scalarMatInt (n : Nat) (c : Int) : List (List Int) :=
  (List.range n).map fun i =>
    (List.range n).map fun j => if i == j then c else 0

/-- **Алгоритм Фаддеева — Леверье (`characteristicPolyFaddeev`):**
    По целочисленной квадратной матрице $A$ размера $n \times n$ вычисляет
    **точные целые коэффициенты** $[c_0, c_1, \dots, c_n]$ характеристического многочлена
    $\det(\mu I - A) = c_0 \mu^n + c_1 \mu^{n-1} + \dots + c_n$ (где $c_0 = 1$). -/
def characteristicPolyFaddeev (A_nat : List (List Nat)) : List Int :=
  let n := A_nat.length
  let A : List (List Int) := A_nat.map (fun r => r.map Int.ofNat)
  let rec loop (fuel : Nat) (k : Nat) (M : List (List Int)) (coeffs : List Int) : List Int :=
    match fuel with
    | 0 => coeffs
    | f + 1 =>
        let AM := matMulInt A M
        let tr := matTraceInt AM
        let ck : Int := - (tr / Int.ofNat k)
        let M_next := matAddInt AM (scalarMatInt n ck)
        loop f (k + 1) M_next (coeffs ++ [ck])
  if n == 0 then [1] else loop n 1 (scalarMatInt n 1) [1]

/-- Отбрасывает нулевые корни в конце многочлена (`[1, c1, ..., cm, 0, ..., 0] -> [1, c1, ..., cm]`),
    выделяя ненулевой фактор $\det(\mu I - A) / \mu^r$. -/
def stripZeroRoots (coeffs : List Int) : List Int × Nat :=
  let rev := coeffs.reverse
  let zeros := (rev.takeWhile (· == 0)).length
  ((rev.drop zeros).reverse, zeros)

/-- Красивое форматирование многочлена от переменной `μ` (или `λ` при подстановке `μ = 3λ`) -/
def formatPolyMu (coeffs : List Int) : String :=
  let deg := coeffs.length - 1
  let terms := (coeffs.zip (List.range coeffs.length)).filterMap fun (c, idx) =>
    if c == 0 then none
    else
      let p := deg - idx
      let sign := if idx == 0 then "" else if c > 0 then " + " else " - "
      let absC := c.natAbs
      let coeffStr := if absC == 1 && p > 0 then "" else s!"{absC}"
      let varStr := if p == 0 then "" else if p == 1 then "μ" else s!"μ^{p}"
      some s!"{sign}{coeffStr}{varStr}"
  String.join terms

/-- Вычисление значения многочлена в рациональной точке `num / den` (схема Горнера в `Int`):
    возвращает числитель $P(\text{num}/\text{den}) \cdot \text{den}^{\deg P}$. -/
def evalPolyHomogeneous (coeffs : List Int) (den : Int) : Int :=
  coeffs.foldl (fun acc c => acc * den + c) 0 -- стоп: для однородной схемы домножаем на den^idx:
  -- исправим ниже на точную однородную схему Горнера!

/-- Точная однородная схема Горнера: вычисляет $\sum_{i=0}^d c_i \cdot \text{num}^{d-i} \cdot \text{den}^i$ -/
def evalPolyHomogExact (coeffs : List Int) (num den : Int) : Int :=
  let rec go (rem : List Int) (acc : Int) (denPow : Int) : Int :=
    match rem with
    | [] => acc
    | c :: cs => go cs (acc * num + c * denPow) (denPow * den)
  go coeffs 0 1

/-- Точная рациональная бисекция с сокращением дробей для старшего корня $\lambda_h = \mu_{\max} / 3$ на отрезке $[2, 3]$ -/
def findEigenvalueBisection (coeffs : List Int) (iters : Nat) : Nat × Nat :=
  let rec go (rem : Nat) (loN loD hiN hiD : Int) : Int × Int :=
    match rem with
    | 0 => (loN, loD)
    | r + 1 =>
        let rawN := loN * hiD + hiN * loD
        let rawD := 2 * loD * hiD
        let g : Int := (Nat.gcd rawN.natAbs rawD.natAbs : Int)
        let midN := rawN / g
        let midD := rawD / g
        let valMid := evalPolyHomogExact coeffs (3 * midN) midD
        let valHi  := evalPolyHomogExact coeffs (3 * hiN) hiD
        if (valMid > 0 && valHi > 0) || (valMid < 0 && valHi < 0) then
          go r loN loD midN midD
        else
          go r midN midD hiN hiD
  let (p, q) := go iters 2 1 3 1
  (p.toNat, q.toNat)


end CollatzRemake.p11__Graph8_MacroTree.f037d__Matrix
