import CollatzRemake.p12__Graph9_twoAdicConjugacy.f042t__Bijection

/-!
# Конструктивная 2-адическая инверсия и сопряжение слов (`p12__Graph9_twoAdicConjugacy.f043t__WordConjugacy`)

Связывает нормальный язык $\mathcal{L}_{\text{norm}}$ с 2-адическими цилиндрами $\mathbb{Z}_2$:
* `invertParityAddress m q`: быстрый $O(m^2)$ побитовый алгоритм восстановления единственного
  вычета $n \in \{0, \dots, 2^m - 1\}$ с заданным $m$-битным адресом $Q_m(n) = q$.
* `reconstructNatFromWord2Adic W`: восстановление числа $N \bmod 2^K$ напрямую из
  2-адического потока чётностей слова $W \in \mathcal{L}_{\text{norm}}$ (без использования
  3-адической формулы $A(W) \cdot n_0 + B(W)$!).
* `checkPeriodicCycleCandidate W`: проверяет, может ли слово $W$ породить замкнутый
  периодический цикл в $\mathbb{N}$ (сравнивая 2-адические инверсии для $W$ и $W +\!+ W$).
-/

namespace CollatzRemake.p12__Graph9_twoAdicConjugacy

open CollatzRemake.p06__Graph4_Unrestricted

/-- Быстрый $O(m^2)$ побитовый инвертор 2-адического адреса Терраса:
    по длине `m` и целевому адресу `q < 2^m` находит единственный вычет `n < 2^m`,
    удовлетворяющий `parityAddress m n = q`. -/
def invertParityAddress (m q : Nat) : Nat :=
  let rec go (i cur : Nat) : Nat :=
    if i >= m then cur
    else
      let targetBit := (q / (2 ^ i)) % 2
      let actualBit := terrasIter i cur % 2
      let nextCur := if actualBit == targetBit then cur else cur + 2 ^ i
      go (i + 1) nextCur
  termination_by m - i
  go 0 0

/-- 2-адическое восстановление числа $N \bmod 2^K$ напрямую из слова $W$
    через его поток чётностей спуска `wordToDescentBits W`. -/
def reconstructNatFromWord2Adic (W : List FreeOp) : Nat × Nat :=
  let bits := wordToDescentBits W
  let k := bits.length
  let q := bitsToNat bits
  (invertParityAddress k q, k)

/-- Проверяет периодический контур $W$ на согласованность на 2 периодах ($W$ против $W +\!+ W$):
    возвращает `(n1, n2, n1 == n2)`, где `n1 = n₀ mod 2^K` и `n2 = n₀ mod 2^(2K)`.
    Если `n1 == n2` и `n1 > 1` и `terrasIter K n1 == n1`, то `n1` — реальный цикл в $\mathbb{N}$! -/
def checkPeriodicCycleCandidate (W : List FreeOp) : Nat × Nat × Bool :=
  let (n1, k) := reconstructNatFromWord2Adic W
  let (n2, _) := reconstructNatFromWord2Adic (W ++ W)
  let isTrueCycle := (n1 > 1) && (n1 == n2) && (terrasIter k n1 == n1)
  (n1, n2, isTrueCycle)

/-- Вычислительная верификация 100%-й биективности `invertParityAddress` для малых глубин $m \in \{1..6\}$:
    для каждого $q \in \{0, \dots, 2^m - 1\}$ выполняется `parityAddress m (invertParityAddress m q) = q`. -/
theorem invertParityAddress_verified_up_to_6 :
    ∀ m ∈ [1, 2, 3, 4, 5, 6],
      (List.range (2 ^ m)).all (fun q =>
        let n := invertParityAddress m q
        n < 2 ^ m && parityAddress m n == q) = true := by
  native_decide

end CollatzRemake.p12__Graph9_twoAdicConjugacy
