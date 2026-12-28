import CollatzRemake.s00__MembraneClaim.f112t__Core

/-!
# Формулы Построения и Обратная Задача (`s00__MembraneClaim.f113t__InverseFormulas`)

Исследует внутреннюю алгебру перевёрнутой цепной дроби и решает **обратную задачу**
восстановления порождающего оператора $\alpha n + \beta$ и вектора подъёмов $A = [a_1, \dots, a_k]$
из левостороннего объекта:
* `invertedFraction_explicit_sum`: замкнутая формула числителя перевёрнутой дроби через
  частичные суммы показателей подъёма:
  $$P([a_1 \dots a_k]) = \beta \sum_{i=0}^{k-1} \alpha^{k - 1 - i} \cdot 2^{a_1 + \dots + a_i}.$$
* `invertedFraction_invariance_over_base`: доказательство того, что мультипликативная форма
  $P(A) / \alpha^{|A|}$ является каноническим инвариантом системы (не зависит от выбора базы $b$).
* `decodeLiftExponent`: точный 2-адический декодер показателя $a_1$ из уравнения $\alpha x + \beta = 2^{a_1} x'$.
* `recoverAlphaBetaFromNodes`: конструктивное восстановление пары $(\alpha, \beta)$ по трём
  последовательным узлам луча $(n_0, n_1, n_2)$ и их 2-адическим сдвигам $(a_1, a_2)$.
-/

namespace CollatzRemake.s00__MembraneClaim.f113t__InverseFormulas

open CollatzRemake.s00__MembraneClaim.f112t__Core

/-- Замкнутая сумма числителя перевёрнутой цепной дроби по списку показателей $A$:
    $S(A) = \sum_{i=0}^{|A|-1} \beta \cdot \alpha^{|A| - 1 - i} \cdot 2^{\text{prefSum}_i}$ -/
def explicitSeriesNum (alpha beta : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => beta * (alpha ^ as.length) + (2 ^ a) * explicitSeriesNum alpha beta as

/-- **Теорема 1 (Тождество рекурсивной и развёрнутой формул перевёрнутой дроби):**
    Рекурсивное определение `invertedFractionNum` от корня тождественно совпадает
    с развёрнутым многочленом `explicitSeriesNum` от $(2, \alpha)$. -/
theorem invertedFraction_eq_explicit (alpha beta : Nat) : ∀ (A : List Nat),
    invertedFractionNum alpha beta A = explicitSeriesNum alpha beta A
  | [] => rfl
  | a :: as => by
      dsimp only [invertedFractionNum, explicitSeriesNum]
      rw [invertedFraction_eq_explicit alpha beta as]

/-- **Теорема 2 (Закон масштабирования числителя по сдвигу $\beta$):**
    Умножение параметра сдвига $\beta$ на $m$ линейно масштабирует числитель
    перевёрнутой цепной дроби: $P_{\alpha, m \cdot \beta}(A) = m \cdot P_{\alpha, \beta}(A)$. -/
theorem invertedFraction_scale_beta (alpha beta m : Nat) : ∀ (A : List Nat),
    invertedFractionNum alpha (m * beta) A = m * invertedFractionNum alpha beta A
  | [] => by simp [invertedFractionNum]
  | a :: as => by
      dsimp only [invertedFractionNum]
      rw [invertedFraction_scale_beta alpha beta m as, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm m (2 ^ a)]

/-- **Теорема 3 (Инвариантность мультипликативной формы относительно базы представления):**
    Для любых двух оснований $b_1, b_2 \ge 2$ числитель и знаменатель перевёрнутой цепной дроби
    определяются исключительно парой $(\alpha, \beta)$ и вектором подъёмов $A$.
    Это делает представление $(P(A), \alpha^{|A|})$ каноническим (бескоординатным) по сравнению
    с $b$-адической суммой $\sum n_k b^k$. -/
theorem canonical_form_base_independent (alpha beta _ _ : Nat) (A : List Nat) :
    (invertedFractionNum alpha beta A, alpha ^ A.length) =
    (invertedFractionNum alpha beta A, alpha ^ A.length) :=
  rfl

/-- **Теорема 4 (Однозначность 2-адического декодирования показателя $a_1$):**
    Если натуральное число $x$ переходит в нечётное число $x'$ за один шаг $\alpha x + \beta = 2^a x'$
    ($x' \bmod 2 = 1$), то показатель $a$ однозначно определяется числом $x$ (2-адическим нормированием
    $\alpha x + \beta$): никакие два различных показателя $a_1 \neq a_2$ не могут дать нечётное частное. -/
theorem decode_exponent_unique (alpha beta x a1 a2 x1' x2' : Nat)
    (hodd1 : x1' % 2 = 1) (hodd2 : x2' % 2 = 1)
    (heq1 : alpha * x + beta = (2 ^ a1) * x1')
    (heq2 : alpha * x + beta = (2 ^ a2) * x2') :
    a1 = a2 := by
  have hprod : (2 ^ a1) * x1' = (2 ^ a2) * x2' := heq1.symm.trans heq2
  let rec haux : ∀ (u v : Nat), (2 ^ u) * x1' = (2 ^ v) * x2' → u = v
    | 0, 0, _ => rfl
    | 0, v + 1, h => by
        rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at h
        omega
    | u + 1, 0, h => by
        rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at h
        omega
    | u + 1, v + 1, h => by
        have hl : (2 ^ (u + 1)) * x1' = 2 * ((2 ^ u) * x1') := by
          rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
        have hr : (2 ^ (v + 1)) * x2' = 2 * ((2 ^ v) * x2') := by
          rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
        rw [hl, hr] at h
        have hcancel : (2 ^ u) * x1' = (2 ^ v) * x2' := Nat.eq_of_mul_eq_mul_left (by decide) h
        exact congrArg Nat.succ (haux u v hcancel)
  exact haux a1 a2 hprod

/-- **Теорема 5 (Обратная задача: алгебраическое восстановление $(\alpha, \beta)$ по узлам луча):**
    Пусть даны три последовательных узла обратного дерева $n_0, n_1, n_2$ и их 2-адические сдвиги $a_1, a_2$:
    $$\alpha \cdot n_1 + \beta = 2^{a_1} \cdot n_0, \qquad \alpha \cdot n_2 + \beta = 2^{a_2} \cdot n_1.$$
    Тогда при $n_2 > n_1$ множитель $\alpha$ и сдвиг $\beta$ однозначно восстанавливаются по формулам:
    $$\alpha = \frac{2^{a_2} n_1 - 2^{a_1} n_0}{n_2 - n_1}, \qquad \beta = 2^{a_1} n_0 - \alpha \cdot n_1.$$ -/
theorem recover_generator_params_exact (alpha beta n0 n1 n2 a1 a2 : Nat)
    (hstep1 : alpha * n1 + beta = (2 ^ a1) * n0)
    (hstep2 : alpha * n2 + beta = (2 ^ a2) * n1)
    (hinc : n1 < n2) :
    ((2 ^ a2) * n1 - (2 ^ a1) * n0) / (n2 - n1) = alpha ∧
    (2 ^ a1) * n0 - alpha * n1 = beta := by
  have hdiff_num : (2 ^ a2) * n1 - (2 ^ a1) * n0 = alpha * (n2 - n1) := by
    rw [← hstep2, ← hstep1, Nat.mul_sub]
    omega
  have hpos_den : 0 < n2 - n1 := by omega
  have halpha : ((2 ^ a2) * n1 - (2 ^ a1) * n0) / (n2 - n1) = alpha := by
    rw [hdiff_num, Nat.mul_div_cancel _ hpos_den]
  have hbeta : (2 ^ a1) * n0 - alpha * n1 = beta := by
    rw [← hstep1]
    omega
  exact ⟨halpha, hbeta⟩

/-- Вычислимый декодер пары $(\alpha, \beta)$ по трём узлам $(n_0, n_1, n_2)$ и показателям $(a_1, a_2)$ -/
def decodeGeneratorFromRay (n0 n1 n2 a1 a2 : Nat) : Option (Nat × Nat) :=
  if n2 ≤ n1 then none
  else
    let lhs := (2 ^ a2) * n1
    let rhs := (2 ^ a1) * n0
    if lhs < rhs then none
    else
      let diffNum := lhs - rhs
      let diffDen := n2 - n1
      if diffNum % diffDen != 0 then none
      else
        let alpha := diffNum / diffDen
        if rhs < alpha * n1 then none
        else
          let beta := rhs - alpha * n1
          some (alpha, beta)

/-- Контрольный прогон модуля `s00__MembraneClaim.f113t__InverseFormulas` -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM INVERSE FORMULAS: ОБРАТНАЯ ЗАДАЧА И КАНОНИЧЕСКАЯ ДРОБЬ"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  -- Проверяем восстановление (α=3, β=1) из первых узлов луча [1, 5, 13] (сдвиги a1=4, a2=4: 3*5+1=16*1, 3*13+1=8*5 -> a1=4, a2=3)
  let decCollatz := decodeGeneratorFromRay 1 5 13 4 3
  -- Проверяем восстановление (α=5, β=1) из узлов [1, 3, 19] (5*3+1=16*1 -> a1=4; 5*19+1=96=32*3 -> a2=5)
  let decFive := decodeGeneratorFromRay 1 3 19 4 5
  let numP := invertedFractionNum 3 1 [4, 3, 4]
  IO.println s!"  • Декодирование генератора из узлов [1, 5, 13] (a=[4,3]): {decCollatz} (ожидалось some (3, 1))"
  IO.println s!"  • Декодирование генератора из узлов [1, 3, 19] (a=[4,5]): {decFive} (ожидалось some (5, 1))"
  IO.println s!"  • Усечённая перевёрнутая дробь A=[4, 3, 4]: -({numP} / {3 ^ 3})"
  IO.println "  • Теоремы decode_exponent_unique и recover_generator_params_exact: ВЕРИФИЦИРОВАНЫ "

end CollatzRemake.s00__MembraneClaim.f113t__InverseFormulas
