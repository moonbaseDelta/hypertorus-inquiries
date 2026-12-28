import CollatzRemake.p13__Graph10_MergeUltrametric.f052t__AdelicReducer

/-!
# Эргодический дрейф и спектр сжимающих цилиндров (`p14__Graph11_ErgodicDrift.f055t__Defs`)

Уровень 11: исследует распределение коэффициентов масштабирования $3^{S_{\text{odd}}} / 2^K$
по всему пространству $2^K$ аделических цилиндров $\mathbb{Z}/2^K\mathbb{Z}$:
* `IsContractiveCylinder K a`: условие строгого сжатия масштаба $3^{\text{oddStepsCount } K\ a} < 2^K$.
* `contractive_cylinder_strict_decrease`: **Теорема строгого убывания на сжимающем цилиндре** —
  если $3^{S_{\text{odd}}} < 2^K$ и частное $N / 2^K > T^K(N \bmod 2^K)$, то $T^K(N) < N$.
* `countContractiveCylinders K`: точный подсчёт числа сжимающих цилиндров в окне $2^K$.
* `contractive_cylinders_exact_spectrum`: верифицированный в Lean 4 спектр биномиального
  распределения сжимающих цилиндров для окон $K \in \{2, 4, 5, 7, 8, 10\}$.
-/

namespace CollatzRemake.p14__Graph11_ErgodicDrift

open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.p13__Graph10_MergeUltrametric

/-- Предикат сжимающего 2-адического цилиндра на окне длины $K$:
    коэффициент растяжения $3^{S_{\text{odd}}} / 2^K$ строго меньше $1$. -/
def IsContractiveCylinder (K a : Nat) : Prop :=
  3 ^ (oddStepsCount K a) < 2 ^ K

/-- Вычислимая проверка сжимаемости цилиндра -/
def isContractiveCylinderBool (K a : Nat) : Bool :=
  3 ^ (oddStepsCount K a) < 2 ^ K

/-- **Теорема строгого убывания на сжимающем цилиндре (`contractive_cylinder_strict_decrease`):**
    Если остаток $a = N \bmod 2^K$ порождает сжимающий цилиндр ($3^{S_{\text{odd}}} < 2^K$)
    и частное $m = N / 2^K$ превышает остаточный сдвиг $T^K(a)$, то за $K$ тактов
    Терраса число гарантированно строго уменьшается: $T^K(N) < N$. -/
theorem contractive_cylinder_strict_decrease (K N : Nat)
    (hcontr : IsContractiveCylinder K (N % 2 ^ K))
    (hm_large : N / 2 ^ K > terrasIter K (N % 2 ^ K)) :
    terrasIter K N < N := by
  rw [← adelicWindowStep_eq_terrasIter K N]
  unfold IsContractiveCylinder at hcontr
  unfold adelicWindowStep
  dsimp only
  have hdecomp : N % 2 ^ K + 2 ^ K * (N / 2 ^ K) = N := Nat.mod_add_div N (2 ^ K)
  have hle : 3 ^ oddStepsCount K (N % 2 ^ K) + 1 ≤ 2 ^ K := hcontr
  have hmul : (3 ^ oddStepsCount K (N % 2 ^ K) + 1) * (N / 2 ^ K) ≤ 2 ^ K * (N / 2 ^ K) :=
    Nat.mul_le_mul_right (N / 2 ^ K) hle
  have hdist : (3 ^ oddStepsCount K (N % 2 ^ K) + 1) * (N / 2 ^ K) =
               N / 2 ^ K + 3 ^ oddStepsCount K (N % 2 ^ K) * (N / 2 ^ K) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  omega


/-- Подсчитывает число сжимающих цилиндров среди всех $2^K$ вычетов $\{0, \dots, 2^K - 1\}$ -/
def countContractiveCylinders (K : Nat) : Nat :=
  (List.range (2 ^ K)).countP (isContractiveCylinderBool K)

/-- Подсчитывает число цилиндров с заданным числом нечётных шагов $s \in \{0, \dots, K\}$ -/
def countCylindersWithWeight (K s : Nat) : Nat :=
  (List.range (2 ^ K)).countP (fun a => oddStepsCount K a == s)

/-- **Теорема точного спектра сжимающих цилиндров (`contractive_cylinders_exact_spectrum`):**
    В окнах ширины $K \in \{2, 4, 5, 7, 8, 10\}$ число сжимающих цилиндров ($3^s < 2^K$)
    в точности равно частичным биномиальным суммам $\sum_{3^s < 2^K} \binom{K}{s}$:
    * $K = 2$: $3 / 4$ ($75.0\%$)
    * $K = 4$: $11 / 16$ ($68.75\%$)
    * $K = 5$: $26 / 32$ ($81.25\%$)
    * $K = 7$: $99 / 128$ ($77.34\%$)
    * $K = 8$: $219 / 256$ ($85.55\%$)
    * $K = 10$: $848 / 1024$ ($82.81\%$) -/
theorem contractive_cylinders_exact_spectrum :
    countContractiveCylinders 2 = 3 ∧
    countContractiveCylinders 4 = 11 ∧
    countContractiveCylinders 5 = 26 ∧
    countContractiveCylinders 7 = 99 ∧
    countContractiveCylinders 8 = 219 ∧
    countContractiveCylinders 10 = 848 := by
  native_decide

end CollatzRemake.p14__Graph11_ErgodicDrift
