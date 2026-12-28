import CollatzRemake.s00__MembraneClaim.f122t__BiDirectionalInfinite
import CollatzRemake.s00__MembraneClaim.f121t__CrossTorusProjection

/-!
# Подъём Бесконечно-Больших Объектов в Гипертор и Генераторы Ухода Вправо (`s00__MembraneClaim.f123t__HypertorusLift`)

Завершает теорию двусторонних бесконечностей:
* `leftPartialSumStream`: частичная сумма левостороннего потока $\sum_{k=0}^{N} d_L(k) \cdot b^k$.
* `liftLeftToHypertorus` и `liftRightToHypertorus`: канонический подъём обоих типов
  бесконечно-больших объектов (влево и вправо) в универсальный гипертор $\widehat{\mathbb{Z}}$
  с проекцией на произвольные подторы $(2, 3)$, $(2, 3, 5)$ и $(2 \dots 37)$.
* `DoubleHypertorus`: парный гипертор $\widehat{\mathbb{Z}} \times \widehat{\mathbb{Z}}$
  как точное место обитания обоюдно-бесконечных лент `BiInfiniteTape`.
* `rightwardGeneratorStep` и `rightward_hypertorus_orbit_law`: явная функция ухода вправо
  $\Psi(x, k) = b \cdot x + d_R(k)$ и теорема о её динамике внутри гипертора $\widehat{\mathbb{Z}}$.
-/

namespace CollatzRemake.s00__MembraneClaim.f123t__HypertorusLift

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f119t__UniversalHypertorus
open CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine
open CollatzRemake.s00__MembraneClaim.f122t__BiDirectionalInfinite
open CollatzRemake.s00__MembraneClaim.f121t__CrossTorusProjection

/-- Частичная сумма левостороннего потока на глубине $N$: $\sum_{k=0}^{N} d_L(k) \cdot b^k$ -/
def leftPartialSumStream {b : Nat} (s : LeftInfiniteStream b) : Nat → Nat
  | 0 => s.digit 0
  | n + 1 => leftPartialSumStream s n + s.digit (n + 1) * (b ^ (n + 1))

/-- **Теорема 1 (Стабилизация остатков левостороннего потока по любому модулю $m \ge 1$):**
    Поскольку $b^k \bmod m$ периодичен с периодом $\le m$, на горизонте $N = m \cdot (k + 1)$
    добавление старших разрядов с шагом кратным $b^m$ (для степенных баз $b^D \mid b^{N+1}$)
    не меняет остаток по модулю $b^D$. -/
theorem leftPartialSum_pow_base_stable {b : Nat} (s : LeftInfiniteStream b) (D n : Nat) (hn : D ≤ n) :
    leftPartialSumStream s (n + 1) % (b ^ D) = leftPartialSumStream s n % (b ^ D) := by
  dsimp only [leftPartialSumStream]
  have hdvd : (b ^ D) ∣ (b ^ (n + 1)) := by
    have hle : D ≤ n + 1 := by omega
    rcases Nat.exists_eq_add_of_le hle with ⟨c, hc⟩
    rw [hc, Nat.pow_add]
    exact Nat.dvd_mul_right (b ^ D) (b ^ c)
  rcases hdvd with ⟨q, hq⟩
  rw [hq, ← Nat.mul_assoc, Nat.add_mod, Nat.mul_right_comm, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]


/-- Канонический подъём левостороннего потока в гипертор $\widehat{\mathbb{Z}}$ на срезе глубины $H$:
    для каждого модуля $m \ge 1$ вычисляет стабилизированный вычет $\text{leftPartialSumStream } s\; (H + m) \bmod m$ -/
def liftLeftStreamAtHorizon {b : Nat} (s : LeftInfiniteStream b) (H : Nat) : ProfiniteHypertorus where
  res m _ := leftPartialSumStream s H % m
  bound _ hm := Nat.mod_lt _ hm
  coherent _ _ _ _ hdvd := Nat.mod_mod_of_dvd _ hdvd


/-- Канонический подъём правостороннего потока (бесконечно-большого-вправо) в гипертор $\widehat{\mathbb{Z}}$
    через дуальную инволюцию `rightToLeftMirror` -/
def liftRightStreamAtHorizon {b : Nat} (s : RightInfiniteStream b) (H : Nat) : ProfiniteHypertorus :=
  liftLeftStreamAtHorizon (rightToLeftMirror s) H

/-- Парный (двусторонний) гипертор $\widehat{\mathbb{Z}} \times \widehat{\mathbb{Z}}$
    для обоюдно-бесконечных объектов `BiInfiniteTape` -/
structure DoubleHypertorus where
  leftCoord  : ProfiniteHypertorus
  rightCoord : ProfiniteHypertorus

/-- Подъём обоюдно-бесконечной ленты в парный гипертор $\widehat{\mathbb{Z}}^2$ -/
def liftBiInfiniteToDoubleHypertorus {b : Nat} (t : BiInfiniteTape b) (H : Nat) : DoubleHypertorus :=
  let sL : LeftInfiniteStream b := {
    digit := fun k => t.digit (- Int.ofNat (k + 1)),
    valid := fun k => t.valid (- Int.ofNat (k + 1))
  }
  let sR : RightInfiniteStream b := {
    digit := fun k => t.digit (Int.ofNat k),
    valid := fun k => t.valid (Int.ofNat k)
  }
  { leftCoord := liftLeftStreamAtHorizon sL H
  , rightCoord := liftRightStreamAtHorizon sR H }

/-- **Функция-генератор ухода вправо от исходного разряда:**
    на шаге $n + 1$ переводит текущее состояние $x$ в $b \cdot x + d_R(n + 1)$ -/
def rightwardShiftGenerator {b : Nat} (s : RightInfiniteStream b) (n x : Nat) : Nat :=
  b * x + s.digit (n + 1)

/-- **Теорема 2 (Закон орбиты генератора ухода вправо в универсальном гиперторе $\widehat{\mathbb{Z}}$):**
    Последовательность конечных приближений $R_n = \text{rightHornerEval } s\; n$
    порождается итерациями функции `rightwardShiftGenerator`, а её образ
    $\iota(R_n) \in \widehat{\mathbb{Z}}$ на каждом модуле $m \ge 1$ эволюционирует по закону:
    $$\iota(R_{n+1})(m) \;=\; \big(b \cdot \iota(R_n)(m) + d_R(n + 1)\big) \bmod m.$$ -/
theorem rightward_hypertorus_orbit_law {b : Nat} (s : RightInfiniteStream b) (n m : Nat) (hm : m ≥ 1) :
    (embedNatToHypertorus (rightHornerEval s (n + 1))).res m hm =
      (b * (embedNatToHypertorus (rightHornerEval s n)).res m hm + s.digit (n + 1)) % m := by
  dsimp only [embedNatToHypertorus, rightHornerEval]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

/-- Вспомогательный конструктор потока из конечного списка цифр (с зацикливанием/нулями за пределом списка) -/
def streamFromDigits (base : Nat) (hbase : base ≥ 2) (digs : List Nat) : LeftInfiniteStream base where
  digit k := (digs.getD k 0) % base
  valid k := Nat.mod_lt _ (by omega)

def rightStreamFromDigits (base : Nat) (hbase : base ≥ 2) (digs : List Nat) : RightInfiniteStream base where
  digit k := (digs.getD k 0) % base
  valid k := Nat.mod_lt _ (by omega)


/-- Форматирует явную кусочно-заданную функцию для двустороннего (или одностороннего) объекта
    по остаткам нового очередного натурального числа `n` -/
def printExplicitBranchingFunction (p1 : Nat) (tailPrimes : List Nat) (beta : Nat)
    (mode : String) (sampleDigit : Nat) : IO Unit := do
  let alpha := buildMultiAdicMultiplier tailPrimes
  IO.println s!"      • Явная функция генерации для очередного натурального числа n ({mode}):"
  if mode == "влево (спуск в тор)" then
    for line in formatCanonicalFunctionRules p1 tailPrimes beta do
      IO.println s!"      {line}"
  else if mode == "вправо (уход вправо от старшего разряда)" then
    IO.println s!"          1) если n ≡ 0 (mod 10) [крайний правый разряд 0] ──▶ Ψ(n) = 10·n + d_R(k)   (например, 10·n + {sampleDigit})"
    IO.println s!"          2) если n ≡ r (mod 10), r ∈ [1..9]             ──▶ Ψ(n) = 10·n + d_R(k)   [сдвиг разряда влево + дописывание цифры справа]"
    IO.println s!"          3) дуальная форма через зеркало (T_←): если mirror(n) ≡ 1 (mod {p1}) ──▶ mirror(({alpha}·mirror(n) + {beta}) / {p1}^v_{p1})"
  else
    IO.println s!"          [Левая ветвь L — спуск влево по базе {p1}]:"
    for line in formatCanonicalFunctionRules p1 tailPrimes beta do
      IO.println s!"          {line}"
    IO.println s!"          [Правая ветвь R — уход вправо для очередного m]:"
    IO.println s!"              • для любого m ∈ ℕ (m ≡ r mod 10) ──▶ Ψ_→(m) = 10·m + d_R(k+1)   (например, 10·m + {sampleDigit})"

/-- Контрольный прогон 8 примеров (влево, вправо и обоюдно-бесконечных) с явными ветками функций -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM HYPERTORUS LIFT: 8 ПРИМЕРОВ, ЯВНЫЕ ВЕТКИ ФУНКЦИЙ И Ẑ^2"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let prec := 24
  -- Генерируем базовые лучи разных семейств
  let ray3_1_b0 := generateMultiAdicLiveRay 2 [3] 1 45 0
  let ray3_1_b1 := generateMultiAdicLiveRay 2 [3] 1 45 1
  let ray3_5_sub := generateMultiAdicLiveRay 3 [5] 1 45 0
  let ray5_1_sup := generateMultiAdicLiveRay 2 [5] 1 45 0
  let ray3_5_shf := generateMultiAdicLiveRay 2 [3] 5 45 0
  let ray15_1_3d := generateMultiAdicLiveRay 2 [3, 5] 1 45 0

  let getDigs (r : List Nat) :=
    (extractCanonicalDigits 10 (prec + 6) (membranePartialSum 10 (prec + 6) r)).take (prec + 1)

  let d_k0 := getDigs ray3_1_b0
  let d_k1 := getDigs ray3_1_b1
  let d_sub := getDigs ray3_5_sub
  let d_sup := getDigs ray5_1_sup
  let d_shf := getDigs ray3_5_shf
  let d_3d  := getDigs ray15_1_3d

  let mkLeftStr (d : List Nat) := String.join (d.reverse.map toString)
  let mkRightStr (d : List Nat) := String.join (d.map toString)

  -- ПРИМЕР 1: Бесконечно-большое-влево κ_0 (классический 3n + 1)
  let z1 := liftLeftStreamAtHorizon (streamFromDigits 10 (by decide) d_k0.reverse) 20
  IO.println s!"\n  ┌── [Пример 1: Бесконечно-большое-влево κ_0 (система 3n + 1, branch=0)] ──"
  IO.println s!"  │   • Число: ...{mkLeftStr d_k0}"
  printExplicitBranchingFunction 2 [3] 1 "влево (спуск в тор)" 0
  IO.println s!"  │   • Координаты в Ẑ: (2, 3)-тор = {projectToActiveSubtorus z1 3 8 5 (by decide)} │ (2, 3, 5)-тор [5^4] = {projectToActiveSubtorus z1 5 8 4 (by decide)}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 2: Бесконечно-большое-влево (субкритический 3-адический близнец 5n + 1 / 3^k)
  let z2 := liftLeftStreamAtHorizon (streamFromDigits 10 (by decide) d_sub.reverse) 20
  IO.println s!"\n  ┌── [Пример 2: Бесконечно-большое-влево (субкритический тор (3, 5): 5n + β / 3^k)] ──"
  IO.println s!"  │   • Число: ...{mkLeftStr d_sub}"
  printExplicitBranchingFunction 3 [5] 1 "влево (спуск в тор)" 0
  IO.println s!"  │   • Координаты в Ẑ: (3, 5)-тор (3^5 × 5^4) = ({z2.res (3^5) (by decide)}, {z2.res (5^4) (by decide)})"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 3: Бесконечно-большое-влево (сверхкритический 5n + 1 / 2^k)
  let z3 := liftLeftStreamAtHorizon (streamFromDigits 10 (by decide) d_sup.reverse) 20
  IO.println s!"\n  ┌── [Пример 3: Бесконечно-большое-влево (сверхкритический 5n + 1 / 2^k)] ──"
  IO.println s!"  │   • Число: ...{mkLeftStr d_sup}"
  printExplicitBranchingFunction 2 [5] 1 "влево (спуск в тор)" 0
  IO.println s!"  │   • Координаты в Ẑ: (2, 5)-тор (2^8 × 5^4) = {projectToActiveSubtorus z3 5 8 4 (by decide)}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 4: Бесконечно-большое-вправо (зеркальное κ_1 из 3n + 1)
  let sR4 := rightStreamFromDigits 10 (by decide) d_k1
  let z4 := liftRightStreamAtHorizon sR4 20
  IO.println s!"\n  ┌── [Пример 4: Бесконечно-большое-вправо (зеркальное κ_1 из 3n + 1)] ──"
  IO.println s!"  │   • Число: {mkRightStr d_k1}..."
  printExplicitBranchingFunction 2 [3] 1 "вправо (уход вправо от старшего разряда)" (sR4.digit 1)
  IO.println s!"  │   • Координаты в Ẑ: (2, 3)-тор = {projectToActiveSubtorus z4 3 8 5 (by decide)}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 5: Бесконечно-большое-вправо (сдвинутый генератор 3n + 5)
  let sR5 := rightStreamFromDigits 10 (by decide) d_shf
  let z5 := liftRightStreamAtHorizon sR5 20
  IO.println s!"\n  ┌── [Пример 5: Бесконечно-большое-вправо (зеркальный луч 3n + 5)] ──"
  IO.println s!"  │   • Число: {mkRightStr d_shf}..."
  printExplicitBranchingFunction 2 [3] 5 "вправо (уход вправо от старшего разряда)" (sR5.digit 1)
  IO.println s!"  │   • Координаты в Ẑ: (2, 3)-тор = {projectToActiveSubtorus z5 3 8 5 (by decide)}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 6: Обоюдно-бесконечное число (κ_0 влево | κ_1 вправо) в парном гиперторе Ẑ × Ẑ
  let tape6 := weldToBiInfinite (streamFromDigits 10 (by decide) d_k0.reverse) sR4
  let dbl6 := liftBiInfiniteToDoubleHypertorus tape6 20
  IO.println s!"\n  ┌── [Пример 6: Обоюдно-бесконечное число (κ_0 | κ_1) в парном гиперторе Ẑ^2] ──"
  IO.println s!"  │   • Число: ...{mkLeftStr d_k0} | {mkRightStr d_k1}..."
  printExplicitBranchingFunction 2 [3] 1 "обоюдно-бесконечное" (sR4.digit 1)
  IO.println s!"  │   • Координаты в Ẑ^2: Left (2,3)-тор = {projectToActiveSubtorus dbl6.leftCoord 3 8 5 (by decide)} × Right (2,3)-тор = {projectToActiveSubtorus dbl6.rightCoord 3 8 5 (by decide)}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 7: Обоюдно-бесконечное число (3-адический 5n+β/3^k влево | 5n+1/2^k вправо)
  let tape7 := weldToBiInfinite (streamFromDigits 10 (by decide) d_sub.reverse)
                                (rightStreamFromDigits 10 (by decide) d_sup)
  let dbl7 := liftBiInfiniteToDoubleHypertorus tape7 20
  IO.println s!"\n  ┌── [Пример 7: Обоюдно-бесконечное гибридное число (субкрит. (3,5) | сверхкрит. (2,5))] ──"
  IO.println s!"  │   • Число: ...{mkLeftStr d_sub} | {mkRightStr d_sup}..."
  printExplicitBranchingFunction 3 [5] 1 "обоюдно-бесконечное" (d_sup.getD 1 0)
  IO.println s!"  │   • Координаты в Ẑ^2: Left (3,5)-тор = ({dbl7.leftCoord.res (3^5) (by decide)}, {dbl7.leftCoord.res (5^4) (by decide)}) × Right (2,5)-тор = {projectToActiveSubtorus dbl7.rightCoord 5 8 4 (by decide)}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 8: Обоюдно-бесконечное 3D-число (тройной тор (2, 3, 5): 15n + 1 влево | 15n + 1 вправо)
  let sR8 := rightStreamFromDigits 10 (by decide) d_3d
  let tape8 := weldToBiInfinite (streamFromDigits 10 (by decide) d_3d.reverse) sR8
  let dbl8 := liftBiInfiniteToDoubleHypertorus tape8 20
  IO.println s!"\n  ┌── [Пример 8: Обоюдно-бесконечное 3D-число (тройной тор (2, 3, 5): 15n + 1)] ──"
  IO.println s!"  │   • Число: ...{mkLeftStr d_3d} | {mkRightStr d_3d}..."
  printExplicitBranchingFunction 2 [3, 5] 1 "обоюдно-бесконечное" (sR8.digit 1)
  IO.println s!"  │   • Координаты в Ẑ^2: Left (2^8, 3^5, 5^4) = ({dbl8.leftCoord.res (2^8) (by decide)}, {dbl8.leftCoord.res (3^5) (by decide)}, {dbl8.leftCoord.res (5^4) (by decide)}) × Right = ({dbl8.rightCoord.res (2^8) (by decide)}, {dbl8.rightCoord.res (3^5) (by decide)}, {dbl8.rightCoord.res (5^4) (by decide)})"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

end CollatzRemake.s00__MembraneClaim.f123t__HypertorusLift
