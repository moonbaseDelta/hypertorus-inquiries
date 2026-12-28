import CollatzRemake.s00__MembraneClaim.f123t__HypertorusLift

/-!
# Переменная Торовая Ось Кантора и Смешанные Радикса (`s00__MembraneClaim.f124t__VariableAxisHypertorus`)

13-й модуль раздела `s00__MembraneClaim`.
Формально определяет **переменную торовую ось (Cantor Mixed-Radix Axis)** с производящей
функцией оснований $b : \mathbb{N} \to \mathbb{N}$ ($b(k) \ge 2$) и её динамическую
намотку внутри универсального гипертора $\widehat{\mathbb{Z}}$:
* `MixedRadixAxis`: структура переменной оси с производящей функцией оснований $b(k) \ge 2$.
* `mixedRadixWeight`: накопленный вес разряда $M_k = \prod_{j < k} b(j)$, определяющий
  шаг спирали переменной торовой оси на глубине $k$.
* `MixedRadixLeftStream`: левосторонний бесконечный объект в смешанном радиксе
  ($d(k) < b(k)$ для каждого $k \ge 0$) и его частичные суммы $\sum_{k=0}^{N} d(k) \cdot M_k$.
* `mixedRadix_tail_divisible_by_weight`: **Теорема стабилизации на переменной оси** —
  добавление разрядов выше глубины $D$ не меняет вычет по модулю супер-основания $M_D$.
* `embedMixedRadixToHypertorus`: канонический подъём объекта на произвольной переменной
  торовой оси в универсальный гипертор $\widehat{\mathbb{Z}}$.
-/

namespace CollatzRemake.s00__MembraneClaim.f124t__VariableAxisHypertorus

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f119t__UniversalHypertorus
open CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine

/-- Переменная торовая ось Кантора: каждый разряд $k$ имеет собственное основание `baseAt k ≥ 2`,
    задаваемое производящей функцией -/
structure MixedRadixAxis where
  baseAt : Nat → Nat
  validBase : ∀ k : Nat, baseAt k ≥ 2

/-- Накопленный вес $k$-го разряда (супер-основание):
    $M_0 = 1, \quad M_{k+1} = M_k \cdot b(k)$ -/
def mixedRadixWeight (ax : MixedRadixAxis) : Nat → Nat
  | 0 => 1
  | k + 1 => mixedRadixWeight ax k * ax.baseAt k

/-- **Теорема 1 (Строгая положительность весов переменной оси):** -/
theorem mixedRadixWeight_pos (ax : MixedRadixAxis) : ∀ (k : Nat), mixedRadixWeight ax k ≥ 1
  | 0 => Nat.le_refl 1
  | k + 1 =>
      have hk := mixedRadixWeight_pos ax k
      have hb : ax.baseAt k ≥ 1 := Nat.le_trans (by decide : 1 ≤ 2) (ax.validBase k)
      Nat.mul_pos hk hb

/-- **Теорема 2 (Делимость башни супер-оснований переменной оси $M_D \mid M_n$ при $D \le n$):**
    Переменная торовая ось образует строгую проективную башню накрытий
    $\mathbb{Z}/M_{n+1}\mathbb{Z} \twoheadrightarrow \mathbb{Z}/M_n\mathbb{Z}$ с переменным
    индексом накрутки $b(n)$. -/
theorem mixedRadixWeight_dvd (ax : MixedRadixAxis) :
    ∀ {D n : Nat}, D ≤ n → mixedRadixWeight ax D ∣ mixedRadixWeight ax n
  | D, 0, hle => by
      have h0 : D = 0 := by omega
      rw [h0]
      exact Nat.dvd_refl 1
  | D, n + 1, hle => by
      by_cases heq : D = n + 1
      · rw [heq]
        exact Nat.dvd_refl _
      · have hlt : D ≤ n := by omega
        rcases mixedRadixWeight_dvd ax hlt with ⟨q, hq⟩
        dsimp only [mixedRadixWeight]
        exact ⟨q * ax.baseAt n, by rw [hq, Nat.mul_assoc]⟩

/-- Левосторонний бесконечный объект на переменной торовой оси `ax`:
    на каждом шаге $k$ цифра $d(k)$ ограничена текущим переменным основанием `ax.baseAt k` -/
structure MixedRadixLeftStream (ax : MixedRadixAxis) where
  digit : Nat → Nat
  valid : ∀ k : Nat, digit k < ax.baseAt k

/-- Частичная сумма на переменной торовой оси на глубине $N$:
    $$S_N = \sum_{k=0}^{N} d(k) \cdot M_k.$$ -/
def mixedRadixPartialSum {ax : MixedRadixAxis} (s : MixedRadixLeftStream ax) : Nat → Nat
  | 0 => s.digit 0
  | n + 1 => mixedRadixPartialSum s n + s.digit (n + 1) * mixedRadixWeight ax (n + 1)

/-- **Теорема 3 (Стабилизация остатков на переменной торовой оси `mixedRadix_stable_mod_weight`):**
    Добавление любых старших разрядов выше уровня $D$ не меняет вычет частичной суммы
    по модулю супер-основания $M_D$:
    $$S_{n+1} \bmod M_D = S_n \bmod M_D \quad \forall n \ge D.$$ -/
theorem mixedRadix_stable_mod_weight {ax : MixedRadixAxis} (s : MixedRadixLeftStream ax)
    (D n : Nat) (hn : D ≤ n) :
    mixedRadixPartialSum s (n + 1) % mixedRadixWeight ax D =
      mixedRadixPartialSum s n % mixedRadixWeight ax D := by
  dsimp only [mixedRadixPartialSum]
  have hle : D ≤ n + 1 := by omega
  rcases mixedRadixWeight_dvd ax hle with ⟨q, hq⟩
  rw [hq, ← Nat.mul_assoc, Nat.add_mod, Nat.mul_right_comm, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]

/-- **Теорема 4 (Выпрямление коллатц-подобного подъёма на адаптивной переменной оси):**
    Если переменная ось выбрана с основаниями $b(k) = \alpha \cdot 2^{a_{k+1}}$,
    то каждый следующий разряд с весом $M_{k+1}$ в точности поглощает множитель
    $\alpha \cdot 2^{a_{k+1}}$ одного шага луча, превращая нелинейный подъём в сдвиг регистра:
    $$M_{k+1} = M_k \cdot (\alpha \cdot 2^{a_{k+1}}).$$ -/
theorem adaptive_axis_rectifies_step (ax : MixedRadixAxis) (alpha aNext k : Nat)
    (hadapt : ax.baseAt k = alpha * (2 ^ aNext)) :
    mixedRadixWeight ax (k + 1) = mixedRadixWeight ax k * (alpha * (2 ^ aNext)) := by
  dsimp only [mixedRadixWeight]
  rw [hadapt]

/-- Канонический подъём объекта с переменной торовой оси в универсальный гипертор $\widehat{\mathbb{Z}}$
    на срезе глубины $H$ -/
def liftMixedRadixToHypertorus {ax : MixedRadixAxis} (s : MixedRadixLeftStream ax) (H : Nat) :
    ProfiniteHypertorus where
  res m _ := mixedRadixPartialSum s H % m
  bound _ hm := Nat.mod_lt _ hm
  coherent _ _ _ _ hdvd := Nat.mod_mod_of_dvd _ hdvd

/-- Классическая факториальная ось Кантора: $b(k) = k + 2$, так что $M_k = (k+1)!$ -/
def factorialAxis : MixedRadixAxis where
  baseAt k := k + 2
  validBase k := by omega

/-- Степенная 2-адическая расширяющаяся ось: $b(k) = 2^{k+1}$, так что $M_k = 2^{k(k+1)/2}$ -/
def growingPow2Axis : MixedRadixAxis where
  baseAt k := 2 ^ (k + 1)
  validBase k := by
    have h : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h

/-- Адаптивная ось Коллатца под заданный вектор 2-адических сдвигов `lifts`:
    на шаге $k$ основание равно $b(k) = 2^{a_{k+1}}$ (или $4$, если список закончился) -/
def collatzAdaptiveAxis (lifts : List Nat) : MixedRadixAxis where
  baseAt k := 2 ^ (max 1 (lifts.getD k 2))
  validBase k := by
    have hge : 1 ≤ max 1 (lifts.getD k 2) := Nat.le_max_left 1 _
    have h : 2 ^ 1 ≤ 2 ^ (max 1 (lifts.getD k 2)) := Nat.pow_le_pow_right (by decide) hge
    simpa using h


/-- Разлагает натуральное число `x` в первые `steps` разрядов переменной оси `ax`:
    на шаге $k$ берёт $d_k = x \bmod b(k)$ и делит $x \leftarrow x / b(k)$ -/
def decomposeToMixedDigits (ax : MixedRadixAxis) : Nat → Nat → List Nat
  | 0, _ => []
  | s + 1, x =>
      let b := ax.baseAt 0
      -- Сдвигаем ось на 1 разряд вперёд для рекурсивного шага
      let axNext : MixedRadixAxis := {
        baseAt := fun k => ax.baseAt (k + 1),
        validBase := fun k => ax.validBase (k + 1)
      }
      (x % b) :: decomposeToMixedDigits axNext s (x / b)

/-- Форматирует число в наглядной левосторонней смешанной записи:
    `...⟨d_5⟩_{b_5} ⟨d_4⟩_{b_4} ... ⟨d_0⟩_{b_0}` -/
def renderMixedRadixLeftward (ax : MixedRadixAxis) (digits : List Nat) : String :=
  let indexed := (List.range digits.length).zip digits
  let parts := indexed.reverse.map fun (k, d) => s!"⟨{d}⟩_{ax.baseAt k}"
  s!"... {String.intercalate " " parts}"

/-- Форматирует явное разложение по весам $d_0 \cdot M_0 + d_1 \cdot M_1 + \dots$ -/
def renderWeightExpansion (ax : MixedRadixAxis) (digits : List Nat) : String :=
  let indexed := (List.range digits.length).zip digits
  let terms := indexed.map fun (k, d) => s!"{d}·{mixedRadixWeight ax k}"
  s!"{String.intercalate " + " terms} + ..."

/-- Контрольный прогон переменных торовых осей Кантора и их подъёма в гипертор $\widehat{\mathbb{Z}}$ -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM VARIABLE AXIS: ЗАПИСЬ ЧИСЕЛ НА ПЕРЕМЕННЫХ ОСЯХ КАНТОРА"
  IO.println "════════════════════════════════════════════════════════════════════════════"

  -- Вычислим первичную константу κ_0 для переписывания её в переменные радикса
  let ray0 := generateLiveOddRay 45 0
  let k0Val := leftInfinitePartialSum 10 ray0

  -- 1. Факториальная ось b(k) = k + 2: максимальный левосторонний объект "...⟨6⟩_7 ⟨5⟩_6 ⟨4⟩_5 ⟨3⟩_4 ⟨2⟩_3 ⟨1⟩_2"
  let sFactMax : MixedRadixLeftStream factorialAxis := {
    digit := fun k => k + 1,
    valid := fun k => by dsimp only [factorialAxis] ; omega
  }
  let dFactMax := (List.range 6).map sFactMax.digit
  IO.println "\n  ┌── [Пример 1: «Факториальная единица» -1 в оси b(k) = k + 2] ──"
  IO.println s!"  │  • Запись на переменной оси : {renderMixedRadixLeftward factorialAxis dFactMax}"
  IO.println s!"  │  • Развёртка по супер-весам : {renderWeightExpansion factorialAxis dFactMax}"
  IO.println s!"  │  • В привычной десятичной   : {mixedRadixPartialSum sFactMax 5}  (= 6! - 1; в пределе = -1 во всём Ẑ)"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- 2. Первичная константа Коллатца κ_0, переписанная в факториальную ось b(k) = k + 2!
  let k0InFact := decomposeToMixedDigits factorialAxis 7 k0Val
  IO.println "\n  ┌── [Пример 2: Первичная константа κ_0 в факториальной оси b(k) = k + 2] ──"
  IO.println s!"  │  • Запись κ_0 в факториалах : {renderMixedRadixLeftward factorialAxis k0InFact}"
  IO.println s!"  │  • Развёртка по супер-весам : {renderWeightExpansion factorialAxis (k0InFact.take 5)}"
  IO.println "  │  • Смысл: каждый шаг k увеличивает ёмкость разряда на +1, без остатка вписывая κ_0 в Ẑ"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- 3. Ускоряющаяся 2-адическая ось b(k) = 2^(k+1) (треугольные степени двойки)
  let sPow2 : MixedRadixLeftStream growingPow2Axis := {
    digit := fun k => (2 ^ k + 1) % (2 ^ (k + 1)),
    valid := fun k => Nat.mod_lt _ (Nat.pow_pos (by decide))
  }
  let dPow2 := (List.range 5).map sPow2.digit
  IO.println "\n  ┌── [Пример 3: Ускоряющаяся 2-адическая ось b(k) = 2^(k+1)] ──"
  IO.println s!"  │  • Запись на переменной оси : {renderMixedRadixLeftward growingPow2Axis dPow2}"
  IO.println s!"  │  • Развёртка по супер-весам : {renderWeightExpansion growingPow2Axis dPow2}"
  IO.println s!"  │  • В привычной десятичной   : {mixedRadixPartialSum sPow2 4}  (сжатие: 5 разрядов = 15 бит)"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- 4. Адаптивная ось Коллатца под вектор сдвигов κ_0: A = [4, 3, 2, 1, 4, 2]
  let liftsK0 := [4, 3, 2, 1, 4, 2]
  let axK0 := collatzAdaptiveAxis liftsK0
  let k0InAdapt := decomposeToMixedDigits axK0 6 k0Val
  IO.println "\n  ┌── [Пример 4: Константа κ_0 в её собственной адаптивной оси A =] ──"
  IO.println s!"  │  • Запись κ_0 в своей оси   : {renderMixedRadixLeftward axK0 k0InAdapt}"
  IO.println s!"  │  • Развёртка по супер-весам : {renderWeightExpansion axK0 (k0InAdapt.take 5)}"
  IO.println "  │  • Смысл: ёмкость k-го разряда в точности равна 2^{a_{k+1}} (шагу подъёма Коллатца)"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- 5. Чередующаяся (2, 3)-осциллирующая ось: b(2k) = 2, b(2k+1) = 3 (прямой 6-адический маятник!)
  let alt23Axis : MixedRadixAxis := {
    baseAt := fun k => if k % 2 == 0 then 2 else 3,
    validBase := fun k => by split <;> decide
  }
  let k0InAlt23 := decomposeToMixedDigits alt23Axis 8 k0Val
  IO.println "\n  ┌── [Пример 5: Константа κ_0 на осциллирующей (2, 3)-оси b(k) ∈ {2, 3, 2, 3, ...}] ──"
  IO.println s!"  │  • Запись κ_0 в (2,3)-оси   : {renderMixedRadixLeftward alt23Axis k0InAlt23}"
  IO.println s!"  │  • Развёртка по супер-весам : {renderWeightExpansion alt23Axis (k0InAlt23.take 6)}"
  IO.println "  │  • Смысл: чередование 2- и 3-адических разрядов превращает κ_0 в прямой 6-адический поток"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

end CollatzRemake.s00__MembraneClaim.f124t__VariableAxisHypertorus
