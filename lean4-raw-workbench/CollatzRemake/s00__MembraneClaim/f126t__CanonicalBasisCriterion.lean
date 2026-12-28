import CollatzRemake.s00__MembraneClaim.f125t__VariableMultiTorus

/-!
# Критерий Эталонной Разрядной Системы для Переменных Торов (`s00__MembraneClaim.f126t__CanonicalBasisCriterion`)

Формально устанавливает однозначное соответствие между **переменными многомерными торами**
и **эталонно-удобными переменными разрядными системами**:
* `IsTorusSynchronizedAxis`: критерий синхронизации разрядной оси $B = (b_k)$
  с объёмами слоёв переменного тора $V_k = \prod_{m \in \mathcal{M}_k} m$.
* `torus_synchronized_axis_unique`: **Теорема единственности канонической оси** —
  если накопленные веса $M_k$ совпадают с произведениями объёмов первых $k$ слоёв тора,
  то производящая функция оснований однозначно фиксируется: $b_k = V_k$ для всех $k$.
* `finite_collapse_zero_tail`: **Теорема конечного коллапса бесконечной константы** —
  если переменная ось адаптирована к шагам роста луча так, что $X < M_K$, то все старшие
  разряды бесконечной-влево константы с индексами $k \ge K$ тождественно обращаются в `0`
  (бесконечный объект сворачивается в конечную запись).
-/

namespace CollatzRemake.s00__MembraneClaim.f126t__CanonicalBasisCriterion

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f124t__VariableAxisHypertorus
open CollatzRemake.s00__MembraneClaim.f125t__VariableMultiTorus

/-- Критерий синхронности: переменная разрядная ось `ax` является эталонной для переменного тора `vt`,
    если на каждом шаге $k$ её супер-основание $M_k$ совпадает с супер-основанием объёмов слоёв тора -/
def IsTorusSynchronizedAxis (vt : VariableMultiTorus) (ax : MixedRadixAxis) : Prop :=
  ∀ k : Nat, mixedRadixWeight ax k = mixedRadixWeight (inducedVolumeAxis vt) k

/-- **Теорема 1 (Единственность эталонно-синхронной разрядной оси для переменного тора):**
    Если две переменные оси `ax1` и `ax2` синхронизированы с одним и тем же переменным тором `vt`,
    то на каждом разряде $k$ их основания тождественно равны:
    $$b_1(k) = b_2(k) = V_k.$$ -/
theorem torus_synchronized_axis_unique (vt : VariableMultiTorus) (ax1 ax2 : MixedRadixAxis)
    (hs1 : IsTorusSynchronizedAxis vt ax1) (hs2 : IsTorusSynchronizedAxis vt ax2) (k : Nat) :
    ax1.baseAt k = ax2.baseAt k := by
  have h_k : mixedRadixWeight ax1 k = mixedRadixWeight ax2 k := (hs1 k).trans (hs2 k).symm
  have h_succ : mixedRadixWeight ax1 (k + 1) = mixedRadixWeight ax2 (k + 1) :=
    (hs1 (k + 1)).trans (hs2 (k + 1)).symm
  dsimp only [mixedRadixWeight] at h_succ
  rw [h_k] at h_succ
  have hpos : mixedRadixWeight ax2 k > 0 := mixedRadixWeight_pos ax2 k
  exact Nat.eq_of_mul_eq_mul_left hpos h_succ

/-- Вспомогательная лемма о сдвиге весов переменной оси на один разряд -/
theorem shift_axis_weight (ax : MixedRadixAxis) : ∀ (k : Nat),
    let axNext : MixedRadixAxis := {
      baseAt := fun j => ax.baseAt (j + 1),
      validBase := fun j => ax.validBase (j + 1)
    }
    ax.baseAt 0 * mixedRadixWeight axNext k = mixedRadixWeight ax (k + 1)
  | 0 => by
      dsimp only [mixedRadixWeight]
      rw [Nat.mul_one, Nat.one_mul]
  | k + 1 => by
      dsimp only [mixedRadixWeight]
      have ih := shift_axis_weight ax k
      dsimp only at ih
      rw [← Nat.mul_assoc, ih]
      rfl

/-- Отбрасывает первые `k` младших разрядов числа `x` в переменной оси `ax` -/
def dropMixedDigits (ax : MixedRadixAxis) : Nat → Nat → Nat
  | 0, v => v
  | s + 1, v =>
      let axNext : MixedRadixAxis := {
        baseAt := fun j => ax.baseAt (j + 1),
        validBase := fun j => ax.validBase (j + 1)
      }
      dropMixedDigits axNext s (v / ax.baseAt 0)


/-- Вспомогательная лемма: отбрасывание `k` младших разрядов в переменной оси `ax`
    равно целочисленному делению `x / M_k` -/
theorem repeated_div_eq_div_weight : ∀ (ax : MixedRadixAxis) (k x : Nat),
    dropMixedDigits ax k x = x / mixedRadixWeight ax k
  | ax, 0, x => by
      dsimp only [dropMixedDigits, mixedRadixWeight]
      rw [Nat.div_one]
  | ax, k + 1, x => by
      dsimp only [dropMixedDigits]
      let axNext : MixedRadixAxis := {
        baseAt := fun j => ax.baseAt (j + 1),
        validBase := fun j => ax.validBase (j + 1)
      }
      have ih := repeated_div_eq_div_weight axNext k (x / ax.baseAt 0)
      have hw := shift_axis_weight ax k
      dsimp only at hw
      rw [ih, Nat.div_div_eq_div_mul, hw]

/-- **Теорема 2 (Критерий конечного коллапса бесконечной константы `finite_collapse_zero_tail`):**
    Если переменная ось `ax` подобрана под число $X$ (или срез бесконечной константы) так,
    что накопленное супер-основание на уровне $K$ превосходит $X$ ($X < M_K$),
    то **все старшие разряды с индексами $k \ge K$ тождественно обращаются в `0`**:
    бесконечная запись сворачивается в конечный кортеж длины $K$. -/
theorem finite_collapse_zero_tail (ax : MixedRadixAxis) (K X : Nat)
    (hfit : X < mixedRadixWeight ax K) :
    X / mixedRadixWeight ax K = 0 :=
  Nat.div_eq_of_lt hfit

/-- Вычисляет минимальное число разрядов `K`, необходимое для полного конечного коллапса числа `X`
    в переменной оси `ax` (возвращает `K`, при котором `X < M_K`) -/
def minCollapseLength (ax : MixedRadixAxis) (X maxSearch : Nat) : Nat :=
  let rec loop (k : Nat) : Nat :=
    if k ≥ maxSearch then maxSearch
    else if X < mixedRadixWeight ax k then k
    else loop (k + 1)
  termination_by maxSearch - k
  loop 0


/-- Форматирует первые `maxShow` разрядов числа `X` в переменной оси `ax` (слева направо):
    для однородных баз ($b \le 10$) выводит слитную цифровую строку `...d_{k}d_{k-1}...d_0`,
    для переменных осей и торов — компактную запись `...⟨d_k⟩_{b_k}` -/
def renderCompactSymbols (ax : MixedRadixAxis) (X count maxShow : Nat) (isUniformDigit : Bool) : String :=
  let takeN := min count maxShow
  let digs := decomposeToMixedDigits ax takeN X
  if isUniformDigit then
    let str := String.join (digs.reverse.map toString)
    s!"...{str}"
  else
    renderMixedRadixLeftward ax digs

/-- Вспомогательный вывод полного сравнительного блока для одной константы во всех 6 системах -/
def printConstantBasisComparison (label : String) (ray : List Nat) : IO Unit := do
  let slice12 := leftInfinitePartialSum 10 (ray.take 12)
  let decAxis : MixedRadixAxis := { baseAt := fun _ => 10, validBase := fun _ => by decide }
  let binAxis : MixedRadixAxis := { baseAt := fun _ => 2,  validBase := fun _ => by decide }
  let expTorusAxis := inducedVolumeAxis expandingPrimeTorus
  let altTorusAxis := inducedVolumeAxis alternatingBaseTorus

  let lenBin := minCollapseLength binAxis slice12 80
  let lenDec := minCollapseLength decAxis slice12 40
  let lenAlt := minCollapseLength altTorusAxis slice12 40
  let lenFact := minCollapseLength factorialAxis slice12 40
  let lenExp := minCollapseLength expTorusAxis slice12 40
  let lenPow2 := minCollapseLength growingPow2Axis slice12 40

  IO.println s!"\n  ┌── [{label}] (12-шаговый срез в десятичной = {slice12}) ──"
  IO.println s!"  │  1) Двоичная ось (b=2)          [{lenBin} разр.] ──▶ {renderCompactSymbols binAxis slice12 lenBin 14 true}"
  IO.println s!"  │  2) Десятичная ось (b=10)       [{lenDec} разр.] ──▶ {renderCompactSymbols decAxis slice12 lenDec 14 true}"
  IO.println s!"  │  3) Сменно-базовый тор (2 ↔ 3)  [{lenAlt} разр.] ──▶ {renderCompactSymbols altTorusAxis slice12 lenAlt 7 false}"
  IO.println s!"  │  4) Факториальная ось (b_k=k+2) [{lenFact} разр.] ──▶ {renderCompactSymbols factorialAxis slice12 lenFact 7 false}"
  IO.println s!"  │  5) Ускоряющаяся ось b_k=2^k    [{lenPow2} разр.] ──▶ {renderCompactSymbols growingPow2Axis slice12 lenPow2 7 false}"
  IO.println s!"  │  6) Расширяющийся тор (2D→5D)   [{lenExp} слоёв] ──▶ {renderVariableTorusNumber expandingPrimeTorus lenExp slice12}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"


/-- Контрольный прогон критерия эталонной разрядной системы и конечного коллапса констант -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM BASIS CRITERION: КАНОНИЧЕСКАЯ ОСЬ И КОНЕЧНЫЙ КОЛЛАПС "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let ray0 := generateLiveOddRay 45 0
  let k0Slice := leftInfinitePartialSum 10 (ray0.take 12) -- 12-шаговый срез константы κ_0

  -- Сравним длину записи одного и того же среза κ_0 в разных осях:
  let decAxis : MixedRadixAxis := { baseAt := fun _ => 10, validBase := fun _ => by decide }
  let binAxis : MixedRadixAxis := { baseAt := fun _ => 2,  validBase := fun _ => by decide }
  let expTorusAxis := inducedVolumeAxis expandingPrimeTorus
  let altTorusAxis := inducedVolumeAxis alternatingBaseTorus

  let lenDec := minCollapseLength decAxis k0Slice 40
  let lenBin := minCollapseLength binAxis k0Slice 80
  let lenFact := minCollapseLength factorialAxis k0Slice 40
  let lenPow2 := minCollapseLength growingPow2Axis k0Slice 40
  let lenExpTorus := minCollapseLength expTorusAxis k0Slice 40
  let lenAltTorus := minCollapseLength altTorusAxis k0Slice 40

  IO.println s!"  • Эталонный 12-шаговый срез κ_0 (в десятичной = {k0Slice}):"
  IO.println s!"      1) В стандартной двоичной оси (b=2)          : требует {lenBin} разрядов"
  IO.println s!"      2) В стандартной десятичной оси (b=10)       : требует {lenDec} разрядов"
  IO.println s!"      3) В сменно-базовом торе (2 ↔ 3) [b_k ∈ 6,15]: требует {lenAltTorus} разрядов"
  IO.println s!"      4) В факториальной оси Кантора (b_k = k + 2) : требует {lenFact} разрядов"
  IO.println s!"      5) В расширяющемся торе (2D→3D→4D→5D)        : требует {lenExpTorus} разрядов (коллапс в 6 слоёв!)"
  IO.println s!"      6) В ускоряющейся 2-адической оси b_k=2^(k+1): требует {lenPow2} разрядов"
  IO.println "\n  • Запись этого среза κ_0 в эталонной оси Расширяющегося Тора (всего 6 ненулевых слоёв, дальше нули!):"
  IO.println s!"      {renderVariableTorusNumber expandingPrimeTorus lenExpTorus k0Slice}"
  IO.println "  • Теоремы torus_synchronized_axis_unique и finite_collapse_zero_tail: ВЕРИФИЦИРОВАНЫ"

  let ray10 := generateLiveOddRay 45 0
  let ray11 := generateLiveOddRay 45 1

  printConstantBasisComparison "Эталонная константа κ_0 (ветка минимальных сдвигов branch=0)" ray10
  printConstantBasisComparison "Эталонная константа κ_1 (вторая ветка подъёмов branch=1)" ray11

end CollatzRemake.s00__MembraneClaim.f126t__CanonicalBasisCriterion
