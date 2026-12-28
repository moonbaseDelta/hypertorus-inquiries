import CollatzRemake.q00__HyperCollatz.f080t__MatrixSemigroup

/-!
# Общая Теорема 2-адического Выгорания Произвольных Циклов (`q00__HyperCollatz.f081t__CycleBurnout`)

Обобщает теорему выгорания верхнего этажа (`TopLevelBurnout`) на **любую** матрицу цикла
$M = (A, B, C)$ в полугруппе `ScaleAffMat` (аналог Малой теоремы Ферма о конечности порядка):
* `cycle_orbit_step_diff`: на каждом обороте цикла $2^A \cdot \Delta_{i+1} = 3^B \cdot \Delta_i$,
  где $\Delta_i = |x_{i+1} - x_i|$ — отклонение от неподвижной точки.
* `cycle_orbit_r_steps_diff`: за $r$ оборотов цикла выполняется
  $$2^{r \cdot A} \cdot |x_{r+1} - x_r| = 3^{r \cdot B} \cdot |x_1 - x_0|.$$
* `general_cycle_burnout_bound`: если орбита не совпадает с точной неподвижной точкой ($x_1 \neq x_0$),
  то $2^{r \cdot A} \le |x_1 - x_0|$ (так как $\gcd(2^{rA}, 3^{rB}) = 1$, степень двойки $2^{rA}$ обязана
  нацело делить начальное отклонение $|x_1 - x_0| \ge 1$). Тем самым **любой квази-цикл в конечной
  таблице Кэли $A_K \times A_K \to A_K$ имеет конечный ресурс удержания и гарантированно разрывается**.
* `inspectCycleCapacity`: вычислительный зонд, демонстрирующий конечную 2-адическую ёмкость
  нетривиальных циклов таблицы Кэли $A_6 \times A_6 \to A_6$ на реальных `BigInt`-числах.
-/

namespace CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f080t__MatrixSemigroup

/-- Модуль разности двух натуральных чисел $|x - y|$ -/
def natDist (x y : Nat) : Nat :=
  if x ≥ y then x - y else y - x

theorem natDist_eq_zero_iff (x y : Nat) : natDist x y = 0 ↔ x = y := by
  dsimp only [natDist]
  by_cases h : x ≥ y
  · simp [h]; omega
  · simp [h]; omega

/-- Тождество масштабирования модуля разности: $k \cdot |x - y| = |k \cdot x - k \cdot y|$ -/
theorem mul_natDist (k x y : Nat) : k * natDist x y = natDist (k * x) (k * y) := by
  dsimp only [natDist]
  by_cases h : x ≥ y
  · have hmul : k * x ≥ k * y := Nat.mul_le_mul_left k h
    simp [h, hmul, Nat.mul_sub]
  · have hlt : x < y := by omega
    by_cases hk : k = 0
    · subst hk; simp
    · have hmul_lt : k * x < k * y := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      have hnot : ¬ (k * x ≥ k * y) := by omega
      simp [h, hnot, Nat.mul_sub]

/-- **Теорема 1 (Закон сокращения сдвига $C$ на соседних оборотах цикла):**
    Если $M = (A, B, C)$ переводит $x_0 \mapsto x_1$ и $x_1 \mapsto x_2$,
    то $2^A \cdot |x_2 - x_1| = 3^B \cdot |x_1 - x_0|$. -/
theorem cycle_orbit_step_diff (M : ScaleAffMat) (x0 x1 x2 : Nat)
    (h1 : M.relates x0 x1) (h2 : M.relates x1 x2) :
    (2 ^ M.a) * natDist x2 x1 = (3 ^ M.b) * natDist x1 x0 := by
  dsimp only [ScaleAffMat.relates] at h1 h2
  rw [mul_natDist (2 ^ M.a) x2 x1, mul_natDist (3 ^ M.b) x1 x0, h1, h2]
  dsimp only [natDist]
  by_cases h : 3 ^ M.b * x1 + M.c ≥ 3 ^ M.b * x0 + M.c
  · have h' : 3 ^ M.b * x1 ≥ 3 ^ M.b * x0 := by omega
    simp [h, h']; omega
  · have h' : ¬ (3 ^ M.b * x1 ≥ 3 ^ M.b * x0) := by omega
    simp [h, h']; omega

/-- **Теорема 2 (Накопление 2-адического истощения за $r$ оборотов цикла):**
    Для любой цепочки $x_0 \mapsto x_1 \mapsto \dots \mapsto x_{r+1}$ под действием матрицы $M = (A, B, C)$
    выполняется
    $$2^{r \cdot A} \cdot |x_{r+1} - x_r| = 3^{r \cdot B} \cdot |x_1 - x_0|.$$ -/
theorem cycle_orbit_r_steps_diff (M : ScaleAffMat) : ∀ (r : Nat) (x : Nat → Nat),
    (∀ i ≤ r, M.relates (x i) (x (i + 1))) →
    (2 ^ (r * M.a)) * natDist (x (r + 1)) (x r) = (3 ^ (r * M.b)) * natDist (x 1) (x 0)
  | 0, x, _ => by simp
  | r + 1, x, hrel => by
      have ih := cycle_orbit_r_steps_diff M r x (fun i hi => hrel i (by omega))
      have hlast := cycle_orbit_step_diff M (x r) (x (r + 1)) (x (r + 2))
        (hrel r (by omega)) (hrel (r + 1) (by omega))
      have ha : (r + 1) * M.a = r * M.a + M.a := Nat.succ_mul r M.a
      have hb : (r + 1) * M.b = r * M.b + M.b := Nat.succ_mul r M.b
      rw [ha, hb, Nat.pow_add, Nat.pow_add]
      calc (2 ^ (r * M.a) * 2 ^ M.a) * natDist (x (r + 2)) (x (r + 1))
          = 2 ^ (r * M.a) * (2 ^ M.a * natDist (x (r + 2)) (x (r + 1))) := by rw [Nat.mul_assoc]
        _ = 2 ^ (r * M.a) * (3 ^ M.b * natDist (x (r + 1)) (x r)) := by rw [hlast]
        _ = 3 ^ M.b * (2 ^ (r * M.a) * natDist (x (r + 1)) (x r)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (r * M.a)) (3 ^ M.b), Nat.mul_assoc]
        _ = 3 ^ M.b * (3 ^ (r * M.b) * natDist (x 1) (x 0)) := by rw [ih]
        _ = (3 ^ (r * M.b) * 3 ^ M.b) * natDist (x 1) (x 0) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ M.b) (3 ^ (r * M.b))]

/-- **Теорема 3 (Общая Теорема Выгорания Циклов `general_cycle_burnout_bound`):**
    Если орбита $x_0 \mapsto x_1 \mapsto \dots \mapsto x_{r+1}$ совершает $r$ оборотов вокруг матрицы
    $M = (A, B, C)$ и при этом $x_1 \neq x_0$ (орбита не стоит в точной неподвижной точке),
    то степень двойки $2^{r \cdot A}$ обязана делить начальное отклонение $|x_1 - x_0| \ge 1$,
    и следовательно выполняется **строгая верхняя граница числа оборотов**:
    $$2^{r \cdot A} \le |x_1 - x_0|.$$ -/
theorem general_cycle_burnout_bound (M : ScaleAffMat) (r : Nat) (x : Nat → Nat)
    (hrel : ∀ i ≤ r, M.relates (x i) (x (i + 1)))
    (hne : x 1 ≠ x 0) :
    2 ^ (r * M.a) ≤ natDist (x 1) (x 0) := by
  have heq := cycle_orbit_r_steps_diff M r x hrel
  have hdist_pos : natDist (x 1) (x 0) ≥ 1 := by
    have hnz : natDist (x 1) (x 0) ≠ 0 := fun h0 => hne ((natDist_eq_zero_iff (x 1) (x 0)).mp h0)
    omega
  -- Поскольку gcd(2^{rA}, 3^{rB}) = 1, из 2^{rA} ∣ 3^{rB} * |x1 - x0| следует 2^{rA} ∣ |x1 - x0|
  have hdvd_prod : 2 ^ (r * M.a) ∣ 3 ^ (r * M.b) * natDist (x 1) (x 0) :=
    ⟨natDist (x (r + 1)) (x r), heq.symm⟩
  have hcop : Nat.Coprime (2 ^ (r * M.a)) (3 ^ (r * M.b)) :=
    Nat.Coprime.pow (r * M.a) (r * M.b) (by decide : Nat.Coprime 2 3)
  have hdvd : 2 ^ (r * M.a) ∣ natDist (x 1) (x 0) :=
    hcop.dvd_of_dvd_mul_left hdvd_prod
  exact Nat.le_of_dvd hdist_pos hdvd

/-- Вычислительный зонд: проверяет, сколько оборотов подряд выдерживает `BigInt`-число
    на произвольном цикле из таблицы Кэли $A_6 \times A_6 \to A_6$ (например, на 2-цикле `27 ↔ 31̄`) -/
def inspectCycleCapacity : IO Unit := do
  -- Рассмотрим 2-шаговый цикл на модуле 64: y0 = 27 -> y1 = 59 (5̄) -> y2 = 27 (период A = 12 тактов)
  let y0 := 27
  let (c6_0, s6_0) := evalWindow 6 y0
  -- Находим m0 < 64 такое, что T^6(27 + 64*m0) ≡ 59 (mod 64)
  let m0 := (List.range 64).find? (fun m => (c6_0 + (3 ^ s6_0) * m) % 64 == 59) |>.getD 0
  let y12 := y0 + 64 * m0
  let (c12, s12) := evalWindow 12 y12
  -- Находим m1 < 64 такое, что T^12(y12 + 4096*m1) ≡ 27 (mod 64)
  let m1 := (List.range 64).find? (fun m => (c12 + (3 ^ s12) * m) % 64 == 27) |>.getD 0
  let cycleMask := y12 + 4096 * m1 -- 18-битная маска входа в цикл (27 -> 59 -> 27)
  let (c18, s18) := evalWindow 18 cycleMask
  let cShift := (2 ^ 18) * c18 - (3 ^ s18) * cycleMask
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ПРОВЕРКА ТЕОРЕМЫ ВЫГОРАНИЯ НА ЦИКЛЕ ТАБЛИЦЫ КЭЛИ (27 ──▶ 5̄ ──▶ 27, A = 18 тактов)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Матрица цикла M = (A=18, B={s18}, C={cShift}) | маска входа = {cycleMask} (mod 2^18)"
  -- Запускаем BigInt с заложенным 4-кратным запасом 2-адической ёмкости (72 бита настройки!)
  -- Ищем x0 ≡ cycleMask (mod 2^18) с максимальным числом оборотов по циклу
  let rec findM18 (cCur sCur m fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        if (cCur + (3 ^ sCur) * m) % (2 ^ 18) == cycleMask then m
        else findM18 cCur sCur (m + 1) f
  let rec buildResonantStart (rem step curMask : Nat) : Nat :=
    match rem with
    | 0 => curMask
    | f + 1 =>
        let curD := 18 * (step + 1)
        let (cCur, sCur) := evalWindow curD curMask
        let mNext := findM18 cCur sCur 0 (2 ^ 18 + 1)
        buildResonantStart f (step + 1) (curMask + (2 ^ curD) * mNext)
  let xStart := buildResonantStart 4 0 cycleMask
  IO.println s!"  • Построено резонансное BigInt-число x_0 = {xStart}"
  let mut cur := xStart
  for turn in List.range 6 do
    let remMod := cur % (2 ^ 18)
    let inCycle := remMod == cycleMask
    let nxt := hyperStep 18 cur
    IO.println s!"    [Оборот #{turn}] остаток mod 2^18 = {remMod} ({if inCycle then "ВНУТРИ ЦИКЛА" else "СРЫВ С ЦИКЛА!"}) ──▶ {nxt}"
    cur := nxt

/-- Универсальный конструктор произвольного цикла длины `p` из списка упрямых столбцов `path`
    и стресс-тест на неспециализированных числах `N = 2^256 + 1337 * k + mask` -/
def inspectArbitraryCycleBurnout (label : String) (cycleMask : Nat) (periodA : Nat) : IO Unit := do
  let mod2 := 2 ^ periodA
  let (cOut, sOut) := evalWindow periodA cycleMask
  let cShift := mod2 * cOut - (3 ^ sOut) * cycleMask
  IO.println s!"\n--- Стресс-тест произвольного цикла: {label} (A = {periodA}, B = {sOut}, маска = {cycleMask}) ---"
  let mut maxTurns : Nat := 0
  let mut bestN : Nat := 0
  -- Прогоняем 2000 неспециализированных 256-битных чисел из данного класса вычетов
  for k in List.range 2000 do
    let startN := (2 ^ 256) + mod2 * (1337 * k + 1) + cycleMask
    let rec countTurns (rem turns cur : Nat) : Nat :=
      match rem with
      | 0 => turns
      | f + 1 =>
          if cur % mod2 == cycleMask then
            countTurns f (turns + 1) (hyperStep periodA cur)
          else
            turns
    let t := countTurns 30 0 startN
    if t > maxTurns then
      maxTurns := t
      bestN := startN
  IO.println s!"  • На 2000 неспециализированных 256-битных числах: макс. удержание = {maxTurns} оборотов подряд!"
  IO.println s!"  • Накопленный сдвиг C = {cShift} (дефект резонанса δ = {cShift % (if 3^sOut > mod2 then 3^sOut - mod2 else mod2 - 3^sOut)})"
  if bestN > 0 then
    IO.println s!"  • Пример срыва лучшего кандидата (N mod 2^{periodA} = {bestN % mod2}):"
    let mut cur := bestN
    for turn in List.range (maxTurns + 2) do
      let rem := cur % mod2
      IO.println s!"      [Оборот #{turn}] остаток = {rem} ({if rem == cycleMask then "в цикле" else "СРЫВ!"})"
      cur := hyperStep periodA cur


def run : IO Unit := do
  inspectCycleCapacity

  -- 1. Неподвижная точка 1-го порядка в A_6: остаток 27 (mod 64) переходит сам в себя (m=16) за A = 12 тактов
  inspectArbitraryCycleBurnout "1-цикл (27 ──▶ 27)" (27 + 64 * 16) 12
  -- 2. Двухшаговый цикл: 27 ──▶ 5̄ (59) ──▶ 27 (полный период A = 18 тактов)
  inspectArbitraryCycleBurnout "2-цикл (27 ──▶ 5̄ ──▶ 27)" 232475 18
  -- 3. Несимметричный резонансный остаток на горизонте A = 14 тактов (маска 15999 mod 2^14)
  inspectArbitraryCycleBurnout "Упрямый 14-битный резонанс (15999 mod 2^14)" 15999 14

  inspectArbitraryCycleBurnout "??" 5432 123
  inspectArbitraryCycleBurnout "???" 99999 999

end CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout
