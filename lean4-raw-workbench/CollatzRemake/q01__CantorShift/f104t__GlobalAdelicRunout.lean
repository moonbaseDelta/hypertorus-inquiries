import CollatzRemake.q01__CantorShift.f103t__PrePeakEscape
import CollatzRemake.q00__HyperCollatz.f091t__TapeClosure

/-!
# Глобальная Оценка Полного Выбега Траектории (`q01__CantorShift.f104t__GlobalAdelicRunout`)

Связывает **адельный баланс** (Фаза I: выгорание 2-адического резерва $v_2(|x - y|)$
на протяжении $P$ макро-прыжков вдоль эталонного луча $y$) и **автономный побег хвоста**
(Фаза II: гарантированный выброс из непикового скелета $S$ за $\le |S|$ шагов) в единую
неасимптотическую теорему полного времени жизни орбиты в зоне обитания:
* `global_adelic_runout_bound`: **теорема сквозного выбега** —
  для любого числа $x \neq y$, совпадающего с эталоном $y$ на протяжении $P$ макро-прыжков:
  1. Адельный ресурс отклонения ограничен сверху: $2^{P \cdot K} \cdot \text{odd}(|x - y|) \le |x - y|$;
  2. Существует шаг $T_{\text{esc}} \le P + |S|$, на котором траектория покидает скелет $S$:
     $H_K^{T_{\text{esc}}}(x) \notin S$.
* `inspectGlobalRunoutBudget`: вычислительный аудитор полного бюджета времени жизни
  $\tau_{\text{total}} = \tau_{\text{Phase I}} + \tau_{\text{Phase II}}$ до падения ниже порога $2^K$.
-/

namespace CollatzRemake.q01__CantorShift.f104t__GlobalAdelicRunout

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q00__HyperCollatz.f091t__TapeClosure
open CollatzRemake.q01__CantorShift.f098t__AdelicBalance
open CollatzRemake.q01__CantorShift.f101t__AdelicSlipBarrier

/-- **Теорема (Сквозной адельный закон полного выбега `global_adelic_runout_bound`):**
    Пусть $S$ — конечный непиковый скелет без автономных циклов длины $p \in [1 \dots |S|]$,
    и $K \ge 1$. Пусть натуральное число $x \neq y$ имитирует эталонную орбиту $y$ на протяжении
    $P$ макро-прыжков ($\forall i < P,\; H_K^i(x) \bmod 2^K = H_K^i(y) \bmod 2^K$).
    Тогда:
    1. Начальное отклонение $|x - y|$ удовлетворяет адельному барьеру:
       $$2^{P \cdot K} \cdot \text{odd}(|x - y|) \le |x - y|;$$
    2. Существует момент $T_{\text{esc}} \le P + |S|$, на котором орбита $x$ покидает скелет $S$:
       $$H_K^{T_{\text{esc}}}(x) \notin S.$$ -/
theorem global_adelic_runout_bound (K P : Nat) (hK : K ≥ 1) (S : List Nat)
    (hno_cycles : ∀ z ∈ S, ∀ p : Nat, 1 ≤ p → p ≤ S.length → hyperIter K p z ≠ z)
    (x y : Nat) (hne : x ≠ y)
    (hsame : ∀ i < P, (hyperIter K i x) % (2 ^ K) = (hyperIter K i y) % (2 ^ K)) :
    (2 ^ (P * K)) * (splitTwoAdic (natDist x y)).2 ≤ natDist x y ∧
    ∃ T_esc ≤ P + S.length, hyperIter K T_esc x ∉ S := by
  have hadelic := adelic_slip_burnout_horizon K P x y hK hne hsame
  obtain ⟨t, ht_le, hescape⟩ := two_phase_tape_closure K P S hno_cycles x
  refine ⟨hadelic, P + t, by omega, hescape⟩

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

/-- Аудитор полного бюджета времени жизни орбиты (`Phase I + Phase II -> Base Window`)
    для экстремалов с адельным запасом точности $v_0 \in \{16, 32, 48, 64\}$ бит ($K = 8$) -/
def inspectGlobalRunoutBudget : IO Unit := do
  let K := 8
  let mod2 := 256
  let S := getNonPeakSkel K
  -- Эталонный 80-битный луч y для петли C1 [103] (1931 * y + 2579 ≡ 0 mod 2^80)
  let rec liftC1 (curD curY : Nat) : Nat :=
    if curD ≥ 80 then curY
    else
      let nextD := curD + 8
      let m := (List.range 256).find? (fun k =>
        (1931 * (curY + (2 ^ curD) * k) + 2579) % (2 ^ nextD) == 0) |>.getD 0
      liftC1 nextD (curY + (2 ^ curD) * m)
  let yRef := liftC1 0 0
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " АУДИТОР ПОЛНОГО АДЕЛЬНОГО ВЫБЕГА: ФАЗА I + ФАЗА II -> БАЗОВОЕ ОКНО (K = 8)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for v0 in [16, 32, 48, 64] do
    let P := v0 / K
    -- Строим возмущённое число x = (yRef % 2^v0) + 2^v0 (минимальное число с запасом v_2(|x - y|) = v0)
    let x := (yRef % (2 ^ v0)) + (2 ^ v0)
    -- Прогоняем до полного спуска ниже 2^K = 256
    let mut cur := x
    let mut tTotal : Nat := 0
    let mut firstEscape : Nat := 0
    let mut escaped := false
    while cur > mod2 && tTotal < 500 do
      if !escaped && !S.contains (cur % mod2) then
        firstEscape := tTotal
        escaped := true
      cur := hyperStep K cur
      tTotal := tTotal + 1
    IO.println s!"  • Запас v_0 = {v0} бит (P = {P} пак. ключа) | x = {x}:"
    IO.println s!"      ├─▶ Выброс из скелета S: на шаге T_esc = {firstEscape} (теоретический потолок ≤ {P + S.length})"
    IO.println s!"      └─▶ Полный спуск ниже 256: за {tTotal} прыжков (= {tTotal * K} тактов Терраса)"

def run : IO Unit := do
  inspectGlobalRunoutBudget

end CollatzRemake.q01__CantorShift.f104t__GlobalAdelicRunout
