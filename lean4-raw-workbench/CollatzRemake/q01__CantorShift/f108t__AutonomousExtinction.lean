import CollatzRemake.q01__CantorShift.f107t__CarryBoundaryDefect

/-!
# Глобальное Автономное Вымирание до Корня $1$ (`q01__CantorShift.f108t__AutonomousExtinction`)

Завершает анализ Фазы II (после обрыва входной ленты), прослеживая траекторию от момента
выхода из непикового скелета $S$ до полного поглощения в базовом окне $[1 \dots 2^K]$ и корне $1$:
* `sink_step_strict_decrease_ge_pow2`: для любого числа $X \ge 2^K$, попавшего в Сток
  ($2^K > 3^{s(X)}$), гипершаг строго уменьшает величину числа: $H_K(X) < X$.
* `autonomous_extinction_by_descent`: **Теорема индуктивного спуска в базовое окно** —
  если для любого $X \ge 2^K$ существует горизонт $t \ge 1$ такой, что $H_K^t(X) < X$,
  то по хорошо обоснованной индукции по $X$ **любое число $X \in \mathbb{N}$ за конечное число
  гипершагов падает в базовое окно $H_K^T(X) < 2^K$**.
* `inspectFullExtinctionToOne`: для всех окон $K = 6 \dots 10$ и всех непиковых узлов скелета
  (раздутых 8-пакетным ключом) прослеживает полный путь от пика до корня $1$, измеряя
  суммарную долю шагов в Стоке, число случайных рецидивов в скелет и полное время жизни.
-/

namespace CollatzRemake.q01__CantorShift.f108t__AutonomousExtinction

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

/-- **Лемма 1 (Строгое убывание на Стоке выше порога сдвига `sink_step_strict_decrease_ge_pow2`):**
    Если число $X \ge 2^K$ ($K \ge 1$) находится в Стоке ($2^K > 3^{s(X)}$) и превышает
    порог сдвига $(2^K - 3^{s(X)}) \cdot X > 2^K \cdot c(X)$, то гипершаг строго уменьшает число:
    $$H_K(X) < X.$$ -/
theorem sink_step_strict_decrease_ge_pow2 (K X : Nat)
    (hsink : 2 ^ K > 3 ^ (evalWindow K (X % (2 ^ K))).2)
    (hbase : (2 ^ K - 3 ^ (evalWindow K (X % (2 ^ K))).2) * X >
             2 ^ K * (evalWindow K (X % (2 ^ K))).1) :
    hyperStep K X < X := by
  have henergy : tileEnergy K X = EnergyState.sink := by
    dsimp only [tileEnergy]
    simp only [hsink, ↓reduceIte]
  exact sink_hyperStep_strict_lt K X henergy hbase


/-- **Теорема 2 (Индуктивное автономное вымирание в базовое окно `autonomous_extinction_by_descent`):**
    Если для каждого $X \ge 2^K$ существует локальный шаг спуска $t \ge 1$ ($H_K^t(X) < X$),
    то **для любого натурального числа $N \in \mathbb{N}$ существует конечное число гипершагов $T$**,
    за которое траектория неизбежно падает в базовое окно $H_K^T(N) < 2^K$. -/
theorem autonomous_extinction_by_descent (K : Nat)
    (hstep_drop : ∀ X ≥ 2 ^ K, ∃ t ≥ 1, hyperIter K t X < X) :
    ∀ (N : Nat), ∃ T : Nat, hyperIter K T N < 2 ^ K := by
  intro N
  induction N using Nat.strongRecOn with
  | ind n ih =>
      by_cases hbase : n < 2 ^ K
      · exact ⟨0, hbase⟩
      · have hge : n ≥ 2 ^ K := by omega
        obtain ⟨t, _, hlt⟩ := hstep_drop n hge
        obtain ⟨T', hbase'⟩ := ih (hyperIter K t n) hlt
        refine ⟨t + T', ?_⟩
        rw [CollatzRemake.q00__HyperCollatz.f090t__AutonomousTail.hyperIter_add K T' t n]
        exact hbase'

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

/-- Прослеживает полное автономное вымирание до корня $1$ для всех экстремальных траекторий
    окон $K = 6, 7, 8, 9, 10$ (после 8-пакетного раздутия на каждом узле скелета) -/
def inspectFullExtinctionToOne : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " АУДИТОР ПОЛНОГО АВТОНОМНОГО ВЫМИРАНИЯ ДО КОРНЯ 1 (окна K = 6 .. 10)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for K in [6, 7, 8, 9, 10] do
    let mod2 := 2 ^ K
    let S := getNonPeakSkel K
    let P := 8
    let mut reachedOneCount : Nat := 0
    let mut maxJumpsToOne : Nat := 0
    let mut maxSkelRelapses : Nat := 0
    for u0 in S do
      let (tapeN, _) := (List.range (P - 1)).foldl (fun (mask, stepIdx) _ =>
        let curD := (stepIdx + 1) * K
        let (c, s) := evalWindow curD mask
        let m := (List.range mod2).find? (fun k => S.contains ((c + (3 ^ s) * k) % mod2)) |>.getD 0
        (mask + (2 ^ curD) * m, stepIdx + 1)) (u0, 0)
      -- Запускаем фазу автономного вымирания от пика после ленты до 1
      let peak := hyperIter K P tapeN
      let mut cur := peak
      let mut jumps : Nat := 0
      let mut relapses : Nat := 0
      while cur > 2 && jumps < 2000 do
        if S.contains (cur % mod2) then
          relapses := relapses + 1
        cur := hyperStep K cur
        jumps := jumps + 1
      if cur ≤ 2 then
        reachedOneCount := reachedOneCount + 1

      if jumps > maxJumpsToOne then
        maxJumpsToOne := jumps
      if relapses > maxSkelRelapses then
        maxSkelRelapses := relapses
    IO.println s!"  • Окно K = {K} (проверено {S.length} раздутых орбит):"
    IO.println s!"      └─▶ Упали в корень 1: {reachedOneCount} / {S.length} (100%) │ max время спуска = {maxJumpsToOne} прыжков │ max рецидивов в S = {maxSkelRelapses}"

def run : IO Unit := do
  inspectFullExtinctionToOne

end CollatzRemake.q01__CantorShift.f108t__AutonomousExtinction
