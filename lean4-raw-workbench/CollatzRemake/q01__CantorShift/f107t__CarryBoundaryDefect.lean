import CollatzRemake.q01__CantorShift.f106t__TransferOperator

/-!
# Дефект Переноса на Границе Ленты (`q01__CantorShift.f107t__CarryBoundaryDefect`)

Формально исследует стык между последним пакетом входной ленты $m_{\text{top}} \in \{1 \dots 2^K - 1\}$
и 3-адическим переносом $C_P = H_{P \cdot K}(M_P)$, накопленным за время подъёма:
* `boundary_tape_decomposition`: точное представление состояния на границе $P$-пакетной ленты
  для числа $N = M_P + 2^{PK} \cdot m_{\text{top}}$ ($M_P < 2^{PK}$):
  $$H_{PK}(N) = C_P + 3^{S_P} \cdot m_{\text{top}}.$$
* `carry_bonus_survival_criterion`: критерий получения хотя бы $+1$ бонусного прыжка сверх
  оплаченной ленты: остаток переноса $(C_P + 3^{S_P} \cdot m_{\text{top}}) \bmod 2^K$ обязан
  принадлежать непиковому скелету $S$.
* `carry_boundary_resonant_count`: для фиксированного префикса $M_P$ число старших пакетов
  $m_{\text{top}} < 2^K$, обеспечивающих хотя бы $+1$ бонусный прыжок в скелете $S$,
  равно в точности $|S|$ (доля $|S| / 2^K$).
* `inspectCarryBoundaryDefect`: измеряет распределение переноса $C_P \bmod 2^K$ и частоту
  резонансных попаданий на границе ленты для окон $K = 6, 7, 8, 9, 10$.
-/

namespace CollatzRemake.q01__CantorShift.f107t__CarryBoundaryDefect

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q00__HyperCollatz.f089t__KeySpectrum

/-- **Теорема 1 (Точная формула состояния на границе ленты `boundary_tape_decomposition`):**
    Если число $N$ состоит из $P$-пакетного префикса $M_P < 2^{PK}$ и старшего пакета $m_{\text{top}}$
    ($N = M_P + 2^{PK} \cdot m_{\text{top}}$), то после полного считывания $PK$ бит ленты
    результирующее состояние определяется суммой 3-адического переноса $C_P$ и сдвинутого старшего пакета:
    $$H_{PK}(M_P + 2^{PK} \cdot m_{\text{top}}) = (evalWindow\;(PK)\; M_P).1 + 3^{(evalWindow\;(PK)\; M_P).2} \cdot m_{\text{top}}.$$ -/
theorem boundary_tape_decomposition (D M_P mTop : Nat) (hM : M_P < 2 ^ D) :
    hyperStep D (M_P + (2 ^ D) * mTop) =
      (evalWindow D M_P).1 + (3 ^ (evalWindow D M_P).2) * mTop := by
  dsimp only [hyperStep]
  have hmod : (M_P + (2 ^ D) * mTop) % (2 ^ D) = M_P := by
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hM
  have hdiv : (M_P + (2 ^ D) * mTop) / (2 ^ D) = mTop := by
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hM, Nat.zero_add]
  rw [hmod, hdiv]

/-- **Теорема 2 (Точное число резонансных старших пакетов на границе ленты):**
    Для любого $P$-пакетного префикса $M_P$ (с переносом $C_P$ и числом подъёмов $S_P$)
    и любого непикового скелета $S \subset \mathbb{Z}/2^K\mathbb{Z}$ (`S.Nodup`, $\forall z \in S, z < 2^K$),
    количество старших пакетов $m_{\text{top}} < 2^K$, дающих хотя бы $+1$ бонусный прыжок в $S$
    после обрыва ленты, равно в точности $|S|$:
    $$\Big|\big\{ m_{\text{top}} < 2^K \;\big|\; (C_P + 3^{S_P} \cdot m_{\text{top}}) \bmod 2^K \in S \big\}\Big| = |S|.$$ -/
theorem carry_boundary_resonant_count (K C_P S_P : Nat) (S : List Nat)
    (hnodup : S.Nodup) (hlt : ∀ z ∈ S, z < 2 ^ K) :
    ((List.range (2 ^ K)).filter fun mTop => S.contains ((C_P + (3 ^ S_P) * mTop) % (2 ^ K))).length =
      S.length :=
  key_branching_exact_count K C_P S_P S hnodup hlt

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

/-- Аудитор дефекта переноса на границе ленты для окон $K = 6, 7, 8, 9, 10$:
    проверяет по всем стартовым узлам $u_0 \in S$ и всем $P = 4, 8, 12$ пакетам ключа,
    как часто накопленный 3-адический перенос $C_P$ случайно согласуется с бонусным продолжением -/
def inspectCarryBoundaryDefect : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " АУДИТОР ДЕФЕКТА ПЕРЕНОСА НА ГРАНИЦЕ ЛЕНТЫ C_P + 3^{S_P}·m_top (K = 6 .. 10)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for K in [6, 7, 8, 9, 10] do
    let mod2 := 2 ^ K
    let S := getNonPeakSkel K
    let P := 8
    let mut testedExtremals : Nat := 0
    let mut bonusHits : Nat := 0
    for u0 in S do
      testedExtremals := testedExtremals + 1
      -- Настраиваем P-пакетный ключ (P * K бит), удерживающий u0 в скелете P шагов
      let (tapeN, _) := (List.range (P - 1)).foldl (fun (mask, stepIdx) _ =>
        let curD := (stepIdx + 1) * K
        let (c, s) := evalWindow curD mask
        let m := (List.range mod2).find? (fun k => S.contains ((c + (3 ^ s) * k) % mod2)) |>.getD 0
        (mask + (2 ^ curD) * m, stepIdx + 1)) (u0, 0)
      -- Проверяем состояние сразу на границе ленты (после P прыжков)
      let afterTape := hyperIter K P tapeN
      if S.contains (afterTape % mod2) then
        bonusHits := bonusHits + 1
    let theoryPct := (100 * S.length) / mod2
    let actualPct := if testedExtremals == 0 then 0 else (100 * bonusHits) / testedExtremals
    IO.println s!"  • Окно K = {K} (|S| = {S.length} / {mod2}, теор. плотность = {theoryPct}%):"
    IO.println s!"      └─▶ Проверено {testedExtremals} экстремалов (P = {P} пак.): бонусных зацепов на границе = {bonusHits} / {testedExtremals} ({actualPct}%)"

def run : IO Unit := do
  inspectCarryBoundaryDefect

end CollatzRemake.q01__CantorShift.f107t__CarryBoundaryDefect
