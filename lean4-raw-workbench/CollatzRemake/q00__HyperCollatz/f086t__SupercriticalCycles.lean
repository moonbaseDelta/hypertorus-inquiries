import CollatzRemake.q00__HyperCollatz.f085t__CoreAnatomy
import CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout

/-!
# Анализ и Теорема Выгорания Надкритических Циклов ($3^B > 2^A$) (`q00__HyperCollatz.f086t__SupercriticalCycles`)

Исследует надкритические контуры в непиковом скелете $\mathcal{C}_2 \setminus \{\bar{1}\}$
и доказывает их безусловное выгорание для любых окон $K$:
* `supercritical_has_no_fixed_point`: при $3^B > 2^A$ и $x_0 \ge 1$ равенство $2^A x_0 = 3^B x_0 + C$
  невозможно в натуральных числах — у надкритического цикла **не существует неподвижной точки** в $\mathbb{N}$.
* `supercritical_cycle_forced_burnout`: объединяет отсутствие неподвижной точки с `general_cycle_burnout_bound`,
  доказывая конечность числа оборотов $r$ ($2^{rA} \le |x_1 - x_0|$) для **каждого** числа $x_0 \ge 1$.
* `inspectAllSupercriticalCycles`: находит все надкритические циклы в непиковом скелете для $K = 4 \dots 8$
  (включая расширенный горизонт $p \le 12$ для $K = 7, 8$) и выводит их энергетические паспорта.
-/

namespace CollatzRemake.q00__HyperCollatz.f086t__SupercriticalCycles

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f080t__MatrixSemigroup
open CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

/-- **Теорема 1 (Отсутствие неподвижных точек у надкритического цикла):**
    Если матрица цикла $M = (A, B, C)$ является надкритической ($3^B > 2^A$),
    то для любого $x_0 \ge 1$ невозможно $M.\text{relates } x_0\; x_0$ ($2^A x_0 = 3^B x_0 + C$). -/
theorem supercritical_has_no_fixed_point (M : ScaleAffMat) (hsuper : 3 ^ M.b > 2 ^ M.a)
    (x0 : Nat) (hx0 : x0 ≥ 1) : ¬ M.relates x0 x0 := by
  dsimp only [ScaleAffMat.relates]
  intro heq
  have hlt : 2 ^ M.a * x0 < 3 ^ M.b * x0 := Nat.mul_lt_mul_of_pos_right hsuper (by omega)
  omega

/-- **Теорема 2 (Безусловное выгорание любого надкритического цикла):**
    Пусть $M = (A, B, C)$ — любой надкритический цикл ($3^B > 2^A$).
    Тогда для **любой** орбиты $x_0 \mapsto x_1 \mapsto \dots \mapsto x_{r+1}$ с $x_0 \ge 1$
    число непрерывных оборотов $r$ вокруг этого цикла строго ограничено сверху:
    $$2^{r \cdot A} \le |x_1 - x_0|.$$ -/
theorem supercritical_cycle_forced_burnout (M : ScaleAffMat) (hsuper : 3 ^ M.b > 2 ^ M.a)
    (r : Nat) (x : Nat → Nat) (hx0 : x 0 ≥ 1)
    (hrel : ∀ i ≤ r, M.relates (x i) (x (i + 1))) :
    2 ^ (r * M.a) ≤ natDist (x 1) (x 0) := by
  have hne : x 1 ≠ x 0 := by
    intro heq
    have hfix : M.relates (x 0) (x 0) := by
      have h0 := hrel 0 (Nat.zero_le r)
      rw [heq] at h0
      exact h0
    exact supercritical_has_no_fixed_point M hsuper (x 0) hx0 hfix
  exact general_cycle_burnout_bound M r x hrel hne

/-- Ищет исключительно НАДКРИТИЧЕСКИЕ простые циклы ($3^S > 2^{pK}$) длины `p ≤ maxLen`
    в непиковом скелете $\mathcal{C}_2 \setminus \{\bar{1}\}$ -/
private def findSupercriticalCycles (skel : FiniteZeroMagma) (coreSyms : List Nat) (K maxLen : Nat) :
    List (Nat × List Nat × Nat) :=
  let dim := skel.size
  let peakIdx := dim - 1
  let nodes := ((List.range (dim - 1)).map (· + 1)).filter (· != peakIdx)
  let adj (u : Nat) : List Nat :=
    nodes.filterMap fun y =>
      let v := skel.op u y
      if v != 0 && v != peakIdx then some v else none
  let rec dfs (rem : Nat) (start cur : Nat) (path : List Nat) : List (List Nat) :=
    match rem with
    | 0 => []
    | f + 1 =>
        let nexts := adj cur
        let found := if nexts.contains start then [path] else []
        let deeper := nexts.flatMap fun v =>
          if v > start && !path.contains v then
            dfs f start v (path ++ [v])
          else
            []
        found ++ deeper
  let rawCycles := nodes.flatMap fun s => dfs maxLen s s [s]
  rawCycles.filterMap fun cyc =>
    let p := cyc.length
    let origTiles := cyc.map fun idx => coreSyms.getD (idx - 1) 0
    let sumS := origTiles.foldl (fun acc y => acc + (evalWindow K y).2) 0
    if (3 ^ sumS : Nat) > (2 ^ (p * K) : Nat) then
      some (p, origTiles, sumS)
    else
      none

/-- Восстанавливает актуальные нечётные остатки `y < 2^K` для узлов предельного скелета -/
private def getSkeletonResidues (K : Nat) : FiniteZeroMagma × List Nat :=
  let M := buildRealHyperMagma K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let rec loop (fuel : Nat) (curM : FiniteZeroMagma) (curSyms : List Nat) : FiniteZeroMagma × List Nat :=
    match fuel with
    | 0 => (curM, curSyms)
    | f + 1 =>
        let (nextM, keptIndices) := extractNonNilpotentCore curM 2
        if nextM.size == curM.size then (curM, curSyms)
        else
          let nextSyms := keptIndices.map fun idx => curSyms.getD (idx - 1) 0
          loop f nextM nextSyms
  loop 20 M activeCols

/-- Выводит полный энергетический паспорт всех надкритических циклов для окон $K = 4 \dots 8$ -/
def inspectAllSupercriticalCycles : IO Unit := do
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ДЕТЕКТОР НАДКРИТИЧЕСКИХ ЦИКЛОВ В НЕПИКОВОМ СКЕЛЕТЕ C_2 \\ 1̄ (3^S > 2^(pK))"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  for (K, maxP) in [(4, 8), (5, 8), (6, 10), (7, 12), (8, 12)] do
    let (skel, residues) := getSkeletonResidues K
    let supCycles := findSupercriticalCycles skel residues K maxP
    IO.println s!"  • Окно K = {K} (поиск длины p ≤ {maxP}): найдено надкритических циклов = {supCycles.length}"
    for (p, tiles, sumS) in supCycles do
      let sProfile := tiles.map fun y => (evalWindow K y).2
      IO.println s!"      └─▶ Длина p = {p} (A = {p * K} тактов) | плитки y = {tiles} | профили s = {sProfile} | рост 3^{sumS} > 2^{p * K}"

def run : IO Unit := do
  inspectAllSupercriticalCycles

end CollatzRemake.q00__HyperCollatz.f086t__SupercriticalCycles
