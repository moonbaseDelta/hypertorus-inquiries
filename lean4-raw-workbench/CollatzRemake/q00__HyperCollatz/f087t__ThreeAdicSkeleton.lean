import CollatzRemake.q00__HyperCollatz.f086t__SupercriticalCycles

/-!
# Наложение 3-адического Фильтра на Предельный Скелет $\mathcal{C}_2$ (`q00__HyperCollatz.f087t__ThreeAdicSkeleton`)

Сращивает 3-адическую арифметику с ненильпотентным скелетом магмы:
* `hyperStep_mod_three_invariant`: если $s(x) \ge 1$, то $H_K(x + 2^K \cdot y) \bmod 3 = c(x) \bmod 3$
  независимо от множителя $y$ (3-адическая заморозка вычета).
* `inspectThreeAdicSkeletonFilter`: проверяет каждое ребро и каждый надкритический цикл
  предельного скелета $\mathcal{C}_2$ ($K = 6, 7, 8, 9$) на 3-адическую допустимость и
  двухшаговое удержание внутри скелета.
-/

namespace CollatzRemake.q00__HyperCollatz.f087t__ThreeAdicSkeleton

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

/-- **Теорема 1 (3-адическая заморозка выхода гипершага):**
    Если плитка $x < 2^K$ делает хотя бы один нечётный подъём ($s(x) \ge 1$),
    то остаток выхода $H_K(x + 2^K \cdot y) \bmod 3$ **полностью определяется младшей плиткой $x$**
    и не зависит от старшего множителя $y$:
    $$H_K(x + 2^K \cdot y) \bmod 3 = c(x) \bmod 3.$$ -/
theorem hyperStep_mod_three_invariant (K x y : Nat) (hx : x < 2 ^ K)
    (hs : (evalWindow K x).2 ≥ 1) :
    (hyperStep K (x + (2 ^ K) * y)) % 3 = (evalWindow K x).1 % 3 := by
  dsimp only [hyperStep]
  have hmod : (x + (2 ^ K) * y) % (2 ^ K) = x := by
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hx
  have hdiv : (x + (2 ^ K) * y) / (2 ^ K) = y := by
    have hp : 2 ^ K > 0 := Nat.pow_pos (by decide)
    rw [Nat.add_mul_div_left x y hp, Nat.div_eq_of_lt hx]
    omega
  rw [hmod, hdiv]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (evalWindow K x).2 ≠ 0)
  rw [hk, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- Восстанавливает предельный скелет $\mathcal{C}_2$ и точные нечётные вычеты $y < 2^K$ -/
private def getExactSkeleton (K : Nat) : FiniteZeroMagma × List Nat :=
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

/-- Накладывает 3-адический фильтр (`mod 3`, `mod 9`) и тест 2-шагового выживания
    на все ненулевые рёбра предельного скелета $\mathcal{C}_2$ -/
def inspectThreeAdicSkeletonFilter (K : Nat) : IO Unit := do
  let (skel, residues) := getExactSkeleton K
  let dim := skel.size - 1
  let peakIdx := dim
  let nonPeakNodes := ((List.range dim).map (· + 1)).filter (· != peakIdx)
  let mut totalEdges : Nat := 0
  let mut mod3ZeroEdges : Nat := 0
  let mut twoStepSurvivingEdges : Nat := 0
  for u in nonPeakNodes do
    let yU := residues.getD (u - 1) 0
    for v in nonPeakNodes do
      let w := skel.op u v
      if w != 0 && w != peakIdx then
        totalEdges := totalEdges + 1
        let yV := residues.getD (v - 1) 0
        let outVal := hyperStep K (yU + (2 ^ K) * yV)
        if outVal % 3 == 0 then
          mod3ZeroEdges := mod3ZeroEdges + 1
        -- Проверяем, удерживается ли составное 2K-битное число (yU + 2^K * yV) в непиковом скелете на 2-м шаге
        let out2 := hyperStep K outVal
        let z2 := out2 % (2 ^ K)
        if residues.contains z2 && z2 != (2 ^ K - 1) then
          twoStepSurvivingEdges := twoStepSurvivingEdges + 1
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" 3-АДИЧЕСКИЙ И 2-ШАГОВЫЙ ФИЛЬТР НА НЕПИКОВОМ СКЕЛЕТЕ C_2 \\ 1̄ (K = {K})"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Всего непиковых рёбер в скелете C_2 \\ 1̄ : {totalEdges}"
  IO.println s!"  • Из них с выходом H_K(N) ≡ 0 (mod 3)        : {mod3ZeroEdges} ({if totalEdges == 0 then 0 else (100 * mod3ZeroEdges) / totalEdges}%)"
  IO.println s!"  • Выдерживают 2-й гипершаг внутри скелета    : {twoStepSurvivingEdges} / {totalEdges} ({if totalEdges == 0 then 0 else (100 * twoStepSurvivingEdges) / totalEdges}%)"

/-- Детальная проверка 4 циклов непикового скелета K = 8 под 3-адическим фильтром -/
def inspectK8CyclesThreeAdic : IO Unit := do
  let K := 8
  let mod2 := 256
  let cyclesK8 : List (String × List Nat) := [
    ("1-цикл (петля)", [103]),
    ("3-цикл I", [63, 71, 253]),
    ("3-цикл II", [191, 235, 253]),
    ("4-цикл", [63, 233, 235, 253])
  ]
  IO.println s!"\n=== 3-АДИЧЕСКИЙ ПАСПОРТ 4 ЦИКЛОВ СКЕЛЕТА K = 8 ==="
  for (name, tiles) in cyclesK8 do
    let mod3Trace := tiles.map fun y => (evalWindow K y).1 % 3
    let mod9Trace := tiles.map fun y => (evalWindow K y).1 % 9
    -- Проверяем реальный 1-й проход по циклу на минимальной склейке
    let mut cur := tiles.headD 0
    for nxt in (tiles.drop 1) ++ [tiles.headD 0] do
      let (c, s) := evalWindow K (cur % mod2)
      let m := (List.range mod2).find? (fun k => (c + (3 ^ s) * k) % mod2 == nxt) |>.getD 0
      cur := cur + mod2 * m
    let afterPass := hyperStep (tiles.length * K) cur
    IO.println s!"  • {name} {tiles}:"
    IO.println s!"      └─▶ замороженные вычеты c(y) mod 3 = {mod3Trace} | mod 9 = {mod9Trace}"
    IO.println s!"      └─▶ выход после 1 оборота mod 3 = {afterPass % 3}, mod 9 = {afterPass % 9}, остаток mod 256 = {afterPass % 256}"


/-- Полный разбор топологии непикового скелета K = 8 (11 узлов, 16 рёбер):
    печатает все 16 рёбер, выделяет 2 сверхживучих ребра 2-го порядка и тестирует
    переключение траектории между 4 циклами с замером расхода 2-адического топлива! -/
def inspectK8SwitchingAnatomy : IO Unit := do
  let K := 8
  let mod2 := 256
  let (skel, residues) := getExactSkeleton K
  let dim := skel.size - 1
  let peakIdx := dim
  let nonPeakNodes := ((List.range dim).map (· + 1)).filter (· != peakIdx)
  IO.println s!"\n════════════════════════════════════════════════════════════════════════════"
  IO.println s!" АНАТОМИЯ ПЕРЕКЛЮЧЕНИЙ В НЕПИКОВОМ СКЕЛЕТЕ K = 8 (11 узлов, 16 рёбер)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Список 11 непиковых узлов скелета (остатки mod 256): {nonPeakNodes.map fun i => residues.getD (i - 1) 0}"
  IO.println s!"  --- Все 16 непиковых рёбер (u ∘ v = w) ---"
  for u in nonPeakNodes do
    let yU := residues.getD (u - 1) 0
    for v in nonPeakNodes do
      let w := skel.op u v
      if w != 0 && w != peakIdx then
        let yV := residues.getD (v - 1) 0
        let yW := residues.getD (w - 1) 0
        let out1 := hyperStep K (yU + mod2 * yV)
        let out2 := hyperStep K out1
        let z2 := out2 % mod2
        let survives2 := residues.contains z2 && z2 != 255
        let tag := if survives2 then "★ ВЫЖИВАЕТ НА 2-М ШАГЕ (z2=" ++ toString z2 ++ ")" else s!"срыв на 2-м шаге (z2={z2})"
        IO.println s!"    {yU} ∘ {yV} = {yW}  │  {tag}"

  -- Тест переключения циклов: стартуем с гигантского числа, настроенного на петлю [103] (3 оборота),
  -- и смотрим, в какой узел/цикл траектория перепрыгнет в момент срыва с петли!
  IO.println s!"\n  --- Тест переключения при срыве с петли [103] (настроенной на 3 оборота) ---"
  let (_, _) := evalWindow 8 103
  let rec findM103 (curMask curD m fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        let (cc, ss) := evalWindow curD curMask
        if (cc + (3 ^ ss) * m) % 256 == 103 then m
        else findM103 curMask curD (m + 1) f
  let mut mask := 103
  for step in [1, 2, 3] do
    let curD := 8 * step
    let m := findM103 mask curD 0 257
    mask := mask + (2 ^ curD) * m
  -- Добавляем старший 64-битный хвост для наблюдения за траекторией после срыва
  let mut cur := mask + (2 ^ 32) * 123456789
  for jump in List.range 10 do
    let rem := cur % 256
    let inSkel := residues.contains rem
    let status :=
      if rem == 103 then "В ПЕТЛЕ"
      else if inSkel then s!"ПЕРЕКЛЮЧЕНИЕ В УЗЕЛ СКЕЛЕТА {rem}"
      else s!"СРЫВ В РАДИКАЛ / СТОК ({rem})"
    IO.println s!"    [Прыжок #{jump}] остаток mod 256 = {rem} │ {status}"
    cur := hyperStep 8 cur


/-- Вычисляет дискретный логарифм нечётного вычета $y \bmod 2^K$ в группе $(\mathbb{Z}/2^K\mathbb{Z})^\times$:
    возвращает `(signPlus : Bool, expK : Nat)` такое, что $y \equiv (\pm 3^{\text{expK}}) \pmod{2^K}$ -/
private def discreteLogModPow2 (K y : Nat) : Bool × Nat :=
  let mod2 := 2 ^ K
  let ord := 2 ^ (K - 2)
  let tgt := y % mod2
  let rec go (k p3 fuel : Nat) : Bool × Nat :=
    match fuel with
    | 0 => (true, 0)
    | f + 1 =>
        if p3 == tgt then (true, k)
        else if (mod2 - p3) % mod2 == tgt then (false, k)
        else go (k + 1) ((p3 * 3) % mod2) f
  go 0 1 (ord + 1)

/-- Паспорт сопряжённости узлов предельного скелета $K = 8$:
    показывает представление каждого из 11 непиковых узлов в виде $\pm 3^k \pmod{256}$
    и мультипликативный порядок оператора $3^{s(y)} \pmod{256}$ -/
def inspectK8ConjugacyOrbits : IO Unit := do
  let K := 8
  let (skel, residues) := getExactSkeleton K
  let dim := skel.size - 1
  let nonPeakNodes := ((List.range dim).map (· + 1)).filter (· != dim)
  IO.println s!"\n════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ПАСПОРТ СОПРЯЖЁННОСТИ СКЕЛЕТА K = 8 В ГРУППЕ (Z/256Z)× = ⟨-1⟩ × ⟨3⟩"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  for u in nonPeakNodes do
    let y := residues.getD (u - 1) 0
    let (_, s) := evalWindow K y
    let (isPlus, expK) := discreteLogModPow2 K y
    let opOrd := 64 / Nat.gcd s 64
    let signStr := if isPlus then "+3^" else "-3^"
    IO.println s!"  • Узел y = {y} (mod 256)  │  разложение: {signStr}{expK}  │  рост s = {s}  │  порядок 3^s = {opOrd}"


def run : IO Unit := do
  for k in [6, 7, 8, 9, 10] do
    inspectThreeAdicSkeletonFilter k
  inspectK8CyclesThreeAdic

  inspectK8SwitchingAnatomy

  inspectK8ConjugacyOrbits

end CollatzRemake.q00__HyperCollatz.f087t__ThreeAdicSkeleton
