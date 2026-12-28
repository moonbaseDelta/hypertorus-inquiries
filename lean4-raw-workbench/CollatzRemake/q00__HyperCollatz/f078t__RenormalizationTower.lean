import CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
import CollatzRemake.p12__Graph9_twoAdicConjugacy.f043t__WordConjugacy

/-!
# Башня Возгонки Гиперграфов и Нижние Оценки Размера Чисел (`q00__HyperCollatz.f078t__RenormalizationTower`)

Реализует поэтапную ренормализацию (возгонку) гиперграфов $\mathcal{H}_K^{(1)} \to \mathcal{H}_K^{(2)} \to \dots \to \mathcal{H}_K^{(r)}$
на горизонтах $D = r \cdot K$ тактов с вычислением точных нижних оценок размеров чисел:
* `tower_residue_lower_bound`: если $N \equiv y \pmod{2^D}$, то $N \ge y$ (2-адический порог входа).
* `tower_contraction_threshold`: если $2^D > 3^S$ и $(2^D - 3^S) \cdot N > C$, то $T^D(N) < N$
  (точный барьер сдвига, выше которого над-плитка гарантированно сжимает траекторию вниз).
* `inspectRenormalizationTower`: прогон этажей возгонки $r = 1 \dots 4$ для окна $K = 6$
  с датчиком открытой меры $\mu_{\text{open}}(r)$, минимальным числом реализации $N_{\min}$
  и дефектом резонанса цикла $\delta_{\text{cycle}}$.
-/

namespace CollatzRemake.q00__HyperCollatz.f078t__RenormalizationTower

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.p12__Graph9_twoAdicConjugacy

/-- **Теорема 1 (2-адическая нижняя граница этажа возгонки):**
    Любое натуральное число $N$, попадающее в класс $y \bmod 2^D$, не меньше $y$. -/
theorem tower_residue_lower_bound (D y N : Nat) (hmod : N % (2 ^ D) = y) :
    N ≥ y := by
  rw [← hmod]
  exact Nat.mod_le N (2 ^ D)

/-- **Теорема 2 (Порог строгого сжатия на этаже возгонки глубины $D$):**
    Если на глубине $D$ выполняется $2^D > 3^S$, а число $N$ превосходит барьер сдвига
    $(2^D - 3^S) \cdot N > 2^D \cdot c$, то $D$-кратный шаг Терраса строго уменьшает $N$:
    $T^D(N) < N$. -/
theorem tower_contraction_threshold (D N : Nat)
    (hgt : 2 ^ D > 3 ^ (evalWindow D (N % 2 ^ D)).2)
    (habove : (2 ^ D - 3 ^ (evalWindow D (N % 2 ^ D)).2) * N > 2 ^ D * (evalWindow D (N % 2 ^ D)).1) :
    terrasIter D N < N := by
  rw [← hyperStep_eq_terrasIter D N]
  apply sink_hyperStep_strict_lt D N
  · dsimp only [tileEnergy]
    simp [hgt]
  · exact habove

/-- Состояние выжившего узла на $r$-м этаже возгонки (горизонт $D = r \cdot K$ тактов) -/
structure TowerNode where
  yRes : Nat   -- минимальный нечётный представитель остатка mod 2^D (2-адическая нижняя оценка!)
  cOut : Nat   -- накопленный сдвиг выхода T^D(yRes)
  sOdd : Nat   -- суммарное число нечётных шагов S (3^S > 2^D)
  deriving Repr

/-- Переход с этажа $r$ (горизонт $D$) на этаж $r + 1$ (горизонт $D + K$):
    расщепляет каждый выживший узел на $2^K$ дочерних веток и отсекает все сжимающие над-плитки! -/
def stepTowerLevel (K : Nat) (prevD : Nat) (nodes : List TowerNode) : List TowerNode :=
  let step2 := 2 ^ prevD
  let nextD := prevD + K
  let limit2 := 2 ^ nextD
  nodes.flatMap fun nd =>
    (List.range (2 ^ K)).filterMap fun m =>
      let yNext := nd.yRes + step2 * m
      let (cNext, sNext) := evalWindow nextD yNext
      if limit2 > (3 ^ sNext : Nat) then
        none -- выродилось в Сток (поглощающий ноль 0)!
      else
        some { yRes := yNext, cOut := cNext, sOdd := sNext }

/-- Считает битовую длину натурального числа -/
private def bitLen (n : Nat) : Nat :=
  let rec go (x acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 => if x == 0 then acc else go (x / 2) (acc + 1) f
  go n 0 256

/-- Вычисляет минимальный дефект резонанса цикла $\delta_{\text{cycle}} = C \bmod |2^D - 3^S|$
    по всем выжившим узлам этажа (накопленный сдвиг $C = 2^D \cdot c_{\text{out}} - 3^S \cdot y_{\text{res}}$) -/
private def minCycleDefect (D : Nat) (nodes : List TowerNode) : Nat :=
  let p2 := 2 ^ D
  nodes.foldl (fun best nd =>
    let p3 := 3 ^ nd.sOdd
    let diff := if p3 > p2 then p3 - p2 else p2 - p3
    -- Накопленный сдвиг C_r = 2^D * cOut - 3^sOdd * yRes (из тождества 2^D * T^D(y) = 3^s * y + C_r)
    let cAccum := p2 * nd.cOut - p3 * nd.yRes
    let defect := if diff == 0 then 0 else cAccum % diff
    if best == 0 || (defect > 0 && defect < best) then defect else best) 0

/-- Прогон башни возгонки гиперграфов $\mathcal{H}_K^{(1)} \dots \mathcal{H}_K^{(maxFloor)}$
    с вычислением нижних оценок размеров чисел $N_{\min}$ и датчиков самоаудита -/
def inspectRenormalizationTower (K : Nat := 6) (maxFloor : Nat := 4) : IO Unit := do
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" БАШНЯ ВОЗГОНКИ ГИПЕРГРАФОВ H_{K}^(r) И НИЖНИЕ ОЦЕНКИ РАЗМЕРОВ ЧИСЕЛ (этажи 1..{maxFloor})"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  let totalOdd1 := 2 ^ (K - 1)
  let initNodes : List TowerNode := ((List.range totalOdd1).map (fun i => 2 * i + 1)).filterMap fun y =>
    let (c, s) := evalWindow K y
    if (2 ^ K : Nat) > (3 ^ s : Nat) then none
    else some { yRes := y, cOut := c, sOdd := s }

  let rec runFloors (floor curD : Nat) (curNodes : List TowerNode) : IO Unit := do
    if floor > maxFloor then pure ()
    else
      let totSpace := 2 ^ (curD - 1)
      let aliveCnt := curNodes.length
      let openPermille := if totSpace == 0 then 0 else (10000 * aliveCnt) / totSpace
      let pctInt := openPermille / 100
      let pctFrac := openPermille % 100
      -- Находим минимальное число N_min среди выживших узлов этажа (минимальный остаток yRes)
      let minNode := curNodes.foldl (fun acc nd => if nd.yRes < acc.yRes then nd else acc)
        { yRes := 2 ^ curD, cOut := 0, sOdd := 0 }
      -- Находим узел с максимальным энергетическим ростом S
      let maxGrowNode := curNodes.foldl (fun acc nd => if nd.sOdd > acc.sOdd then nd else acc)
        { yRes := 0, cOut := 0, sOdd := 0 }
      let minDef := minCycleDefect curD curNodes
      IO.println s!"  [Этаж r = {floor} | горизонт D = {curD} тактов]"
      IO.println s!"    • Выжило узлов в графе H_{K}^({floor}) : {aliveCnt} / {totSpace} (открытая мера μ_open = {pctInt}.{if pctFrac < 10 then s!"0{pctFrac}" else s!"{pctFrac}"}%)"
      IO.println s!"    • Нижняя оценка числа N_min : {minNode.yRes} ({bitLen minNode.yRes} бит, рост 3^{minNode.sOdd} > 2^{curD})"
      IO.println s!"    • Пиковый узел этажа        : y = {maxGrowNode.yRes} ({bitLen maxGrowNode.yRes} бит, макс. подъёмов S = {maxGrowNode.sOdd})"
      IO.println s!"    • Мин. дефект цикла δ_cycle : {minDef} (0 = точный целый цикл; >0 = циклов на этаже нет)"
      if floor < maxFloor then
        let nextNodes := stepTowerLevel K curD curNodes
        runFloors (floor + 1) (curD + K) nextNodes

  runFloors 1 K initNodes

def run : IO Unit := do
  inspectRenormalizationTower 6 4

end CollatzRemake.q00__HyperCollatz.f078t__RenormalizationTower
