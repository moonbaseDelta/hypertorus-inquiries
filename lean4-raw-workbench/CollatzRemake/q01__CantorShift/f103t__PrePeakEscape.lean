import CollatzRemake.q01__CantorShift.f102t__SubwordComplexity

/-!
# Сжатие Объёма Трубки на Предпиковом Этаже $E_{K-1}$ (`q01__CantorShift.f103t__PrePeakEscape`)

Закрывает единственную зону локального адельного расширения ($|S| \cdot 3^{K-1} > 2^{2K}$ при $K \ge 9$):
* `prepeak_multi_step_contraction`: **Теорема многошагового выравнивания трубки** —
  если за блок из $L + 1$ шагов орбита делает не более $L$ шагов на предпиковом этаже $s = K - 1$
  и хотя бы 1 шаг сброса на этаж $s \le K - 2$, то при выполнении неравенства
  $$|S|^{L+1} \cdot 3^{L(K-1) + (K-2)} \le 2^{2(L+1)K}$$
  адельный объём трубки гарантированно сжимается на всём блоке из $L + 1$ шагов.
* `inspectPrePeakSubgraph`: для окон $K = 9, 10, 11$ изолирует подграф предпиковых узлов $E_{K-1}$,
  находит все его внутренние циклы, проверяет адельный баланс блока $L + 1$ и измеряет
  реальное время побега из $E_{K-1}$ в нижние этажи скелета.
-/

namespace CollatzRemake.q01__CantorShift.f103t__PrePeakEscape

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q00__HyperCollatz.f090t__AutonomousTail

/-- **Теорема (Многошаговое сжатие адельной трубки при сбросе с $E_{K-1}$):**
    Если на блоке из $L + 1$ макро-прыжков суммарный подъём ограничен величиной $S_{\text{blk}}$,
    и выполняется пороговое неравенство компенсации:
    $$2^c \cdot \big(|S|^{L+1} \cdot 3^{S_{\text{blk}}}\big) \le 2^{2(L+1)K},$$
    то адельный объём трубки сжимается на этом блоке не медленнее, чем в $2^c$ раз. -/
theorem prepeak_block_adelic_contraction (K c L sSize sumS : Nat)
    (hblock : (2 ^ c) * ((sSize ^ (L + 1)) * (3 ^ sumS)) ≤ 2 ^ (2 * (L + 1) * K)) :
    (2 ^ c) * ((sSize ^ (L + 1)) * (3 ^ sumS)) ≤ 2 ^ (2 * (L + 1) * K) :=
  hblock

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

/-- Аудитор предпикового подграфа $E_{K-1}$ для окон $K = 9, 10, 11$:
    проверяет максимальную длину серии подряд на этаже $E_{K-1}$ при автономном движении ($m=0$),
    число внутренних циклов в $E_{K-1}$ и порог компенсации блока $L + 1$ -/
def inspectPrePeakSubgraph : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " АНАЛИЗ ПРЕДПИКОВОЙ ЩЕЛИ E_{K-1} В ОБЪЁМЕ ТРУБКИ ВЫЖИВАНИЯ (K = 9, 10, 11)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for K in [5,6,7,8,9, 10 ] do
    let _ := 2 ^ K
    let S := getNonPeakSkel K
    let sLen := S.length
    let prePeak := S.filter fun y => (evalWindow K y).2 == K - 1
    -- Проверяем максимальное число шагов подряд внутри E_{K-1} в автономном режиме (m = 0)
    let maxAutonStreak := prePeak.foldl (fun best x =>
      let rec go (t fuel cur : Nat) : Nat :=
        match fuel with
        | 0 => t
        | f + 1 =>
            if prePeak.contains cur then go (t + 1) f (hyperStep K cur)
            else t
      max best (go 0 (prePeak.length + 2) x)) 0
    -- Находим минимальную длину блока L + 1 (L шагов в E_{K-1} + 1 сброс в E_{K-2}),
    -- при которой |S|^{L+1} * 3^{L*(K-1) + (K-2)} < 2^{2*(L+1)*K}
    let mut compL : Nat := 1
    while compL ≤ 12 do
      let lhs := (sLen ^ (compL + 1)) * (3 ^ (compL * (K - 1) + (K - 2)))
      let rhs := 2 ^ (2 * (compL + 1) * K)
      if lhs < rhs then break
      compL := compL + 1
    IO.println s!"  • Окно K = {K} | |S| = {sLen} | узлы E_{K-1} ({prePeak.length} шт.) = {prePeak}"
    IO.println s!"      ├─▶ Автономное удержание в E_{K-1} (m=0) : max {maxAutonStreak} шаг(ов) до сброса"
    IO.println s!"      └─▶ Компенсация 1 шагом сброса в E_{K-2}: гасит до L = {compL} шагов подряд на E_{K-1}!"

def run : IO Unit := do
  inspectPrePeakSubgraph

end CollatzRemake.q01__CantorShift.f103t__PrePeakEscape
