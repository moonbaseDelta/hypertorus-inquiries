import CollatzRemake.p13__Graph10_MergeUltrametric.f047t__Bridges
import CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent
import CollatzRemake.p13__Graph10_MergeUltrametric.f048t__DualUltrametrics
import CollatzRemake.p13__Graph10_MergeUltrametric.f049t__AdelicTransduction
import CollatzRemake.p13__Graph10_MergeUltrametric.f050t__AdelicCascade
import CollatzRemake.p13__Graph10_MergeUltrametric.f052t__AdelicReducer

import CollatzRemake.p12__Graph9_twoAdicConjugacy.f042t__Bijection

/-!
# Эксперименты по ультраметрике слияния и опорным мостам (`p13__Graph10_MergeUltrametric.f054e__Examples`)

Демонстрирует на реальных траекториях:
1. Ультраметрические шары слияния `lcaDepth` на кластере вокруг `13` (`11..33`);
2. Действие 2-шаговых сжимающих мостов `[B, R]`, `[R, B]`, `[B, B]` (`two_step_contraction_bridges_mod9`);
3. Декомпозицию реальных путей спуска (`N = 27`, `871`, `6171`) в последовательности мостов.
-/

namespace CollatzRemake.p13__Graph10_MergeUltrametric.f054e__Examples

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p11__Graph8_MacroTree
open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.p13__Graph10_MergeUltrametric

/-- Выбирает 2-шаговый сжимающий мост по остатку `x % 9 ∈ {2, 4, 8}` -/
def selectContractionBridge (x : Nat) : Option (String × List FreeOp) :=
  match x % 9 with
  | 2 => some ("[B, R] (×8/9)", [.blue, .red])
  | 4 => some ("[R, B] (×8/9)", [.red, .blue])
  | 8 => some ("[B, B] (×4/9)", [.blue, .blue])
  | _ => none

/-- 1. Проверка действия 2-шаговых сжимающих мостов и сохранения ультраметрического шара -/
def testContractionBridges : IO Unit := do
  IO.println "1. Действие 2-шаговых сжимающих мостов (x mod 9 ∈ {2, 4, 8}):"
  for x in [11, 13, 17, 29, 31, 35, 83, 85, 89] do
    match f040t__InverseDescent.reconstructPathFromOne x, selectContractionBridge x with
    | some (syrW, _), some (label, bridge) =>
        let p := f040t__InverseDescent.compressToNormalWord syrW
        let childWord := p ++ bridge
        let y := (resolveWordToNat childWord).getD 0
        let depth := lcaDepth p childWord
        IO.println s!"  • x = {x} (mod 9 = {x % 9}) ──{label}──▶ y = {y} (< x: {decide (y < x)}) | глубина шара lcaDepth = {depth} (|P| = {p.length})"
    | _, _ => pure ()

/-- 2. Срез ультраметрического шара вокруг узла `13` (`lcaDepth ≥ 3`):
       показывает числа с разной длиной слова, объединённые общим предком `13` -/
def testUltrametricBall13 : IO Unit := do
  IO.println "\n2. Ультраметрический шар с центром в узле `13` (глубина LCA ≥ 3):"
  let nodes := [11, 13, 15, 17, 25, 27, 29, 31, 33]
  let words : List (Nat × List FreeOp) := nodes.filterMap fun n =>
    match f040t__InverseDescent.reconstructPathFromOne n with
    | some (syrW, _) => some (n, f040t__InverseDescent.compressToNormalWord syrW)
    | none => none
  match words.find? (fun (n, _) => n == 13) with
  | none => pure ()
  | some (_, w13) =>
      for (n, wn) in words do
        let d := lcaDepth w13 wn
        let lca := lcaWord w13 wn
        let center := (resolveWordToNat lca).getD 1
        IO.println s!"  • n = {n}: длина слова = {wn.length}, lcaDepth(13, {n}) = {d}, общий предок = {center}"

/-- 3. Сколько 2-шаговых сжимающих мостов встречается вдоль реальных траекторий `1 → N` -/
def countBridgesInWord : List FreeOp → Nat

  | [] | [_] => 0
  | .blue :: .red :: rest => 1 + countBridgesInWord rest
  | .red :: .blue :: rest => 1 + countBridgesInWord rest
  | .blue :: .blue :: rest => 1 + countBridgesInWord rest
  | _ :: rest => countBridgesInWord rest

def testBridgesInRecordTrajectories : IO Unit := do
  IO.println "\n3. Насыщенность рекордных траекторий сжимающими мостами ([B,R], [R,B], [B,B]):"
  for n in [27, 871, 6171, 77031] do
    match f040t__InverseDescent.reconstructPathFromOne n with
    | some (syrW, _) =>
        let w := f040t__InverseDescent.compressToNormalWord syrW
        let bridges := countBridgesInWord w
        let coveragePct := (bridges * 2 * 100) / w.length
        IO.println s!"  • N = {n}: длина слова |W| = {w.length}, сжимающих мостов = {bridges} (покрывают {coveragePct}% букв траектории)"
    | none => pure ()

/-- Вычисляет один шаг операции из `FreeOp` на натуральном числе `x` -/
def stepOpNat (x : Nat) : FreeOp → Nat
  | .black1 => 4 * x + 1
  | .blue   => (2 * x - 1) / 3
  | .red    => (4 * x - 1) / 3
  | .black0 => (8 * x - 1) / 3

/-- Проходит по нормальному слову `w` от корня `cur = 1` и разбивает путь на
    опорные мосты из нашего 6-мостового словаря `all_active_mod9_bridges`:
    * Сжимающие 2-шаговые мосты: `[B,R] (2 mod 9)`, `[R,B] (4 mod 9)`, `[B,B] (8 mod 9)`;
    * Трубчатые 2-шаговые мосты: `[B,K1] (5 mod 9)`, `[R,K1] (7 mod 9)`;
    * Одиночные шаги: `[K1]`, `[B]`, `[R]`, `[K0]`. -/
def decomposeIntoBridges : List FreeOp → Nat → List (String × Nat × Nat)
  | [], _ => []
  | .blue :: .red :: rest, x =>
      let y := stepOpNat (stepOpNat x .blue) .red
      (s!"[B,R] сжим. (mod9={x % 9})", x, y) :: decomposeIntoBridges rest y
  | .red :: .blue :: rest, x =>
      let y := stepOpNat (stepOpNat x .red) .blue
      (s!"[R,B] сжим. (mod9={x % 9})", x, y) :: decomposeIntoBridges rest y
  | .blue :: .blue :: rest, x =>
      let y := stepOpNat (stepOpNat x .blue) .blue
      (s!"[B,B] сжим. (mod9={x % 9})", x, y) :: decomposeIntoBridges rest y
  | .blue :: .black1 :: rest, x =>
      let y := stepOpNat (stepOpNat x .blue) .black1
      (s!"[B,K1] трубка (mod9={x % 9})", x, y) :: decomposeIntoBridges rest y
  | .red :: .black1 :: rest, x =>
      let y := stepOpNat (stepOpNat x .red) .black1
      (s!"[R,K1] трубка (mod9={x % 9})", x, y) :: decomposeIntoBridges rest y
  | op :: rest, x =>
      let y := stepOpNat x op
      (s!"[{op}] одиночн. (mod9={x % 9})", x, y) :: decomposeIntoBridges rest y

/-- 4. Полная пошаговая декомпозиция пути `1 → 27` в цепочку опорных мостов -/
def testBridgeChainOn27 : IO Unit := do
  IO.println "\n4. Пошаговая декомпозиция пути 1 → 27 в последовательность мостов:"
  match f040t__InverseDescent.reconstructPathFromOne 27 with
  | none => pure ()
  | some (syr27, _) =>
      let w27 := f040t__InverseDescent.compressToNormalWord syr27
      let chain := decomposeIntoBridges w27 1
      IO.println s!"  Всего звеньев мостов на пути 1 → 27: {chain.length} (из {w27.length} букв слова)"
      for (label, x, y) in chain do
        let dir := if y < x then "↓" else "↑"
        IO.println s!"    {x} ──{label}──▶ {y} ({dir})"

/-- 5. Демонстрация Аделической Трансдукции $2^K m \mapsto 3^{S_{\text{odd}}} m$
       на примере прогрессии $27 + 2^{70} \cdot m \longrightarrow 1 + 3^{41} \cdot m$ -/
def testAdelicTransduction : IO Unit := do
  IO.println "\n5. Аделическая трансдукция T^K(y + 2^K · m) = T^K(y) + 3^S_odd · m:"
  let y := 27
  let k := 70
  let sOdd := oddStepsCount k y
  IO.println s!"  • База y = {y}, тактов K = {k}, число нечётных шагов S_odd = {sOdd}, T^70(27) = {terrasIter k y}"
  for m in [1, 2, 5] do
    let lhs := terrasIter k (y + 2 ^ k * m)
    let rhs := 1 + 3 ^ sOdd * m
    IO.println s!"  • m = {m}: T^70(27 + 2^70·{m}) == 1 + 3^41·{m} → {lhs == rhs} (знач. = {lhs})"


/-- 6. Каскадная склейка аделических слоёв (`glueAdelicChain`):
       конструирование гигантских чисел (до 2^248) путём склейки траекторий
       `871 → 27 → 27` и мгновенная редукция за 3 аналитических перехода! -/
def testAdelicCascade : IO Unit := do
  IO.println "\n6. Каскадная композиция аделических слоёв (glueAdelicChain):"
  -- Склеиваем 3 слоя: 871 (K=113, S=65) → 27 (K=70, S=41) → 27 (K=70, S=41)
  let layers := [(871, 113), (27, 70), (27, 70)]
  let (yBig, kTotal) := glueAdelicChain layers
  let sTotal := oddStepsCount kTotal yBig
  let finalVal := terrasIter kTotal yBig
  -- Вычислим промежуточные точки посадки на этажах K1=113 и K1+K2=183:
  let atStage1 := terrasIter 113 yBig
  let atStage2 := terrasIter (113 + 70) yBig
  IO.println s!"  • Склеена 3-слойная башня (871 → 27 → 27), общая глубина K = {kTotal} бит (S_odd = {sTotal})"
  IO.println s!"  • Сконструированное стартовое число Y_big = {yBig}"
  IO.println s!"  • Попадание после слоя 1 (K=113): atStage1 mod 2^70 == 27 → {atStage1 % (2 ^ 70) == 27}"
  IO.println s!"  • Попадание после слоя 2 (K=183): atStage2 mod 2^70 == 27 → {atStage2 % (2 ^ 70) == 27}"
  IO.println s!"  • Финал после всех {kTotal} тактов: T^{kTotal}(Y_big) = {finalVal} (остаток по mod 3^{sTotal} = {finalVal % (3 ^ sTotal)})"


/-- 7. Склейка ультраметрических шаров и редукция бассейна (`BasinConnectivity`):
       показывает, как сдвиг $27 + 2^{70} \cdot m$ мгновенно сводится к $1 + 3^{41} \cdot m$,
       а для $m = 1$ падает в $(3^{41} + 1)/2$ и достигает `1`! -/
def testBasinConnectivity : IO Unit := do
  IO.println "\n7. Склейка ультраметрических шаров через аделический сдвиг (BasinConnectivity):"
  let a := 27
  let k := 70
  let s := oddStepsCount k a
  let valUnit := terrasIter (k + 1) (a + 2 ^ k)
  let expectedUnit := (3 ^ s + 1) / 2
  let valEven := terrasIter k (a + 2 ^ (k + 1) * 1)
  IO.println s!"  • Единичный сдвиг (m = 1): T^71(27 + 2^70) == (3^41 + 1)/2 → {valUnit == expectedUnit}"
  IO.println s!"  • Чётный сдвиг (m = 2): T^70(27 + 2^71) = {valEven} (mod 2 = {valEven % 2}, mod 9 = {valEven % 9})"
  -- Проверяем полную сходимость к 1 для гигантского числа 27 + 2^70:
  let rec countToOne (fuel cur acc : Nat) : Option Nat :=
    if cur == 1 then some acc
    else match fuel with
      | 0 => none
      | f + 1 => countToOne f (terrasStep cur) (acc + 1)
  match countToOne 2000 (a + 2 ^ k) 0 with
  | some totalSteps =>
      IO.println s!"  • Полное приземление гиганта (27 + 2^70) в корень 1: {totalSteps} тактов Терраса!"
  | none => IO.println "  • Превышен лимит шагов"

/-- 8. Испытание верифицированного Аделического Редуктора (`AdelicReducer`):
       схлопывание 128-битных и 256-битных чисел до корня `1` через 16-битные оконные прыжки! -/
def testAdelicReducer : IO Unit := do
  IO.println "\n8. Испытание Аделического Редуктора (окно K = 16 бит):"
  let giants : List (String × Nat) := [
    ("2^100 - 1 (100 бит)", 2 ^ 100 - 1),
    ("2^128 + 27 (129 бит)", 2 ^ 128 + 27),
    ("3^80 + 2^120 + 1 (127 бит)", 3 ^ 80 + 2 ^ 120 + 1),
    ("2^200 - 3^50 (200 бит)", 2 ^ 200 - 3 ^ 50)
  ]
  for (label, n0) in giants do
    let rec traceReduce (step cur : Nat) : IO Unit := do
      if cur == 1 then
        IO.println s!"    → Схлопнулось в 1 за {step} прыжков редуктора!"
      else if step >= 200 then
        IO.println s!"    → Остановлено на шаге {step}, cur = {cur}"
      else
        let nxt := adaptiveReducerStep 16 cur
        if step < 4 then
          IO.println s!"    шаг {step + 1}: {cur} ──▶ {nxt}"
        traceReduce (step + 1) nxt
    IO.println s!"  • Старт: {label}"
    traceReduce 0 n0


def run : IO Unit := do
  IO.println "\n=== 14. Уровень 10: Ультраметрика слияния и сжимающие опорные мосты ==="
  testContractionBridges
  testUltrametricBall13
  testBridgesInRecordTrajectories

  testBridgeChainOn27

  testAdelicTransduction

  testAdelicCascade

  testBasinConnectivity

  testAdelicReducer

end CollatzRemake.p13__Graph10_MergeUltrametric.f054e__Examples
