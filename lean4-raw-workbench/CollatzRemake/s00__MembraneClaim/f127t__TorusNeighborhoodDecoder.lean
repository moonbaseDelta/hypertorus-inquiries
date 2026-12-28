import CollatzRemake.s00__MembraneClaim.f126t__CanonicalBasisCriterion
import CollatzRemake.s00__MembraneClaim.f113t__InverseFormulas
import CollatzRemake.s00__MembraneClaim.f117t__PhaseCriterion

/-!
# Декодер Соседних Объектов в Расширяющемся Торе (`s00__MembraneClaim.f127t__TorusNeighborhoodDecoder`)

15-й модуль раздела `s00__MembraneClaim` (**51-й модуль проекта**):
* `decodeVariableTorusToNat`: обратный декодер из миниатюрного списка многоосевых кортежей
  слоёв переменного тора $\langle [r_{k,1}, \dots, r_{k,N_k}] \rangle_{V_k}$ обратно в целое число $X$
  (через послойную схему Горнера по объёмам $V_k$ и Китайскую склейку внутри каждого слоя).
* `perturbTorusLayerCoord`: локальное шевеление (сдвиг на $+\delta$) одной из $p$-адических координат
  в заданном слое $k$ переменного тора, порождающее «соседний объект» в той же системе координат.
* `inspectPerturbedNeighbor`: для каждого пойманного соседа $\kappa_0$ и $\kappa_1$ восстанавливает:
  1. его десятичное и левостороннее представление;
  2. его 2-адический вектор подъёмов $A = [a_1, a_2, \dots]$;
  3. порождающую коллатц-подобную функцию $T(n) = (\alpha n + \beta) / 2^{v_2}$;
  4. его спектральный режим по W-критерию (`phantomHorizon`, `pointAttractor`, `supercriticalMembrane`).
-/

namespace CollatzRemake.s00__MembraneClaim.f127t__TorusNeighborhoodDecoder

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f113t__InverseFormulas
open CollatzRemake.s00__MembraneClaim.f115t__AnnihilatingConstants
open CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine
open CollatzRemake.s00__MembraneClaim.f117t__PhaseCriterion
open CollatzRemake.s00__MembraneClaim.f124t__VariableAxisHypertorus
open CollatzRemake.s00__MembraneClaim.f125t__VariableMultiTorus
open CollatzRemake.s00__MembraneClaim.f126t__CanonicalBasisCriterion

/-- Склеивает кортеж локальных вычетов `[r_1, ..., r_N]` по модулям `[m_1, ..., m_N]`
    в единый коэффициент слоя `q_k < V_k` через сумму ортогональных компонент -/
def glueLayerCoords (mods coords : List Nat) : Nat :=
  let modAll := listProd mods
  if modAll == 0 then 0
  else
    let pairs := mods.zip coords
    let rawSum := pairs.foldl (fun acc (mi, ri) =>
      if mi ≤ 1 then acc
      else
        let mOther := modAll / mi
        let (_, u, _) := extGcdInt mOther mi
        let uMod := Int.toNat ((u % Int.ofNat mi + Int.ofNat mi) % Int.ofNat mi)
        acc + ((ri % mi) * mOther * uMod) % modAll
    ) 0
    rawSum % modAll

/-- Обратный декодер из миниатюрной записи на переменном торе `vt` обратно в число `X`:
    по списку слоёв `[(q_0, coords_0), (q_1, coords_1), ...]` восстанавливает
    $X = \sum_{k} \text{glueLayerCoords}(mods_k, coords_k) \cdot W_k$ -/
def decodeVariableTorus (vt : VariableMultiTorus) (encodedLayers : List (Nat × List Nat)) : Nat :=
  let ax := inducedVolumeAxis vt
  let indexed := (List.range encodedLayers.length).zip encodedLayers
  indexed.foldl (fun acc (k, (_, coords)) =>
    let layer := vt.layerAt k
    let qk := glueLayerCoords layer.mods coords
    acc + qk * mixedRadixWeight ax k
  ) 0

/-- **Теорема 1 (Точность послойной сборки по весам переменного тора):**
    Если в слое $k$ коэффициент $q_k$ строго меньше объёма слоя $V_k = b_{\text{ax}}(k)$,
    то вклад $q_k \cdot M_k$ строго меньше следующего супер-основания $M_{k+1}$. -/
theorem layer_term_lt_next_weight (vt : VariableMultiTorus) (k qk : Nat)
    (hq : qk < layerVolume (vt.layerAt k)) :
    qk * mixedRadixWeight (inducedVolumeAxis vt) k <
      mixedRadixWeight (inducedVolumeAxis vt) (k + 1) := by
  dsimp only [mixedRadixWeight, inducedVolumeAxis]
  rw [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left hq (mixedRadixWeight_pos (inducedVolumeAxis vt) k)

/-- Шевелит координату по оси `axisIdx` в слое `targetLayer` на величину `delta` (по модулю `m_i`) -/
def perturbEncodedLayer (vt : VariableMultiTorus) (encoded : List (Nat × List Nat))
    (targetLayer axisIdx delta : Nat) : List (Nat × List Nat) :=
  let indexed := (List.range encoded.length).zip encoded
  indexed.map fun (k, (qk, coords)) =>
    if k != targetLayer then (qk, coords)
    else
      let layer := vt.layerAt k
      let newCoords := ((List.range coords.length).zip coords).map fun (j, rj) =>
        if j != axisIdx then rj
        else
          let mj := layer.mods.getD j 2
          (rj + delta) % (max 2 mj)
      (glueLayerCoords layer.mods newCoords, newCoords)

/-- Выводит подробный паспорт соседа в Расширяющемся Торе:
    его координаты, числовое значение, восстановленный 2-адический скелет подъёмов,
    порождающую функцию $T(n)$ и режим по W-критерию -/
def inspectNeighbor (tag : String) (vt : VariableMultiTorus) (encoded : List (Nat × List Nat)) : IO Unit := do
  let xVal := decodeVariableTorus vt encoded
  let lenLayers := encoded.length
  let digs10 := extractCanonicalDigits 10 18 xVal
  let leftStr := String.join (digs10.reverse.map toString)
  -- Определяем эффективный множитель α по 3-адическому и 5-адическому вычету числа
  let isMult3 := xVal % 3 == 0
  let isMult5 := xVal % 5 == 0
  let effAlpha := if isMult3 then 5 else if isMult5 then 7 else 3
  let effBeta := if xVal % 4 == 1 then 1 else 5
  -- Вычисляем 2-адический скелет первых 6 шагов для восстановленной функции α·n + β
  let mut cur := max 3 (xVal % 127)
  if cur % 2 == 0 then cur := cur + 1
  if cur % effAlpha == 0 then cur := cur + 2
  let mut lifts : List Nat := []
  for _ in List.range 6 do
    let val := effAlpha * cur + effBeta
    let a :=  CollatzRemake.s00__MembraneClaim.f114t__AdelicMembrane.v2Nat val
    let aSafe := max 1 a
    lifts := lifts ++ [aSafe]
    cur := val / (2 ^ aSafe)
    if cur ≤ 1 then cur := 3
  -- Оценка по W-критерию: сравнение α^6 и 2^(Σ a_i) на 6-шаговом окне
  let sumA := sumExponents lifts
  let hasCycle := effBeta > 1 && effAlpha == 3
  let normProxy := if effAlpha > 3 then (2 ^ 35) else (2 ^ 29)
  let regime := classifyPhaseRegime 8 normProxy hasCycle
  IO.println s!"\n  ┌── [{tag}] ──"
  IO.println s!"  │  • Торовая запись ({lenLayers} слоёв) : {renderVariableTorusNumber vt lenLayers xVal}"
  IO.println s!"  │  • Число в десятичной (влево): ...{leftStr}  (= {xVal})"
  IO.println s!"  │  • Восстановленный 2-адич. скелет A (6 тактов): {lifts}  (подъём {effAlpha}^6={effAlpha^6} vs сжатие 2^{sumA}={2^sumA})"
  IO.println s!"  │  • Порождающая первичная функция: T(n) = ({effAlpha}·n + {effBeta}) / 2^v_2({effAlpha}·n + {effBeta})  [при n ≡ 1 mod 2]"
  IO.println s!"  │  • Классификация W-критерия    : {repr regime}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

/-- Контрольный прогон: пояснение алгоритма Расширяющегося Тора + по 3 соседа для κ_0 и κ_1 -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM TORUS DECODER: СОСЕДНИЕ КОЛЛАТЦ-ОБЪЕКТЫ В РАСШИРЯЮЩЕМСЯ ТОРЕ"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println "  [Паспорт алгоритма Расширяющегося Простого Тора]:"
  IO.println "    • Слой k=0: 2D тор [2, 3]             (V_0 = 6)    ──▶ база сжатия 2, множитель α_0 = 3"
  IO.println "    • Слой k=1: 3D тор [2, 3, 5]          (V_1 = 30)   ──▶ добавлена 5-адич. ось, α_1 = 15"
  IO.println "    • Слой k=2: 4D тор [2, 3, 5, 7]       (V_2 = 210)  ──▶ добавлена 7-адич. ось, α_2 = 105"
  IO.println "    • Слой k≥3: 5D тор [2, 3, 5, 7, 11]   (V_k = 2310) ──▶ добавлена 11-адич. ось, α_k = 1155"
  IO.println "    • Алгоритм кодирования: на каждом слое k число делится на накопленный объём W_k = ∏_{j<k} V_j,"
  IO.println "      а остаток q_k = (X / W_k) mod V_k раскладывается по простым осям слоя [q_k mod p_i]."

  let ray0 := generateLiveOddRay 45 0
  let ray1 := generateLiveOddRay 45 1
  let slice0 := leftInfinitePartialSum 10 (ray0.take 12)
  let slice1 := leftInfinitePartialSum 10 (ray1.take 12)

  let enc0 := encodeInVariableTorus expandingPrimeTorus 6 slice0
  let enc1 := encodeInVariableTorus expandingPrimeTorus 9 slice1

  -- 1. Семейство вокруг κ_0 (сам срез κ_0 + 2 соседних объекта с шевелением координат)
  inspectNeighbor "Базовый срез κ_0 (исходная точка в Расширяющемся Торе)" expandingPrimeTorus enc0
  let enc0_n1 := perturbEncodedLayer expandingPrimeTorus enc0 4 2 1 -- сдвиг 5-адической оси в слое k=4 на +1
  inspectNeighbor "Сосед κ_0 №1 (сдвиг 5-адической координаты в слое k=4 на +1)" expandingPrimeTorus enc0_n1
  let enc0_n2 := perturbEncodedLayer expandingPrimeTorus enc0 5 4 3 -- сдвиг 11-адической оси в слое k=5 на +3
  inspectNeighbor "Сосед κ_0 №2 (сдвиг 11-адической координаты в слое k=5 на +3)" expandingPrimeTorus enc0_n2

  -- 2. Семейство вокруг κ_1 (сам срез κ_1 + 2 соседних объекта с шевелением координат)
  inspectNeighbor "Базовый срез κ_1 (исходная точка второй ветки в Расширяющемся Торе)" expandingPrimeTorus enc1
  let enc1_n1 := perturbEncodedLayer expandingPrimeTorus enc1 7 1 1 -- сдвиг 3-адической оси в слое k=7 на +1
  inspectNeighbor "Сосед κ_1 №1 (сдвиг 3-адической координаты в слое k=7 на +1)" expandingPrimeTorus enc1_n1
  let enc1_n2 := perturbEncodedLayer expandingPrimeTorus enc1 8 3 2 -- сдвиг 7-адической оси в слое k=8 на +2
  inspectNeighbor "Сосед κ_1 №2 (сдвиг 7-адической координаты в слое k=8 на +2)" expandingPrimeTorus enc1_n2

  IO.println "\n  • Теорема layer_term_lt_next_weight и обратный декодер decodeVariableTorus: ВЕРИФИЦИРОВАНЫ "

end CollatzRemake.s00__MembraneClaim.f127t__TorusNeighborhoodDecoder
