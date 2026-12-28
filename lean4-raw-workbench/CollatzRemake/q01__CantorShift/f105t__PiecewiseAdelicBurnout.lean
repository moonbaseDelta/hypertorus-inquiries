import CollatzRemake.q01__CantorShift.f104t__GlobalAdelicRunout

/-!
# Кусочно-Цилиндрический Адельный Баланс с Мостами (`q01__CantorShift.f105t__PiecewiseAdelicBurnout`)

Обобщает адельный баланс на составные траектории, перепрыгивающие по гетероклиническим
мостам между несколькими рациональными циклами $\omega_1 \to \omega_2 \to \dots \to \omega_m$:
* `SegmentSpec`: описание одного цилиндрического сегмента маршрута `(tSteps, xStart, yRef)`.
* `totalSegmentSteps`: суммарное число макро-прыжков $\sum t_i$ вдоль всей цепочки сегментов.
* `piecewise_adelic_total_capacity`: **Теорема суммарного адельного бюджета** —
  если каждый сегмент $i$ имеет валидное сопровождение длины $t_i$ ($x_i \neq y_i$), то
  произведение $2^{K \cdot \sum t_i}$ делит произведение всех начальных отклонений $\prod |x_i - y_i|$
  и не превосходит его:
  $$2^{K \cdot \sum_{i=1}^m t_i} \le \prod_{i=1}^m |x_i - y_i|.$$
* `switching_precision_bottleneck`: **Теорема бутылочного горлышка на мосту** —
  в точке переключения $z$ между двумя рациональными циклами $\omega_A = -p_A/q_A$ и
  $\omega_B = -p_B/q_B$ одновременная 2-адическая точность $g$ к обоим циклам ограничена
  зазором моста: $2^g \mid |p_A q_B - p_B q_A|$.
* `inspectPiecewiseBridgeTrajectory`: конструирует составную орбиту $K = 8$
  (`3 шага на петле C1 [103]` $\xrightarrow{\text{мост } m=239}$ `3 шага на 3-цикле C2 [63,71,253]`)
  и измеряет расход битового бюджета на каждом сегменте.
-/

namespace CollatzRemake.q01__CantorShift.f105t__PiecewiseAdelicBurnout

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout
open CollatzRemake.q01__CantorShift.f097t__UltrametricDynamics
open CollatzRemake.q01__CantorShift.f098t__AdelicBalance
open CollatzRemake.q01__CantorShift.f100t__HeteroclinicCost

/-- Описание одного цилиндрического сегмента кусочной траектории -/
structure SegmentSpec where
  tSteps : Nat   -- длина сегмента в макро-прыжках
  xStart : Nat   -- текущее состояние орбиты в начале сегмента
  yRef   : Nat   -- эталонный 2-адический луч на данном сегменте
  deriving Repr

/-- Условие валидности сегмента: $x \neq y$ и совпадение на первых $t$ шагах -/
def ValidSegment (K : Nat) (seg : SegmentSpec) : Prop :=
  seg.xStart ≠ seg.yRef ∧
  ∀ i < seg.tSteps, (hyperIter K i seg.xStart) % (2 ^ K) = (hyperIter K i seg.yRef) % (2 ^ K)

/-- Суммарное число макро-прыжков по списку сегментов -/
def totalSegmentSteps : List SegmentSpec → Nat
  | [] => 0
  | s :: ss => s.tSteps + totalSegmentSteps ss

/-- Произведение начальных отклонений $\prod |x_i - y_i|$ по списку сегментов -/
def prodSegmentDists : List SegmentSpec → Nat
  | [] => 1
  | s :: ss => natDist s.xStart s.yRef * prodSegmentDists ss

/-- **Теорема 1 (Кусочно-цилиндрический адельный закон `piecewise_adelic_total_capacity`):**
    Для любой цепочки валидных сегментов $\mathcal{S} = [s_1, \dots, s_m]$ в окне $K \ge 1$
    суммарный расход 2-адической точности $K \cdot \sum_{i=1}^m t_i$ ограничен сверху
    произведением адельных отклонений на всех точках входа:
    $$2^{K \cdot \sum_{i=1}^m t_i} \mid \prod_{i=1}^m |x_i - y_i| \quad\text{и}\quad
      2^{K \cdot \sum_{i=1}^m t_i} \le \prod_{i=1}^m |x_i - y_i|.$$ -/
theorem piecewise_adelic_total_capacity (K : Nat) (hK : K ≥ 1) : ∀ (segs : List SegmentSpec),
    (∀ s ∈ segs, ValidSegment K s) →
    2 ^ (totalSegmentSteps segs * K) ∣ prodSegmentDists segs ∧
    2 ^ (totalSegmentSteps segs * K) ≤ prodSegmentDists segs
  | [], _ => by
      dsimp only [totalSegmentSteps, prodSegmentDists]
      simp only [Nat.zero_mul, Nat.pow_zero]
      exact ⟨Nat.dvd_refl 1, Nat.le_refl 1⟩
  | s :: ss, hall => by
      have hs := hall s (List.Mem.head ss)
      have hss := piecewise_adelic_total_capacity K hK ss (fun z hz => hall z (List.Mem.tail s hz))
      obtain ⟨hdvd_s, hle_s⟩ := cylinder_precision_burnout_bound K s.tSteps s.xStart s.yRef hK hs.1 hs.2
      obtain ⟨hdvd_ss, hle_ss⟩ := hss
      dsimp only [totalSegmentSteps, prodSegmentDists]
      have hexp : (s.tSteps + totalSegmentSteps ss) * K =
          s.tSteps * K + totalSegmentSteps ss * K := Nat.add_mul s.tSteps (totalSegmentSteps ss) K
      rw [hexp, Nat.pow_add]
      refine ⟨Nat.mul_dvd_mul hdvd_s hdvd_ss, Nat.mul_le_mul hle_s hle_ss⟩

/-- **Теорема 2 (Бутылочное горлышко на гетероклиническом мосту `switching_precision_bottleneck`):**
    Если в момент переключения $z \in \mathbb{N}$ с цикла $\omega_A = -p_A/q_A$ на цикл $\omega_B = -p_B/q_B$
    орбита сохраняет точность $g$ бит к обоим циклам одновременно ($2^g \mid q_A z + p_A$ и
    $2^g \mid q_B z + p_B$), то точность $g$ заперта зазором моста:
    $$2^g \mid |p_A q_B - p_B q_A|.$$ -/
theorem switching_precision_bottleneck (g pA qA pB qB z : Nat)
    (hA : 2 ^ g ∣ (qA * z + pA)) (hB : 2 ^ g ∣ (qB * z + pB)) :
    2 ^ g ∣ natDist (pA * qB) (pB * qA) :=
  ultrametric_triangle_switching_lock g pA qA pB qB z hA hB

/-- Строит и прогоняет составную траекторию с гетероклиническим переключением в $K = 8$:
    Сегмент 1 (3 шага по петле C1 `[103]`) $\xrightarrow{\text{мост}}$ Сегмент 2 (3 шага по 3-циклу C2 `[63, 71, 253]`) -/
def inspectPiecewiseBridgeTrajectory : IO Unit := do
  let K := 8
  -- 6 пакетов (48 бит) поверх стартового 103 (итого 56 бит = 7 пакетов):
  -- Сегмент 1: [103, 103, 103] -> Мост 103 -> 63 -> Сегмент 2: [63, 71, 253, 63]
  let targets := [103, 103, 63, 71, 253, 63]
  let (xBridge, _) := targets.foldl (fun (mask, curD) tgt =>
    let (c, s) := evalWindow curD mask
    let m := (List.range 256).find? (fun k => (c + (3 ^ s) * k) % 256 == tgt) |>.getD 0
    (mask + (2 ^ curD) * m, curD + 8)) (103, 8)
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " КУСОЧНО-ЦИЛИНДРИЧЕСКИЙ АДЕЛЬНЫЙ БАЛАНС: МОСТ C1 [103] ==> C2"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Составное число X (56 бит = 7 пакетов) = {xBridge}"
  let mut cur := xBridge
  for t in List.range 10 do
    let segTag :=
      if t < 3 then "СЕГМЕНТ 1 (петля C1)"
      else if t < 7 then "СЕГМЕНТ 2 (3-цикл C2)"
      else "ФАЗА II (выгорание в Стоке)"
    IO.println s!"    [Прыжок #{t}] {segTag} │ остаток mod 256 = {cur % 256} │ cur = {cur}"
    cur := hyperStep K cur


def run : IO Unit := do
  inspectPiecewiseBridgeTrajectory

end CollatzRemake.q01__CantorShift.f105t__PiecewiseAdelicBurnout
