import CollatzRemake.q01__CantorShift.f099t__AdelicTubeVolume

/-!
# Цена Гетероклинического Моста (`q01__CantorShift.f100t__HeteroclinicCost`)

Формально определяет и вычисляет 2-адическую и адельную стоимость переключения траектории
с одного рационального цикла $\omega_A = -p_A / q_A \in \mathbb{Q}_{\text{odd}} \cap \mathcal{K}_\infty$
на другой цикл $\omega_B = -p_B / q_B$:
* `ultrametric_triangle_switching_lock`: **Теорема ультраметрической несовместимости циклов** —
  если $2^g \nmid |p_A q_B - p_B q_A|$ (при нечётных $q_A, q_B$), то ни одно натуральное число $x \in \mathbb{N}$
  не может одновременно приближать $\omega_A$ и $\omega_B$ с точностью до $2^g$ бит
  ($2^g \mid q_A x + p_A$ и $2^g \mid q_B x + p_B$ невозможны одновременно).
* `inspectHeteroclinicBridgeCosts`: вычисляет точные несократимые дроби всех 4 циклов
  непикового скелета $K = 8$ и матрицу их взаимных 2-адических зазоров $v_{\text{gap}}(\omega_A, \omega_B)$.
-/

namespace CollatzRemake.q01__CantorShift.f100t__HeteroclinicCost

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout
open CollatzRemake.q00__HyperCollatz.f089t__KeySpectrum
open CollatzRemake.q01__CantorShift.f098t__AdelicBalance

/-- Элементарная лемма разности делителей на чистом `Init` -/
private theorem dvd_sub_init {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ (a - b) := by
  obtain ⟨k1, rfl⟩ := ha
  obtain ⟨k2, rfl⟩ := hb
  refine ⟨k1 - k2, ?_⟩
  rw [Nat.mul_sub]

/-- **Теорема (Ультраметрическая блокировка одновременного резонанса `ultrametric_triangle_switching_lock`):**
    Пусть $\omega_A = -p_A / q_A$ и $\omega_B = -p_B / q_B$ — две рациональные точки с нечётными
    знаменателями ($q_A \bmod 2 = 1$, $q_B \bmod 2 = 1$). Если для некоторого натурального $x \in \mathbb{N}$
    одновременно выполняются приближения $2^g \mid (q_A x + p_A)$ и $2^g \mid (q_B x + p_B)$,
    то модуль разности числителей $D_{AB} = |p_A q_B - p_B q_A|$ **обязан делиться на $2^g$**:
    $$2^g \mid |p_A q_B - p_B q_A|.$$ -/
theorem ultrametric_triangle_switching_lock (g pA qA pB qB x : Nat)
    (hdivA : 2 ^ g ∣ (qA * x + pA))
    (hdivB : 2 ^ g ∣ (qB * x + pB)) :
    2 ^ g ∣ natDist (pA * qB) (pB * qA) := by
  have h1 : 2 ^ g ∣ qB * (qA * x + pA) := Nat.dvd_trans hdivA (Nat.dvd_mul_left _ qB)
  have h2 : 2 ^ g ∣ qA * (qB * x + pB) := Nat.dvd_trans hdivB (Nat.dvd_mul_left _ qA)
  have heq1 : qB * (qA * x + pA) = (qA * qB) * x + pA * qB := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm qB qA, Nat.mul_comm qB pA]
  have heq2 : qA * (qB * x + pB) = (qA * qB) * x + pB * qA := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm qA pB]
  rw [heq1] at h1
  rw [heq2] at h2
  dsimp only [natDist]
  by_cases hge : pA * qB ≥ pB * qA
  · simp only [hge, ↓reduceIte]
    have hsub_eq : ((qA * qB) * x + pA * qB) - ((qA * qB) * x + pB * qA) = pA * qB - pB * qA := by omega
    rw [← hsub_eq]
    exact dvd_sub_init h1 h2
  · simp only [hge, ↓reduceIte]
    have hsub_eq : ((qA * qB) * x + pB * qA) - ((qA * qB) * x + pA * qB) = pB * qA - pA * qB := by omega
    rw [← hsub_eq]
    exact dvd_sub_init h2 h1

/-- Вычисляет несократимую рациональную дробь `(p, q)` ($\omega = -p/q$) для цикла `tiles` в окне $K$ -/
private def computeCycleFraction (K : Nat) (tiles : List Nat) : Nat × Nat :=
  let mod2 := 2 ^ K
  let periodA := tiles.length * K
  let shifted := (tiles.drop 1) ++ [tiles.headD 0]
  let (curMask, _) := shifted.foldl (fun (mask, curD) tgt =>
    let (c, s) := evalWindow curD mask
    let m := (List.range mod2).find? (fun k => (c + (3 ^ s) * k) % mod2 == tgt) |>.getD 0
    (mask + (2 ^ curD) * m, curD + K)) (tiles.headD 0, K)
  let (cOut, sOut) := evalWindow periodA curMask
  let num := (2 ^ periodA) * cOut - (3 ^ sOut) * curMask
  let den := (3 ^ sOut) - (2 ^ periodA)
  let g := Nat.gcd num den
  (num / g, den / g)

/-- Выводит матрицу 2-адических цен переключения $v_{\text{gap}}(\omega_A, \omega_B)$ между
    всеми 4 рациональными циклами непикового скелета $K = 8$ -/
def inspectHeteroclinicBridgeCosts : IO Unit := do
  let K := 8
  let rawCycles : List (String × List Nat) := [
    ("C1 [103]", [103]),
    ("C2 [63,71,253]", [63, 71, 253]),
    ("C3 [191,235,253]", [191, 235, 253]),
    ("C4 [63,233,235,253]", [63, 233, 235, 253])
  ]
  let fracs := rawCycles.map fun (name, tiles) => (name, tiles, computeCycleFraction K tiles)
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " МАТРИЦА 2-АДИЧЕСКИХ ЦЕН ПЕРЕКЛЮЧЕНИЯ МЕЖДУ ЦИКЛАМИ СКЕЛЕТА K = 8"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for (name, _, (p, q)) in fracs do
    IO.println s!"  • {name} ──▶ ω = -{p} / {q}"
  IO.println "\n  --- Попарные 2-адические зазоры v_gap(ω_A, ω_B) = v_2(|p_A·q_B - p_B·q_A|) ---"
  for (nameA, _, (pA, qA)) in fracs do
    for (nameB, _, (pB, qB)) in fracs do
      if nameA != nameB then
        let crossDiff := natDist (pA * qB) (pB * qA)
        let (vGap, _) := splitTwoAdicAux 200 crossDiff
        IO.println s!"    {nameA}  <──>  {nameB}  │  2-адический зазор v_gap = {vGap} бит"

def run : IO Unit := do
  inspectHeteroclinicBridgeCosts

end CollatzRemake.q01__CantorShift.f100t__HeteroclinicCost
