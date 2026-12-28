import CollatzRemake.q01__CantorShift.f100t__HeteroclinicCost

/-!
# Адельный Запрет Бесшумного Скольжения (`q01__CantorShift.f101t__AdelicSlipBarrier`)

Формально доказывает невозможность «бесшумного скольжения» натурального числа $x \in \mathbb{N}$
вдоль любого отрицательного рационального луча $\omega = -p/q \in \mathbb{Q}_{\text{odd}} \cap \mathcal{K}_\infty$:
* `rational_defect_pos`: для любых $p \ge 1, q \ge 1$ и любого $x \in \mathbb{N}$ адельный дефект
  $D(x) = q \cdot x + p$ строго положителен ($D(x) \ge 1$), а его нечётная часть $\text{odd}(D(x)) \ge 1$.
* `adelic_slip_capacity_bound`: если $x \in \mathbb{N}$ приближает луч $\omega = -p/q$
  с точностью $2^{tK} \mid (q \cdot x + p)$, то выполняется жёсткое адельное неравенство:
  $$2^{t \cdot K} \cdot \text{odd}(q \cdot x + p) \le q \cdot x + p.$$
* `adelic_slip_burnout_horizon`: при движении по общему маршруту длины $t$ в цилиндре
  совместно с $r$-шаговым приближением $y$ к лучу $\omega$ время скольжения ограничено
  2-адической ёмкостью разности: $2^{tK} \cdot \text{odd}(|x - y|) \le |x - y|$.
* `inspectAdelicSlipBarrier`: вычисляет минимальный порог размера $x_{\min}(t)$ для скольжения
  на $t = 1 \dots 8$ шагов вдоль всех 4 циклов скелета $K = 8$.
-/

namespace CollatzRemake.q01__CantorShift.f101t__AdelicSlipBarrier

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout
open CollatzRemake.q01__CantorShift.f097t__UltrametricDynamics
open CollatzRemake.q01__CantorShift.f098t__AdelicBalance

/-- **Лемма 1 (Строгая положительность адельного дефекта `rational_defect_pos`):**
    Для любого рационального луча $\omega = -p/q$ ($p \ge 1$) и любого натурального $x \in \mathbb{N}$
    дефект $D(x) = q \cdot x + p \ge 1$, а его нечётная часть строго положительна ($\text{odd}(D(x)) \ge 1$). -/
theorem rational_defect_pos (p q x : Nat) (hp : p ≥ 1) :
    q * x + p ≥ 1 ∧ (splitTwoAdic (q * x + p)).2 ≥ 1 := by
  have hpos : q * x + p > 0 := by omega
  obtain ⟨hdec, hodd⟩ := splitTwoAdic_spec (q * x + p) hpos
  refine ⟨by omega, ?_⟩
  by_cases hz : (splitTwoAdic (q * x + p)).2 = 0
  · rw [hz] at hodd; cases hodd
  · omega

/-- **Теорема 1 (Адельный барьер скольжения вдоль рационального луча `adelic_slip_capacity_bound`):**
    Если натуральное число $x \in \mathbb{N}$ находится в $2^{tK}$-окрестности рационального луча
    $\omega = -p/q$ ($p \ge 1$, то есть $2^{tK} \mid (q \cdot x + p)$), то произведение
    2-адического масштаба $2^{tK}$ на нечётную массу дефекта $\text{odd}(q \cdot x + p)$
    не может превышать сам дефект:
    $$2^{t \cdot K} \cdot \text{odd}(q \cdot x + p) \le q \cdot x + p.$$ -/
theorem adelic_slip_capacity_bound (K t p q x : Nat) (hp : p ≥ 1)
    (happrox : 2 ^ (t * K) ∣ (q * x + p)) :
    (2 ^ (t * K)) * (splitTwoAdic (q * x + p)).2 ≤ q * x + p := by
  have hpos : q * x + p > 0 := by omega
  obtain ⟨hdec, hodd⟩ := splitTwoAdic_spec (q * x + p) hpos
  let v := (splitTwoAdic (q * x + p)).1
  let u := (splitTwoAdic (q * x + p)).2
  -- Из 2^(tK) ∣ 2^v * u и Coprime(2^(tK), u) следует 2^(tK) ∣ 2^v, откуда tK ≤ v
  have hdvd_v : 2 ^ (t * K) ∣ 2 ^ v := by
    have hcop : Nat.Coprime (2 ^ (t * K)) u := by
      have h2 : Nat.Coprime 2 u := by
        dsimp only [Nat.Coprime]
        rw [Nat.gcd_rec]
        have hmod : u % 2 = 1 := hodd
        rw [hmod]
        rfl
      exact Nat.Coprime.pow_left (t * K) h2
    have hprod : 2 ^ (t * K) ∣ (2 ^ v) * u := by
      change 2 ^ (t * K) ∣ (2 ^ (splitTwoAdic (q * x + p)).1) * (splitTwoAdic (q * x + p)).2
      rw [hdec]
      exact happrox
    exact hcop.dvd_of_dvd_mul_right hprod
  have hle_pow : 2 ^ (t * K) ≤ 2 ^ v := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd_v
  have hmul : (2 ^ (t * K)) * u ≤ (2 ^ v) * u := Nat.mul_le_mul_right u hle_pow
  change (2 ^ (t * K)) * u ≤ q * x + p
  rw [← hdec]
  exact hmul

/-- **Теорема 2 (Адельный запрет скольжения вдоль траектории `adelic_slip_burnout_horizon`):**
    Если натуральное число $x \neq y$ имитирует эталонную орбиту $y$ на протяжении $t$ макро-прыжков
    в окне $K \ge 1$, то начальная 2-адическая точность и нечётная масса отклонения связаны
    жёстким барьером:
    $$2^{t \cdot K} \cdot \text{odd}(|x - y|) \le |x - y|.$$
    Никакое «бесшумное скольжение» без расхода $t \cdot K$ бит невозможно. -/
theorem adelic_slip_burnout_horizon (K t x y : Nat) (hK : K ≥ 1) (hne : x ≠ y)
    (hsame : ∀ i < t, (hyperIter K i x) % (2 ^ K) = (hyperIter K i y) % (2 ^ K)) :
    (2 ^ (t * K)) * (splitTwoAdic (natDist x y)).2 ≤ natDist x y := by
  obtain ⟨hv_eq, _⟩ := adelic_balance_law K t x y hK hne hsame
  have hd0_pos : natDist x y > 0 := by
    dsimp only [natDist]
    by_cases hge : x ≥ y
    · simp only [hge, ↓reduceIte]; omega
    · simp only [hge, ↓reduceIte]; omega
  obtain ⟨hdec0, _⟩ := splitTwoAdic_spec (natDist x y) hd0_pos
  let v0 := (splitTwoAdic (natDist x y)).1
  let vt := (splitTwoAdic (natDist (hyperIter K t x) (hyperIter K t y))).1
  let u0 := (splitTwoAdic (natDist x y)).2
  have hle_exp : t * K ≤ v0 := by omega
  have hle_pow : 2 ^ (t * K) ≤ 2 ^ v0 := Nat.pow_le_pow_right (by decide) hle_exp
  have hmul : (2 ^ (t * K)) * u0 ≤ (2 ^ v0) * u0 := Nat.mul_le_mul_right u0 hle_pow
  change (2 ^ (t * K)) * u0 ≤ natDist x y
  rw [← hdec0]
  exact hmul

/-- Выводит таблицу минимальных порогов размера $x_{\min}(t) = \lceil (2^{8t} - p) / q \rceil$
    для скольжения вдоль 4 рациональных циклов скелета $K = 8$ -/
def inspectAdelicSlipBarrier : IO Unit := do
  let cycles : List (String × Nat × Nat) := [
    ("C1 [103] (ω = -2579/1931)", 2579, 1931),
    ("C2 [63,71,253] (ω = -94612847/52949039)", 94612847, 52949039),
    ("C3 [191,235,253] (ω = -1484160155/1145484251)", 1484160155, 1145484251),
    ("C4 [63,233,235,253] (ω = -505340097953/278134569185)", 505340097953, 278134569185)
  ]
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " АДЕЛЬНЫЙ ЗАПРЕТ СКОЛЬЖЕНИЯ: МИНИМАЛЬНЫЙ РАЗМЕР x_min(t) ДЛЯ t ПРЫЖКОВ (K = 8)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for (label, p, q) in cycles do
    IO.println s!"  • {label}:"
    for t in [2, 4, 6, 8] do
      let mod2 := 2 ^ (8 * t)
      let xMin := if mod2 > p then (mod2 - p + q - 1) / q else 1
      IO.println s!"      └─▶ t = {t} прыжков ({8 * t} бит точности): требуется x ≥ {xMin}"

def run : IO Unit := do
  inspectAdelicSlipBarrier

end CollatzRemake.q01__CantorShift.f101t__AdelicSlipBarrier
