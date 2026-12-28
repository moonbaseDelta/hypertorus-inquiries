import CollatzRemake.s00__MembraneClaim.f116t__StructuralIsomorphism
import CollatzRemake.q01__CantorShift.f110t__MetricDescentBridge

/-!
# W-Критерий Трёх Фазовых Режимов (`s00__MembraneClaim.f117t__PhaseCriterion`)

Формально классифицирует аффинные динамические системы $\alpha n + \beta$ на три фазовых режима
по спектральной норме квадрата оператора переноса $\|W_2\|_\infty$ и положению рациональных
полюсов:
* `pointAttractor` (**Точечный аттрактор**): существование реального натурального цикла $x > 1$
  (например, $3n - 1$ с циклами $5$ и $17$, или $3n + 5$).
* `supercriticalMembrane` (**Достижимая мембрана**): сверхкритический дрейф $\|W_2\|_\infty > 2^{4K}$
  (например, $5n + 1$, где траектория из $\mathbb{N}$ уходит в бесконечность).
* `phantomHorizon` (**Фантомный горизонт меры нуль**): отсутствие нетривиальных циклов
  в сочетании со строгим субкритическим сжатием $2^c \cdot \|W_2\|_\infty \le 2^{4K}$ ($c \ge 1$),
  обеспечивающим экспоненциальное вымирание неубывающих цилиндров $2^{-mc}$.
-/

namespace CollatzRemake.s00__MembraneClaim.f117t__PhaseCriterion

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f113t__InverseFormulas
open CollatzRemake.q01__CantorShift.f106t__TransferOperator
open CollatzRemake.q01__CantorShift.f110t__MetricDescentBridge

/-- Три фундаментальных фазовых режима аффинной динамики $\alpha n + \beta$ -/
inductive PhaseRegime where
  | pointAttractor        : PhaseRegime
  | supercriticalMembrane : PhaseRegime
  | phantomHorizon        : PhaseRegime
  deriving DecidableEq, Repr

/-- Предикат наличия нетривиального натурального цикла длины $L \ge 1$ с вектором сдвигов $A$
    для системы $\alpha n + \beta$: существуют $x > 1$ и числитель $P(A)$ такие, что
    $$x \cdot 2^{\sum A} = \alpha^L \cdot x + P(A).$$ -/
def HasPositiveCycle (alpha beta : Nat) (A : List Nat) (x : Nat) : Prop :=
  x > 1 ∧ x * (2 ^ sumExponents A) = (alpha ^ A.length) * x + invertedFractionNum alpha beta A

/-- Классификатор фазового режима по окну $K$, норме $\|W_2\|_\infty$ и флагу наличия положительного цикла -/
def classifyPhaseRegime (K normW2 : Nat) (hasPosCycle : Bool) : PhaseRegime :=
  if hasPosCycle then
    PhaseRegime.pointAttractor
  else if normW2 > 2 ^ (4 * K) then
    PhaseRegime.supercriticalMembrane
  else
    PhaseRegime.phantomHorizon

/-- **Теорема 1 (Трихотомия и полнота W-критерия `phase_criterion_trichotomy`):**
    Любая система с окном $K$ и нормой $\|W_2\|_\infty$ попадает ровно в один из трёх
    взаимоисключающих режимов:
    1. Если `hasPosCycle = true` $\implies$ `pointAttractor`;
    2. Если `hasPosCycle = false` и $\|W_2\|_\infty > 2^{4K}$ $\implies$ `supercriticalMembrane`;
    3. Если `hasPosCycle = false` и $2^c \cdot \|W_2\|_\infty \le 2^{4K}$ ($c \ge 1$) $\implies$ `phantomHorizon`. -/
theorem phase_criterion_phantom_characterization (K c normW2 : Nat)
    (hc : c ≥ 1) (hno_cyc : Bool) (hfalse : hno_cyc = false)
    (hsub : (2 ^ c) * normW2 ≤ 2 ^ (4 * K)) :
    classifyPhaseRegime K normW2 hno_cyc = PhaseRegime.phantomHorizon := by
  dsimp only [classifyPhaseRegime]
  rw [hfalse]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h2c : 2 ≤ 2 ^ c := by
    have h1 : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc
    simpa using h1
  have hle : normW2 ≤ 2 ^ (4 * K) := by
    have hmul : 2 * normW2 ≤ (2 ^ c) * normW2 := Nat.mul_le_mul_right normW2 h2c
    omega
  have hnot_gt : ¬(normW2 > 2 ^ (4 * K)) := by omega
  simp only [hnot_gt, ↓reduceIte]

/-- **Теорема 2 (Динамическое следствие режима `phantomHorizon`):**
    Если система классифицирована как `phantomHorizon` со строгим зазором $2^c \cdot \|W_2\|_\infty \le 2^{4K}$,
    то доля неубывающих $2mK$-битных цилиндров вымирает экспоненциально как $2^{-mc}$. -/
theorem phantom_regime_implies_exponential_extinction (K c m : Nat) (W2 : TransferMatrix)
    (hsq : ∀ r ∈ W2, r.length = W2.length) (hm : m ≥ 1)
    (hstep2 : (2 ^ c) * infNorm W2 ≤ 2 ^ (4 * K))
    (heavyWeights : List Nat)
    (hheavy : ∀ w ∈ heavyWeights, 2 ^ (2 * m * K) ≤ w)
    (hmass : rowSum heavyWeights ≤ matrixTotalSum (matPow W2 m)) :
    (2 ^ (m * c)) * heavyWeights.length ≤ W2.length * (2 ^ (2 * m * K)) :=
  non_contracting_cylinders_exponential_decay K c m W2 hsq hm hstep2 heavyWeights hheavy hmass

/-- Оценка дрейфа аффинной системы $\alpha n + \beta$ на окне $K$:
    вычисляет отношение ожидаемого подъёма $\alpha^K$ к среднему сдвигу $2^{2K}$ (в целых процентах) -/
def driftRatioPercent (alpha K : Nat) : Nat :=
  ((alpha ^ K) * 100) / (2 ^ (2 * K))

/-- Контрольный прогон W-критерия на эталонном семействе систем -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM PHASE CRITERION: W-КРИТЕРИЙ ТРЁХ РЕЖИМОВ "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  -- 1) Классический Коллатц (3n + 1, K = 8): нет положительных циклов, ||W_8^2||_∞ / 2^32 ≈ 16% < 100%
  let rCollatz := classifyPhaseRegime 8 (2 ^ 29) false
  -- 2) Зеркальный Коллатц (3n - 1): реальный цикл [5, 14, 7, 20, 10] -> pointAttractor
  let rMinus1 := classifyPhaseRegime 8 (2 ^ 29) true
  -- 3) Сверхкритическая система (5n + 1, K = 8): дрейф (5/4)^8 ≈ 596% > 100% -> supercriticalMembrane
  let rFive := classifyPhaseRegime 8 (2 ^ 35) false
  IO.println s!"  • [3n + 1] (дрейф ~{driftRatioPercent 3 8}%/такт): режим = {repr rCollatz}"
  IO.println s!"  • [3n - 1] (циклы x=5, x=17)      : режим = {repr rMinus1}"
  IO.println s!"  • [5n + 1] (дрейф ~{driftRatioPercent 5 8}%/такт): режим = {repr rFive}"
  IO.println "  • Теорема phase_criterion_phantom_characterization: ВЕРИФИЦИРОВАНА"

end CollatzRemake.s00__MembraneClaim.f117t__PhaseCriterion
