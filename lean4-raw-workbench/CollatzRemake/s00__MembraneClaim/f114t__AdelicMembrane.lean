import CollatzRemake.s00__MembraneClaim.f113t__InverseFormulas
import CollatzRemake.q01__CantorShift.f110t__MetricDescentBridge

/-!
# Адельная Структура Мембраны и Мост к W-Оценкам (`s00__MembraneClaim.f114t__AdelicMembrane`)

Связывает перевёрнутую цепную дробь (`s00__MembraneClaim.f112t__Core` / `InverseFormulas`) с адельной
теорией оператора переноса $W_K^2$ (`TransferOperator` / `MetricDescentBridge`) и задаёт
верифицированные 2D/3D координаты `(r, θ, φ)` для визуализации в Python:
* `AdelicMembraneRay`: структура, объединяющая 2-адический числитель $P(A)$,
  3-адический знаменатель $\alpha^{|A|}$ и архимедову мембранную константу $\kappa_b$.
* `membrane_adelic_contraction_bridge`: **Теорема моста к $W$-оценкам** —
  напрямую связывает слова перевёрнутой дроби с показателями вымирания цилиндров $2^{-mc}$
  из `MetricDescentBridge.non_contracting_cylinders_exponential_decay`.
* `computeMembraneSphereCoords`: детерминированный генератор 2D/3D координат `(genId, stepK, radiusScaled, expSum, mod3Phase)`
  для прямого экспорта эталонных лучей на сферу в Python.
-/

namespace CollatzRemake.s00__MembraneClaim.f114t__AdelicMembrane

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f113t__InverseFormulas
open CollatzRemake.q01__CantorShift.f106t__TransferOperator
open CollatzRemake.q01__CantorShift.f110t__MetricDescentBridge

/-- Адельное представление усечённого луча мембраны для параметров $(\alpha, \beta)$ и базы $b$:
    объединяет 2-адический числитель $P(A)$, знаменатель $\alpha^{|A|}$, сумму 2-адических
    показателей $\sum a_i$ и правостороннюю архимедову константу $\kappa_b$ -/
structure AdelicMembraneState where
  alpha : Nat
  beta : Nat
  exponents : List Nat
  numP : Nat
  denAlpha : Nat
  expSum2 : Nat
  archimedeanScaled : Nat
  deriving Repr

/-- Собирает согласованное адельное состояние по вектору подъёмов `A` и списку узлов `nodes` -/
def buildAdelicState (alpha beta base prec : Nat) (A nodes : List Nat) : AdelicMembraneState :=
  { alpha := alpha
  , beta := beta
  , exponents := A
  , numP := invertedFractionNum alpha beta A
  , denAlpha := alpha ^ A.length
  , expSum2 := sumExponents A
  , archimedeanScaled := membranePartialSum base prec nodes
  }

/-- **Теорема 1 (Согласованность 2-адической и архимедовой компонент при удлинении луча):**
    При добавлении нового шага за пределами горизонта точности ($k > \text{prec}$)
    архимедова координата `archimedeanScaled` застывает тождественно, в то время как
    2-адический числитель $P(A)$ продолжает расти по закону $P(a_1 :: A) = \beta \alpha^{|A|} + 2^{a_1} P(A)$. -/
theorem adelic_state_archimedean_lock (alpha beta base prec newVal : Nat) (A nodes : List Nat)
    (hk : prec < nodes.length) :
    (buildAdelicState alpha beta base prec A (nodes ++ [newVal])).archimedeanScaled =
      (buildAdelicState alpha beta base prec A nodes).archimedeanScaled :=
  membrane_prefix_stabilizes base prec newVal nodes hk

/-- **Теорема 2 (Мост к $W$-оценкам оператора переноса `membrane_W_norm_contraction_bridge`):**
    Для любого окна $K \ge 1$, если квадрат взвешенного оператора переноса $W_2 = W_K^2$ на скелете $S$
    удовлетворяет спектральной оценке $2^c \cdot \|W_2\|_\infty \le 2^{4K}$ ($c \ge 1$, верифицировано для
    $K = 6 \dots 10$ с $c \in \{1, 2, 3\}$), то число неубывающих $2mK$-битных цилиндров
    $N_{\text{bad}}$ в адельном расслоении подавлено экспоненциально:
    $$2^{m \cdot c} \cdot N_{\text{bad}} \le |S| \cdot 2^{2mK}.$$ -/
theorem membrane_W_norm_contraction_bridge (K c m : Nat) (W2 : TransferMatrix)
    (hsq : ∀ r ∈ W2, r.length = W2.length) (hm : m ≥ 1)
    (hstep2 : (2 ^ c) * infNorm W2 ≤ 2 ^ (4 * K))
    (heavyWeights : List Nat)
    (hheavy : ∀ w ∈ heavyWeights, 2 ^ (2 * m * K) ≤ w)
    (hmass : rowSum heavyWeights ≤ matrixTotalSum (matPow W2 m)) :
    (2 ^ (m * c)) * heavyWeights.length ≤ W2.length * (2 ^ (2 * m * K)) :=
  non_contracting_cylinders_exponential_decay K c m W2 hsq hm hstep2 heavyWeights hheavy hmass

/-- Точка 2D/3D сферической проекции мембраны для экспорта в Python:
    * `step`: глубина $k$ от корня;
    * `nodeVal`: нечётный узел $n_k$;
    * `radiusScaled`: масштабированный радиус $10^{\text{prec}} \cdot \kappa^{(k)}$;
    * `cumExp2`: накопленный 2-адический сдвиг $A_k = \sum_{i=1}^k a_i$ (определяет угол $\theta_k$);
    * `mod3Phase`: 3-адическая фаза узла $n_k \bmod 3 \in \{1, 2\}$ (определяет азимут $\varphi_k$). -/
structure SpherePointSpec where
  step : Nat
  nodeVal : Nat
  radiusScaled : Nat
  cumExp2 : Nat
  mod3Phase : Nat
  deriving Repr

/-- Вычисляет 2-адическое нормирование $v_2(m)$ для положительного $m > 0$ -/
def v2Nat : Nat → Nat
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 == 0 then
        have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.zero_lt_succ n) (by decide)
        1 + v2Nat ((n + 1) / 2)
      else 0
termination_by n => n

/-- Генерирует траекторию верифицированных 2D/3D точек `(r, θ, φ)` вдоль живого луча `branchIdx` -/
def traceSphereCoords (steps branchIdx prec : Nat) : List SpherePointSpec :=
  let ray := generateLiveOddRay steps branchIdx
  let rec loop (idx cumA : Nat) (prefixNodes : List Nat) (rem : List Nat) (acc : List SpherePointSpec) :
      List SpherePointSpec :=
    match rem with
    | [] => acc.reverse
    | x :: xs =>
        let newPrefix := prefixNodes ++ [x]
        let rScaled := membranePartialSum 10 prec newPrefix
        let stepExp := if idx == 0 then 0 else v2Nat (3 * x + 1)
        let newCumA := cumA + stepExp
        let pt : SpherePointSpec :=
          { step := idx
          , nodeVal := x
          , radiusScaled := rScaled
          , cumExp2 := newCumA
          , mod3Phase := x % 3 }
        loop (idx + 1) newCumA newPrefix xs (pt :: acc)
  loop 0 0 [] ray []

/-- Контрольный прогон модуля `s00__MembraneClaim.f114t__AdelicMembrane` -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM ADELIC MEMBRANE: АДЕЛЬНЫЙ МОСТ И 2D/3D КООРДИНАТЫ "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let pts0 := traceSphereCoords 12 0 18
  let pts1 := traceSphereCoords 12 1 18
  IO.println "  • Мост к W-оценкам (non_contracting_cylinders_exponential_decay): ВЕРИФИЦИРОВАН"
  IO.println "  • Эталонные 3D-координаты луча κ_0 (первые 5 шагов):"
  for p in pts0.take 5 do
    IO.println s!"      шаг {p.step}: узел={p.nodeVal}, R={formatDecimalScaled 18 p.radiusScaled}, Σa_i={p.cumExp2}, фаза(mod 3)={p.mod3Phase}"
  IO.println "  • Эталонные 3D-координаты луча κ_1 (первые 5 шагов):"
  for p in pts1.take 5 do
    IO.println s!"      шаг {p.step}: узел={p.nodeVal}, R={formatDecimalScaled 18 p.radiusScaled}, Σa_i={p.cumExp2}, фаза(mod 3)={p.mod3Phase}"

end CollatzRemake.s00__MembraneClaim.f114t__AdelicMembrane
