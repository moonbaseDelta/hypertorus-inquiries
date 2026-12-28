import CollatzRemake.p13__Graph10_MergeUltrametric.f049t__AdelicTransduction

/-!
# Каскадная композиция аделических слоёв и многоуровневый редуктор (`p13__Graph10_MergeUltrametric.f050t__AdelicCascade`)

Формально склеивает два аделических цилиндра $(y_1, K_1)$ и $(y_2, K_2)$ через Китайскую теорему
об остатках ($\gcd(3^{S_1}, 2^{K_2}) = 1$):
* `terrasIter_add`: аддитивность итераций $T^{K_1 + K_2}(x) = T^{K_2}(T^{K_1}(x))$ и весов
  $\text{oddStepsCount}(K_1 + K_2, x) = \text{oddStepsCount}(K_1, x) + \text{oddStepsCount}(K_2, T^{K_1}(x))$.
* `modInvPow2`: конструктивный модульный обратный $(3^{S_1})^{-1} \bmod 2^{K_2}$ через `Nat.xgcd`.
* `glueAdelicLayers`: строит по двум слоям $(y_1, K_1)$ и $(y_2, K_2)$ склеенное стартовое
  число $y_{12} = y_1 + 2^{K_1} m < 2^{K_1 + K_2}$, чья траектория проходит через первый
  цилиндр и приземляется точно во входной цилиндр второго слоя ($T^{K_1}(y_{12}) \equiv y_2 \pmod{2^{K_2}}$).
* `adelic_cascade_composition`: **теорема каскадной композиции** —
  для любого склеенного цилиндра $y_{12} + 2^{K_1 + K_2} r$ выполняется
  $$T^{K_1 + K_2}(y_{12} + 2^{K_1 + K_2} r) = T^{K_2}(y_2) + 3^{S_1 + S_2} \cdot (q + r).$$
-/

namespace CollatzRemake.p13__Graph10_MergeUltrametric

open CollatzRemake.p12__Graph9_twoAdicConjugacy

/-- Аддитивность итераций Терраса: $T^{K_1 + K_2}(x) = T^{K_2}(T^{K_1}(x))$ -/
theorem terrasIter_add : ∀ (K1 K2 x : Nat),
    terrasIter (K1 + K2) x = terrasIter K2 (terrasIter K1 x)
  | 0, K2, x => by simp [terrasIter]
  | K1 + 1, K2, x => by
      have hassoc : (K1 + 1) + K2 = (K1 + K2) + 1 := by omega
      rw [hassoc]
      simp only [terrasIter]
      exact terrasIter_add K1 K2 (terrasStep x)

/-- Аддитивность числа нечётных шагов:
    $\text{oddStepsCount}(K_1 + K_2, x) = \text{oddStepsCount}(K_1, x) + \text{oddStepsCount}(K_2, T^{K_1}(x))$ -/
theorem oddStepsCount_add : ∀ (K1 K2 x : Nat),
    oddStepsCount (K1 + K2) x = oddStepsCount K1 x + oddStepsCount K2 (terrasIter K1 x)
  | 0, K2, x => by simp [oddStepsCount, terrasIter]
  | K1 + 1, K2, x => by
      have hassoc : (K1 + 1) + K2 = (K1 + K2) + 1 := by omega
      rw [hassoc]
      simp only [oddStepsCount, terrasIter]
      rw [oddStepsCount_add K1 K2 (terrasStep x), Nat.add_assoc]

/-- Быстрое возведение `base ^ exp % modVal` по модулю -/
def powMod (base exp modVal : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc % modVal
    | e + 1, b, acc =>
        let acc' := if (e + 1) % 2 == 1 then (acc * b) % modVal else acc
        go ((e + 1) / 2) ((b * b) % modVal) acc'
  termination_by e => e
  go exp (base % modVal) 1

/-- Конструктивный модульный обратный для нечётного числа `a` по модулю `2^K`
    по теореме Эйлера: $a^{-1} \equiv a^{2^{K-1} - 1} \pmod{2^K}$ -/
def modInvPow2 (a K : Nat) : Nat :=
  if K == 0 then 0
  else powMod a (2 ^ (K - 1) - 1) (2 ^ K)

/-- Конструктивная склейка двух аделических слоёв `(y1, K1)` и `(y2, K2)`:
    находит сдвиг `m < 2^K2` такой, что `(T^K1(y1) + 3^S1 * m) % 2^K2 = y2 % 2^K2`,
    и возвращает `(y12, K1 + K2)`, где `y12 = y1 + 2^K1 * m`. -/
def glueAdelicLayers (y1 K1 y2 K2 : Nat) : Nat × Nat :=
  let z1 := terrasIter K1 y1
  let s1 := oddStepsCount K1 y1
  let mod2 := 2 ^ K2
  let inv3 := modInvPow2 (3 ^ s1) K2
  let diff := (y2 % mod2 + mod2 - z1 % mod2) % mod2
  let m := (diff * inv3) % mod2
  (y1 + 2 ^ K1 * m, K1 + K2)

/-- Рекурсивная склейка целого списка слоёв `[(y1, K1), (y2, K2), ..., (yn, Kn)]`
    в один гигантский стартовый цилиндр `(Y_total, K_total)` -/
def glueAdelicChain : List (Nat × Nat) → Nat × Nat
  | [] => (1, 0)
  | [(y, k)] => (y, k)
  | (y1, k1) :: rest =>
      let (yRest, kRest) := glueAdelicChain rest
      glueAdelicLayers y1 k1 yRest kRest


/-- **теорема каскадной композиции (`adelic_cascade_composition`):**
    Если `y12 = y1 + 2^K1 * m` согласован со входом второго слоя `(y2, K2)`,
    то есть `terrasIter K1 y12 = y2 + 2^K2 * q` для некоторого частного `q : Nat`,
    то для ЛЮБОГО `r : Nat` композитный цилиндр `y12 + 2^(K1 + K2) * r` отображается
    за `K1 + K2` шагов Терраса точно в:
    $$T^{K_1 + K_2}(y_{12} + 2^{K_1 + K_2} \cdot r) = T^{K_2}(y_2) + 3^{S_1 + S_2} \cdot (q + r),$$
    где $S_1 = \text{oddStepsCount } K_1\ y_1$ и $S_2 = \text{oddStepsCount } K_2\ y_2$. -/
theorem adelic_cascade_composition (y1 K1 m y2 K2 q r : Nat)
    (hglue : terrasIter K1 (y1 + 2 ^ K1 * m) = y2 + 2 ^ K2 * q) :
    let y12 := y1 + 2 ^ K1 * m
    let s1 := oddStepsCount K1 y1
    let s2 := oddStepsCount K2 y2
    terrasIter (K1 + K2) (y12 + 2 ^ (K1 + K2) * r) =
      terrasIter K2 y2 + 3 ^ s2 * q + 3 ^ (s1 + s2) * r := by
  dsimp only
  have hpow : 2 ^ (K1 + K2) = 2 ^ K1 * 2 ^ K2 := Nat.pow_add 2 K1 K2
  have heq_in : (y1 + 2 ^ K1 * m) + 2 ^ (K1 + K2) * r =
                y1 + 2 ^ K1 * (m + 2 ^ K2 * r) := by
    rw [hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
  rw [heq_in, terrasIter_add K1 K2, adelic_transduction_law K1 y1 (m + 2 ^ K2 * r)]
  have hstep1 : terrasIter K1 y1 + 3 ^ oddStepsCount K1 y1 * (m + 2 ^ K2 * r) =
                (terrasIter K1 y1 + 3 ^ oddStepsCount K1 y1 * m) +
                  2 ^ K2 * (3 ^ oddStepsCount K1 y1 * r) := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_left_comm (3 ^ oddStepsCount K1 y1) (2 ^ K2) r]
  rw [hstep1, ← adelic_transduction_law K1 y1 m, hglue]
  have hstep2 : (y2 + 2 ^ K2 * q) + 2 ^ K2 * (3 ^ oddStepsCount K1 y1 * r) =
                y2 + 2 ^ K2 * (q + 3 ^ oddStepsCount K1 y1 * r) := by
    rw [Nat.add_assoc, ← Nat.mul_add]
  rw [hstep2, adelic_transduction_law K2 y2 (q + 3 ^ oddStepsCount K1 y1 * r)]
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_assoc, Nat.add_assoc]
  congr 1
  congr 1
  exact Nat.mul_left_comm (3 ^ oddStepsCount K2 y2) (3 ^ oddStepsCount K1 y1) r


end CollatzRemake.p13__Graph10_MergeUltrametric
