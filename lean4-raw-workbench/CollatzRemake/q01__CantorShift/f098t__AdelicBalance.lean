import CollatzRemake.q01__CantorShift.f097t__UltrametricDynamics

/-!
# Закон Адельного Баланса на Канторовом Аттракторе (`q01__CantorShift.f098t__AdelicBalance`)

Формально объединяет 2-адическую и архимедову компоненты расхождения двух орбит в одном
канторовом цилиндре в единый неасимптотический закон сохранения:
* `splitTwoAdic`: конструктивное разложение любого $n > 0$ в пару `(v, u)` такую, что
  $n = 2^v \cdot u$ и $u \bmod 2 = 1$.
* `two_adic_decomp_unique`: единственность разложения $2^a \cdot u = 2^b \cdot w$ при нечётных $u, w$.
* `adelic_balance_law`: **Теорема Адельного Инварианта Разности** —
  вдоль любого общего маршрута длины $t$ в цилиндре одновременно выполняются:
  1. $v_2(\Delta_0) = v_2(\Delta_t) + t \cdot K$ (выгорание 2-адической точности);
  2. $\text{odd}(\Delta_t) = 3^{S_t} \cdot \text{odd}(\Delta_0)$ (экспоненциальное раздутие нечётной массы).
* `inspectAdelicEjection`: вычислительный зонд адельного выталкивания орбиты из окрестности
  рационального 3-цикла $\omega = -94612847 / 52949039$ в окне $K = 8$.
-/

namespace CollatzRemake.q01__CantorShift.f098t__AdelicBalance

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout
open CollatzRemake.q01__CantorShift.f097t__UltrametricDynamics

/-- Разлагает натуральное число $n$ на `(v, u)` с ограничением по топливу `fuel`:
    если $n > 0$ и `fuel ≥ n`, возвращает $v = v_2(n)$ и нечётную часть $u = \text{odd}(n)$ -/
def splitTwoAdicAux : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | f + 1, n =>
      if n == 0 || n % 2 == 1 then (0, n)
      else
        let (v, u) := splitTwoAdicAux f (n / 2)
        (v + 1, u)

/-- Каноническое 2-адическое разложение $n \mapsto (v_2(n), \text{odd}(n))$ -/
def splitTwoAdic (n : Nat) : Nat × Nat :=
  splitTwoAdicAux n n

/-- Корректность разложения: для любого $n > 0$ и `fuel ≥ n` выполняется $2^v \cdot u = n$ и $u \bmod 2 = 1$ -/
theorem splitTwoAdicAux_spec : ∀ (fuel n : Nat), n > 0 → fuel ≥ n →
    (2 ^ (splitTwoAdicAux fuel n).1) * (splitTwoAdicAux fuel n).2 = n ∧
    (splitTwoAdicAux fuel n).2 % 2 = 1
  | 0, n, hpos, hfuel => by omega
  | f + 1, n, hpos, hfuel => by
      dsimp only [splitTwoAdicAux]
      by_cases hstop : (n == 0 || n % 2 == 1) = true
      · simp only [hstop, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
        have hn_ne : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hn_ne, Bool.false_or] at hstop
        exact ⟨trivial, beq_iff_eq.mp hstop⟩
      · have hnot : (n == 0 || n % 2 == 1) = false := Bool.eq_false_iff.mpr hstop
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        have hmod_ne1 : n % 2 ≠ 1 := by
          intro h1
          have : (n == 0 || n % 2 == 1) = true := by simp [h1]
          rw [this] at hnot; cases hnot
        have hmod0 : n % 2 = 0 := by omega
        have hhalf_pos : n / 2 > 0 := by omega
        have hhalf_le : f ≥ n / 2 := by omega
        have ih := splitTwoAdicAux_spec f (n / 2) hhalf_pos hhalf_le
        refine ⟨?_, ih.2⟩
        rw [Nat.pow_succ, Nat.mul_right_comm, ih.1]
        omega

/-- Следствие для `splitTwoAdic n` при $n > 0$ -/
theorem splitTwoAdic_spec (n : Nat) (hpos : n > 0) :
    (2 ^ (splitTwoAdic n).1) * (splitTwoAdic n).2 = n ∧
    (splitTwoAdic n).2 % 2 = 1 :=
  splitTwoAdicAux_spec n n hpos (Nat.le_refl n)

/-- **Лемма 1 (Единственность 2-адического разложения `two_adic_decomp_unique`):**
    Если $2^a \cdot u = 2^b \cdot w$ и оба числа $u, w$ нечётны ($u \bmod 2 = 1$, $w \bmod 2 = 1$),
    то $a = b$ и $u = w$. -/
theorem two_adic_decomp_unique : ∀ (a b u w : Nat),
    u % 2 = 1 → w % 2 = 1 → (2 ^ a) * u = (2 ^ b) * w → a = b ∧ u = w
  | 0, 0, u, w, _, _, heq => by
      simp only [Nat.pow_zero, Nat.one_mul] at heq
      exact ⟨rfl, heq⟩
  | 0, b + 1, u, w, hu, _, heq => by
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_right_comm] at heq
      omega
  | a + 1, 0, u, w, _, hw, heq => by
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_right_comm] at heq
      omega
  | a + 1, b + 1, u, w, hu, hw, heq => by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_right_comm (2 ^ a), Nat.mul_right_comm (2 ^ b)] at heq
      have hcancel : (2 ^ a) * u = (2 ^ b) * w := by omega
      have ih := two_adic_decomp_unique a b u w hu hw hcancel
      exact ⟨by omega, ih.2⟩

/-- Вспомогательная лемма: произведение нечётных чисел нечётно -/
private theorem odd_mul_odd {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1) : (x * y) % 2 = 1 := by
  rw [Nat.mul_mod, hx, hy]

/-- Степень тройки всегда нечётна: $(3^s) \bmod 2 = 1$ -/
theorem pow3_odd : ∀ (s : Nat), (3 ^ s) % 2 = 1
  | 0 => rfl
  | s + 1 => by
      rw [Nat.pow_succ]
      exact odd_mul_odd (pow3_odd s) rfl

/-- **Теорема 1 (Закон Адельного Баланса Разности `adelic_balance_law`):**
    Пусть $x \neq y$ и на протяжении $t$ гипершагов орбиты $x$ и $y$ идут по одному маршруту
    в канторовом цилиндре ($\forall i < t,\; H_K^i(x) \bmod 2^K = H_K^i(y) \bmod 2^K$).
    Пусть $\Delta_0 = |x - y| = 2^{v_0} u_0$ и $\Delta_t = |H_K^t(x) - H_K^t(y)| = 2^{v_t} u_t$.
    Тогда одновременно выполняются:
    1. $v_0 = v_t + t \cdot K$ (жёсткий 2-адический баланс);
    2. $u_t = 3^{S_t(x)} \cdot u_0$ (жёсткий архимедов баланс нечётной массы). -/
theorem adelic_balance_law (K t x y : Nat) (hK : K ≥ 1) (hne : x ≠ y)
    (hsame : ∀ i < t, (hyperIter K i x) % (2 ^ K) = (hyperIter K i y) % (2 ^ K)) :
    (splitTwoAdic (natDist x y)).1 = (splitTwoAdic (natDist (hyperIter K t x) (hyperIter K t y))).1 + t * K ∧
    (splitTwoAdic (natDist (hyperIter K t x) (hyperIter K t y))).2 =
      (3 ^ pathOddSum K t x) * (splitTwoAdic (natDist x y)).2 := by
  have hlaw := hyperIter_cylinder_dist_law K hK t x y hsame
  have hd0_pos : natDist x y > 0 := by
    dsimp only [natDist]
    by_cases hge : x ≥ y
    · simp only [hge, ↓reduceIte]; omega
    · simp only [hge, ↓reduceIte]; omega
  have hdt_pos : natDist (hyperIter K t x) (hyperIter K t y) > 0 := by
    have hp3 : 3 ^ pathOddSum K t x > 0 := Nat.pow_pos (by decide)
    have hp2 : 2 ^ (t * K) > 0 := Nat.pow_pos (by decide)
    have hprod_pos : (3 ^ pathOddSum K t x) * natDist x y > 0 := Nat.mul_pos hp3 hd0_pos
    rw [← hlaw] at hprod_pos
    exact Classical.byContradiction fun hzero => by
      have hz : natDist (hyperIter K t x) (hyperIter K t y) = 0 := by omega
      rw [hz, Nat.mul_zero] at hprod_pos
      omega
  obtain ⟨hdec0, hodd0⟩ := splitTwoAdic_spec (natDist x y) hd0_pos
  obtain ⟨hdect, hoddt⟩ := splitTwoAdic_spec (natDist (hyperIter K t x) (hyperIter K t y)) hdt_pos
  let v0 := (splitTwoAdic (natDist x y)).1
  let u0 := (splitTwoAdic (natDist x y)).2
  let vt := (splitTwoAdic (natDist (hyperIter K t x) (hyperIter K t y))).1
  let ut := (splitTwoAdic (natDist (hyperIter K t x) (hyperIter K t y))).2
  have hcomb : (2 ^ (t * K + vt)) * ut = (2 ^ v0) * ((3 ^ pathOddSum K t x) * u0) := by
    calc (2 ^ (t * K + vt)) * ut
      _ = (2 ^ (t * K)) * ((2 ^ vt) * ut) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ = (2 ^ (t * K)) * natDist (hyperIter K t x) (hyperIter K t y) := by rw [hdect]
      _ = (3 ^ pathOddSum K t x) * natDist x y := hlaw
      _ = (3 ^ pathOddSum K t x) * ((2 ^ v0) * u0) := by rw [hdec0]
      _ = (2 ^ v0) * ((3 ^ pathOddSum K t x) * u0) := by rw [Nat.mul_left_comm]
  have hodd_rhs : ((3 ^ pathOddSum K t x) * u0) % 2 = 1 :=
    odd_mul_odd (pow3_odd (pathOddSum K t x)) hodd0
  obtain ⟨hv_eq, hu_eq⟩ := two_adic_decomp_unique (t * K + vt) v0 ut ((3 ^ pathOddSum K t x) * u0) hoddt hodd_rhs hcomb
  exact ⟨by omega, hu_eq⟩

/-- **Теорема 2 (Адельное произведение нормы разности `adelic_product_identity`):**
    В целых числах выполняется $\Delta_t \cdot 2^{v_2(\Delta_0)} = 3^{S_t(x)} \cdot \Delta_0 \cdot 2^{v_2(\Delta_t)}$. -/
theorem adelic_product_identity (K t x y : Nat) (hK : K ≥ 1) (hne : x ≠ y)
    (hsame : ∀ i < t, (hyperIter K i x) % (2 ^ K) = (hyperIter K i y) % (2 ^ K)) :
    natDist (hyperIter K t x) (hyperIter K t y) * (2 ^ (splitTwoAdic (natDist x y)).1) =
      (3 ^ pathOddSum K t x) * natDist x y * (2 ^ (splitTwoAdic (natDist (hyperIter K t x) (hyperIter K t y))).1) := by
  obtain ⟨hv_eq, _⟩ := adelic_balance_law K t x y hK hne hsame
  have hlaw := hyperIter_cylinder_dist_law K hK t x y hsame
  let v0 := (splitTwoAdic (natDist x y)).1
  let vt := (splitTwoAdic (natDist (hyperIter K t x) (hyperIter K t y))).1
  calc natDist (hyperIter K t x) (hyperIter K t y) * (2 ^ v0)
    _ = natDist (hyperIter K t x) (hyperIter K t y) * (2 ^ (vt + t * K)) := by dsimp only [v0, vt]; rw [hv_eq]
    _ = ((2 ^ (t * K)) * natDist (hyperIter K t x) (hyperIter K t y)) * (2 ^ vt) := by
          rw [Nat.pow_add, Nat.mul_comm (2 ^ vt), ← Nat.mul_assoc, Nat.mul_comm (2 ^ (t * K))]
    _ = ((3 ^ pathOddSum K t x) * natDist x y) * (2 ^ vt) := by rw [hlaw]

/-- Зонд адельного выталкивания: наблюдает одновременное сгорание 2-адического резерва $v_2(\Delta_t)$
    и взрывной рост нечётной массы $\text{odd}(\Delta_t)$ рядом с 3-циклом $\omega = -94612847 / 52949039$ ($K=8$) -/
def inspectAdelicEjection : IO Unit := do
  let K := 8
  -- 48-битное приближение к 3-циклу I [63, 71, 253] (52949039 * y + 94612847 ≡ 0 mod 2^48)
  let rec liftC2 (curD curY : Nat) : Nat :=
    if curD ≥ 48 then curY
    else
      let nextD := curD + 8
      let m := (List.range 256).find? (fun k =>
        (52949039 * (curY + (2 ^ curD) * k) + 94612847) % (2 ^ nextD) == 0) |>.getD 0
      liftC2 nextD (curY + (2 ^ curD) * m)
  let y := liftC2 0 0
  -- Возмущение x = y + 3 * 2^32 (начальный 2-адический резерв v_0 = 32, нечётная масса u_0 = 3)
  let x := y + 3 * (2 ^ 32)
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " ЗОНД АДЕЛЬНОГО БАЛАНСА: СГОРАНИЕ v_2 И РОСТ НЕЧЁТНОЙ МАССЫ (3-цикл [63,71,253])"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let mut curX := x
  let mut curY := y
  for t in List.range 6 do
    let d := natDist curX curY
    let (v, u) := splitTwoAdic d

    IO.println s!"  [Шаг t = {t}] x mod 256 = {curX % 256} | y mod 256 = {curY % 256} │ v_2(Δ) = {v} │ нечётная масса u = {u}"
    curX := hyperStep K curX
    curY := hyperStep K curY

def run : IO Unit := do
  inspectAdelicEjection


end CollatzRemake.q01__CantorShift.f098t__AdelicBalance
