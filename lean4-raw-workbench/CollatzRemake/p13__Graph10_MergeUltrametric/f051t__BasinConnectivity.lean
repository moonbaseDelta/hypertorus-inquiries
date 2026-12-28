import CollatzRemake.p13__Graph10_MergeUltrametric.f050t__AdelicCascade

/-!
# Склейка ультраметрических шаров и водосборных бассейнов (`p13__Graph10_MergeUltrametric.f051t__BasinConnectivity`)

Использует аделическую трансдукцию и опорные мосты для связывания соседних 2-адических
цилиндров и ультраметрических шаров в единый водосборный бассейн единицы `InOneBasin`:
* `InOneBasin n`: предикат принадлежности числа $n$ бассейну притяжения корня `1`
  ($\exists K,\ T^K(n) = 1$).
* `adelic_unit_shift_descent`: если $T^K(a) = 1$, то соседний цилиндр $a + 2^K$ за $K+1$
  тактов Терраса строго опускается в $\frac{3^{S_{\text{odd}}} + 1}{2}$.
* `adelic_even_shift_mod9_one`: при $S_{\text{odd}} \ge 2$ любой сдвиг $a + 2^{K+1} k$
  приземляется после $K$ тактов в нечётное число $z \equiv 1 \pmod 9$, попадающее
  под действие теоремы опорных мостов `all_active_mod9_bridges`.
* `basin_transfer_by_adelic_shift`: **Теорема склейки водосборных бассейнов** —
  если $T^K(a) = 1$ и редуцированное число $1 + 3^{S_{\text{odd}}} m \in \text{InOneBasin}$,
  то и $a + 2^K m \in \text{InOneBasin}$.
-/

namespace CollatzRemake.p13__Graph10_MergeUltrametric

open CollatzRemake.p12__Graph9_twoAdicConjugacy

/-- Предикат принадлежности числа $n$ водосборному бассейну единицы -/
def InOneBasin (n : Nat) : Prop :=
  ∃ K : Nat, terrasIter K n = 1

/-- Корень `1` принадлежит своему бассейну -/
theorem one_in_basin : InOneBasin 1 := ⟨0, rfl⟩

/-- Замкнутость бассейна относительно обратного сдвига Терраса:
    если $T^K(x) \in \text{InOneBasin}$, то $x \in \text{InOneBasin}$ -/
theorem inOneBasin_of_terrasIter (K x : Nat) (h : InOneBasin (terrasIter K x)) :
    InOneBasin x := by
  obtain ⟨K2, hK2⟩ := h
  refine ⟨K + K2, ?_⟩
  rw [terrasIter_add K K2 x, hK2]

/-- **Теорема единичного аделического сдвига (`adelic_unit_shift_descent`):**
    Если $T^K(a) = 1$ с числом нечётных шагов $S = \text{oddStepsCount } K\ a$,
    то соседний 2-адический цилиндр $a + 2^K$ за $K + 1$ тактов Терраса
    строго переходит в $\frac{3^S + 1}{2}$. -/
theorem adelic_unit_shift_descent (a K : Nat) (ha : terrasIter K a = 1) :
    let S := oddStepsCount K a
    terrasIter (K + 1) (a + 2 ^ K) = (3 ^ S + 1) / 2 := by
  dsimp only
  rw [terrasIter_add K 1 (a + 2 ^ K)]
  have htrans := adelic_transduction_law K a 1
  rw [Nat.mul_one, Nat.mul_one, ha] at htrans
  rw [htrans]
  have hp_odd : 3 ^ oddStepsCount K a % 2 = 1 := by
    induction oddStepsCount K a with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ]; omega
  have heven : ((1 + 3 ^ oddStepsCount K a) % 2 == 0) = true := by
    rw [beq_iff_eq]; omega
  simp only [terrasIter, terrasStep, heven, ↓reduceIte]
  omega


/-- **Теорема резонансного приземления в `1 (mod 9)` (`adelic_even_shift_mod9_one`):**
    Если $T^K(a) = 1$ и $S = \text{oddStepsCount } K\ a \ge 2$, то для любого $k \in \mathbb{N}$
    число $a + 2^{K+1} \cdot k$ за $K$ тактов Терраса приземляется в нечётное число
    $z = 1 + 2 \cdot 3^S \cdot k$, удовлетворяющее $z \bmod 2 = 1$ и $z \bmod 9 = 1$
    (тем самым гарантированно входя в область действия опорных мостов `all_active_mod9_bridges`). -/
theorem adelic_even_shift_mod9_one (a K k : Nat) (ha : terrasIter K a = 1)
    (hS : oddStepsCount K a ≥ 2) :
    let z := terrasIter K (a + 2 ^ (K + 1) * k)
    z % 2 = 1 ∧ z % 9 = 1 := by
  dsimp only
  have hpow : 2 ^ (K + 1) = 2 ^ K * 2 := Nat.pow_succ 2 K
  rw [hpow, Nat.mul_assoc]
  have htrans := adelic_transduction_law K a (2 * k)
  rw [ha] at htrans
  rw [htrans]
  have hp_odd : 3 ^ oddStepsCount K a % 2 = 1 := by
    induction oddStepsCount K a with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ]; omega
  have h9_div : 9 ∣ 3 ^ oddStepsCount K a := by
    obtain ⟨d, hd⟩ : ∃ d, oddStepsCount K a = d + 2 := ⟨oddStepsCount K a - 2, by omega⟩
    rw [hd, Nat.pow_add]
    exact ⟨3 ^ d, by have h32 : (3 : Nat) ^ 2 = 9 := rfl; rw [h32, Nat.mul_comm]⟩
  obtain ⟨q9, hq9⟩ := h9_div
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_left_comm _ 2 k]
    omega
  · rw [hq9, Nat.mul_assoc]
    omega

/-- **теорема склейки водосборных бассейнов (`basin_transfer_by_adelic_shift`):**
    Если число $a$ сходится к единице за $K$ тактов ($T^K(a) = 1$), то для любого $m \in \mathbb{N}$
    сходимость числа $a + 2^K \cdot m$ сводится к сходимости меньшего редуцированного числа
    $1 + 3^{\text{oddStepsCount } K\ a} \cdot m$:
    $$\text{InOneBasin}\!\left(1 + 3^{\text{oddStepsCount } K\ a} \cdot m\right) \implies \text{InOneBasin}(a + 2^K \cdot m).$$ -/
theorem basin_transfer_by_adelic_shift (a K m : Nat) (ha : terrasIter K a = 1)
    (hred : InOneBasin (1 + 3 ^ oddStepsCount K a * m)) :
    InOneBasin (a + 2 ^ K * m) := by
  apply inOneBasin_of_terrasIter K (a + 2 ^ K * m)
  rw [adelic_transduction_law K a m, ha]
  exact hred

end CollatzRemake.p13__Graph10_MergeUltrametric
