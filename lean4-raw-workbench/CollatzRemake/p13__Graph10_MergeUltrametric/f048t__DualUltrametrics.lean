import CollatzRemake.p13__Graph10_MergeUltrametric.f047t__Bridges
import CollatzRemake.p12__Graph9_twoAdicConjugacy.f042t__Bijection

/-!
# Двойственность ультраметрик: 2-адическая защита сжимающих мостов (`p13__Graph10_MergeUltrametric.f048t__DualUltrametrics`)

Соединяет **2-адическую ультраметрику** ($a \equiv b \pmod{2^K}$, `Graph9`)
с **древесной ультраметрикой слияния** ($\text{lcaDepth}(W(a), W(b))$, `Graph10`):
* `terrasIter_mod_pow2`: многошаговая 2-адическая непрерывность итераций Терраса —
  если $a \equiv b \pmod{2^{m+s}}$, то $T^s(a) \equiv T^s(b) \pmod{2^m}$.
* `dual_ultrametric_prefix_protection`: если $a \equiv b \pmod{2^K}$, то их $K$-битные
  2-адические адреса спуска совпадают ($Q_K(a) = Q_K(b)$), а образы через $K$ тактов
  $T^K(a)$ и $T^K(b)$ имеют одинаковую чётность при $a \equiv b \pmod{2^{K+1}}$.
* `cascade_bridge_BB_2adic_stability`: **Теорема 2-адической стабильности сжимающего моста `[B, B]`** —
  любое возмущение входа $y \mapsto y + 4m$ сохраняет 2-битный адрес спуска $Q_2(y + 4m) = Q_2(y)$
  и переводит $y + 4m$ в $T^2(y) + 9m$ (синхронный сдвиг в обоих ультраметрических пространствах).
-/

namespace CollatzRemake.p13__Graph10_MergeUltrametric

open CollatzRemake.p12__Graph9_twoAdicConjugacy

/-- **Теорема многошаговой 2-адической непрерывности (`terrasIter_mod_pow2`):**
    Если $a \equiv b \pmod{2^{m+s}}$, то после $s$ шагов Терраса выполняется
    $T^s(a) \equiv T^s(b) \pmod{2^m}$. -/
theorem terrasIter_mod_pow2 : ∀ (s m a b : Nat),
    a % 2 ^ (m + s) = b % 2 ^ (m + s) → terrasIter s a % 2 ^ m = terrasIter s b % 2 ^ m
  | 0, m, a, b, h => by simpa [terrasIter] using h
  | s + 1, m, a, b, h => by
      simp only [terrasIter]
      have hassoc : m + (s + 1) = (m + s) + 1 := Nat.add_assoc m s 1
      rw [hassoc] at h
      have h1 : terrasStep a % 2 ^ (m + s) = terrasStep b % 2 ^ (m + s) :=
        terrasStep_mod_pow2 (m + s) a b h
      exact terrasIter_mod_pow2 s m (terrasStep a) (terrasStep b) h1

/-- **Теорема двойственной 2-адической защиты префикса спуска (`dual_ultrametric_prefix_protection`):**
    Если $a \equiv b \pmod{2^{K+1}}$, то:
    1) первые $K+1$ шагов спуска имеют тождественную битовую последовательность ($Q_{K+1}(a) = Q_{K+1}(b)$);
    2) после $K$ шагов Терраса состояния $T^K(a)$ и $T^K(b)$ сохраняют одинаковую чётность
       ($T^K(a) \bmod 2 = T^K(b) \bmod 2$). -/
theorem dual_ultrametric_prefix_protection (K a b : Nat)
    (h : a % 2 ^ (K + 1) = b % 2 ^ (K + 1)) :
    parityAddress (K + 1) a = parityAddress (K + 1) b ∧
    terrasIter K a % 2 = terrasIter K b % 2 := by
  refine ⟨parityAddress_congr (K + 1) a b h, ?_⟩
  have h1 : K + 1 = 1 + K := Nat.add_comm K 1
  rw [h1] at h
  have hmod2 : terrasIter K a % 2 ^ 1 = terrasIter K b % 2 ^ 1 :=
    terrasIter_mod_pow2 K 1 a b h
  simpa using hmod2

/-- **Теорема 2-адической стабильности сжимающего моста `[B, B]` (`cascade_bridge_BB_2adic_stability`):**
    Если $y$ входит в сжимающий мост `[B, B]` (т.е. $y \bmod 4 = 3$, так что два шага Терраса
    дают $y \mapsto \frac{3y+1}{2} \mapsto \frac{9y+5}{4}$), то для ЛЮБОГО $m \in \mathbb{N}$
    число $y' = y + 4m$ проходит по ТОМУ ЖЕ самому 2-шаговому мосту `[B, B]` с идентичным
    2-битным адресом $Q_2(y + 4m) = Q_2(y)$ и попадает в $T^2(y + 4m) = T^2(y) + 9m$. -/
theorem cascade_bridge_BB_2adic_stability (y m : Nat) (hmod4 : y % 4 = 3) :
    parityAddress 2 (y + 4 * m) = parityAddress 2 y ∧
    terrasIter 2 (y + 4 * m) = terrasIter 2 y + 9 * m := by
  have hcongr : (y + 4 * m) % 2 ^ 2 = y % 2 ^ 2 := by
    have h4 : (2 : Nat) ^ 2 = 4 := rfl
    rw [h4]
    omega
  refine ⟨parityAddress_congr 2 (y + 4 * m) y hcongr, ?_⟩
  simp only [terrasIter, terrasStep]
  have hy_odd : (y % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have hym_odd : ((y + 4 * m) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  simp only [hy_odd, hym_odd, Bool.false_eq_true, ↓reduceIte]
  have hy1_odd : (((3 * y + 1) / 2) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have hym1_odd : (((3 * (y + 4 * m) + 1) / 2) % 2 == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp only [hy1_odd, hym1_odd, Bool.false_eq_true, ↓reduceIte]
  omega

end CollatzRemake.p13__Graph10_MergeUltrametric
