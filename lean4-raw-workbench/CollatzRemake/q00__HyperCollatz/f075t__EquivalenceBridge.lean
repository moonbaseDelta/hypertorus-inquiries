import CollatzRemake.q00__HyperCollatz.f074t__BinomialLaw
import CollatzRemake.p13__Graph10_MergeUltrametric.f049t__AdelicTransduction

/-!
# Мост Эквивалентности Гиперколлатца $\mathcal{H}_K$ и Базовой Задачи Коллатца
(`CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge`)

Замыкает автономный модуль Гиперколлатца $\mathcal{H}_K$, доказывая три фундаментальных факта:
1. `hyperStep_eq_terrasIter`: **Тождественность $K$-шаговой динамике** —
   алгебраический гипершаг $H_K(N) = T^K(N \bmod 2^K) + 3^s \cdot \lfloor N / 2^K \rfloor$
   побитово совпадает с $K$-кратной итерацией стандартного отображения Терраса `terrasIter K N`.
2. `sink_hyperStep_strict_lt`: **Теорема строгого сжатия на Стоке** —
   если плитка числа $N$ попадает в Сток ($2^K > 3^s$) и $N$ превосходит порог сдвига
   $(2^K - 3^s) \cdot N > 2^K \cdot c$, то один гипершаг строго уменьшает число: $H_K(N) < N$.
3. `q00__HyperCollatz_reaches_base_implies_collatz`: **Теорема полной редукции сходимости** —
   если все числа в конечном базовом интервале $[1, B_0]$ сходятся к $1$, а любая орбита
   Гиперколлатца $\mathcal{H}_K$ за конечное число гипершагов падает в $[1, B_0]$,
   то гипотеза Коллатца справедлива для всех $N \ge 1$.
-/

namespace CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.p13__Graph10_MergeUltrametric

/-- Пошаговый сдвиг аккумулятора в `evalWindow.go` по первой координате не влияет на результат -/
private theorem evalWindow_go_fst_indep : ∀ (steps cur acc1 acc2 : Nat),
    (evalWindow.go steps cur acc1).1 = (evalWindow.go steps cur acc2).1
  | 0, _, _, _ => rfl
  | s + 1, cur, acc1, acc2 => by
      simp only [evalWindow.go]
      split
      · exact evalWindow_go_fst_indep s _ (acc1 + 1) (acc2 + 1)
      · exact evalWindow_go_fst_indep s _ acc1 acc2

private theorem terrasStep_terrasIter_comm : ∀ (b x : Nat),
    terrasStep (terrasIter b x) = terrasIter b (terrasStep x)
  | 0, x => rfl
  | b + 1, x => by
      simp only [terrasIter]
      exact terrasStep_terrasIter_comm b (terrasStep x)

private theorem terrasIter_add : ∀ (a b x : Nat),
    terrasIter (a + b) x = terrasIter a (terrasIter b x)
  | 0, b, x => by simp [terrasIter]
  | a + 1, b, x => by
      have ha : (a + 1) + b = (a + b) + 1 := by omega
      rw [ha]
      simp only [terrasIter]
      rw [terrasIter_add a b (terrasStep x), terrasStep_terrasIter_comm b x]



private theorem terrasIter_succ_right (s x : Nat) :
    terrasIter (s + 1) x = terrasIter s (terrasStep x) := by
  simp [terrasIter]

private theorem oddStepsCount_succ_right (s x : Nat) :
    oddStepsCount (s + 1) x = (x % 2) + oddStepsCount s (terrasStep x) := by
  simp [oddStepsCount]

private theorem evalWindow_go_snd_eq_oddStepsCount : ∀ (steps cur acc : Nat),
    (evalWindow.go steps cur acc).2 = acc + oddStepsCount steps cur
  | 0, cur, acc => by simp [evalWindow.go, oddStepsCount]
  | s + 1, cur, acc => by
      rw [oddStepsCount_succ_right]
      simp only [evalWindow.go]
      by_cases hx : cur % 2 = 1
      · have hcx : (cur % 2 == 1) = true := beq_iff_eq.mpr hx
        have hstep : terrasStep cur = (3 * cur + 1) / 2 := by simp [terrasStep, hx]
        simp only [hcx, ↓reduceIte, hstep]
        rw [hx, evalWindow_go_snd_eq_oddStepsCount s _ (acc + 1)]
        omega
      · have hc0 : cur % 2 = 0 := by omega
        have hcx : (cur % 2 == 1) = false := beq_eq_false_iff_ne.mpr hx
        have hstep : terrasStep cur = cur / 2 := by simp [terrasStep, hc0]
        simp only [hc0, hstep, Nat.zero_add]
        exact evalWindow_go_snd_eq_oddStepsCount s _ acc

private theorem evalWindow_go_fst_eq_terrasIter : ∀ (steps cur acc : Nat),
    (evalWindow.go steps cur acc).1 = terrasIter steps cur
  | 0, cur, _ => rfl
  | s + 1, cur, acc => by
      rw [terrasIter_succ_right]
      simp only [evalWindow.go]
      by_cases hx : cur % 2 = 1
      · have hcx : (cur % 2 == 1) = true := beq_iff_eq.mpr hx
        have hstep : terrasStep cur = (3 * cur + 1) / 2 := by simp [terrasStep, hx]
        simp only [hcx, ↓reduceIte, hstep]
        exact evalWindow_go_fst_eq_terrasIter s _ (acc + 1)
      · have hc0 : cur % 2 = 0 := by omega
        have hcx : (cur % 2 == 1) = false := beq_eq_false_iff_ne.mpr hx
        have hstep : terrasStep cur = cur / 2 := by simp [terrasStep, hc0]
        simp only [hcx, Bool.false_eq_true, ↓reduceIte, hstep]
        exact evalWindow_go_fst_eq_terrasIter s _ acc

/-- Связь `evalWindow` с `terrasIter` и `oddStepsCount` из Уровня 9/10 -/
theorem evalWindow_eq_terras_pair (K x : Nat) :
    evalWindow K x = (terrasIter K x, oddStepsCount K x) := by
  ext
  · exact evalWindow_go_fst_eq_terrasIter K x 0
  · dsimp only [evalWindow]
    rw [evalWindow_go_snd_eq_oddStepsCount K x 0]
    simp



-- /-- **Теорема 1: Побитовая тождественность Гипершага $K$-кратной итерации Терраса (`hyperStep_eq_terrasIter`):**
--     Для любых $K, N \in \mathbb{N}$ выполняется
--     $$H_K(N) = T^K(N).$$ -/
-- theorem hyperStep_eq_terrasIter (K N : Nat) :
--     hyperStep K N = terrasIter K N := by
--   dsimp only [hyperStep]
--   rw [evalWindow_eq_terras_pair K (N % 2 ^ K)]
--   dsimp only
--   have hdecomp : N % 2 ^ K + 2 ^ K * (N / 2 ^ K) = N := Nat.mod_add_div N (2 ^ K)
--   have hadelic := adelic_transduction_law K (N % 2 ^ K) (N / 2 ^ K)
--   rw [hdecomp] at hadelic
--   exact hadelic.symm

/-- **Теорема 1: Побитовая тождественность Гипершага $K$-кратной итерации Терраса (`hyperStep_eq_terrasIter`):**
    Для любых $K, N \in \mathbb{N}$ выполняется
    $$H_K(N) = T^K(N).$$ -/
theorem hyperStep_eq_terrasIter (K N : Nat) :
    hyperStep K N = terrasIter K N := by
  dsimp only [hyperStep]
  rw [evalWindow_eq_terras_pair K (N % 2 ^ K)]
  dsimp only
  have hdecomp : N % 2 ^ K + 2 ^ K * (N / 2 ^ K) = N := Nat.mod_add_div N (2 ^ K)
  have hadelic := adelic_transduction_law K (N % 2 ^ K) (N / 2 ^ K)
  rw [hdecomp] at hadelic
  exact hadelic.symm

/-- Итерированный гипершаг порядка $r$ (соответствует $r \cdot K$ обычным тактам Терраса) -/
def hyperIter (K : Nat) : Nat → Nat → Nat
  | 0, N => N
  | r + 1, N => hyperIter K r (hyperStep K N)

/-- Итерированный гипершаг равен $(r \cdot K)$-кратной итерации Терраса -/
theorem hyperIter_eq_terrasIter : ∀ (K r N : Nat),
    hyperIter K r N = terrasIter (r * K) N
  | _, 0, N => by simp [hyperIter, terrasIter]
  | K, r + 1, N => by
      simp only [hyperIter]
      rw [hyperIter_eq_terrasIter K r (hyperStep K N), hyperStep_eq_terrasIter K N]
      have hadd : (r + 1) * K = r * K + K := Nat.succ_mul r K
      rw [hadd]
      exact (terrasIter_add (r * K) K N).symm


/-- **Теорема 2: Строгое сжатие на Стоке (`sink_hyperStep_strict_lt`):**
    Если плитка числа $N$ попадает в Сток (`tileEnergy K N = .sink`, т.е. $2^K > 3^s$)
    и $N$ превышает пороговую константу сдвига $(2^K - 3^s) \cdot N > 2^K \cdot c$,
    то один гипершаг строго уменьшает число: $H_K(N) < N$. -/
theorem sink_hyperStep_strict_lt (K N : Nat)
    (hsink : tileEnergy K N = .sink)
    (habove : (2 ^ K - 3 ^ (evalWindow K (N % 2 ^ K)).2) * N > 2 ^ K * (evalWindow K (N % 2 ^ K)).1) :
    hyperStep K N < N := by
  dsimp only [tileEnergy] at hsink
  split at hsink
  · next hgt =>
      dsimp only [hyperStep]
      let P := 2 ^ K
      let y := N % P
      let m := N / P
      let c := (evalWindow K y).1
      let s := (evalWindow K y).2
      have hdecomp : P * m + y = N := Nat.div_add_mod N P
      have hmulP : P * (c + 3 ^ s * m) = P * c + 3 ^ s * (P * m) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm P (3 ^ s), Nat.mul_assoc]
      have hle_Pm : P * m ≤ N := by omega
      have hsub_mul : (P - 3 ^ s) * N + 3 ^ s * N = P * N := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
      have h1 : 3 ^ s * (P * m) ≤ 3 ^ s * N := Nat.mul_le_mul_left (3 ^ s) hle_Pm
      have habove' : (P - 3 ^ s) * N > P * c := habove
      have hlt_PN : P * (c + 3 ^ s * m) < P * N := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt_PN
  · cases hsink

/-- **Теорема 3: Полная редукция сходимости к Гиперколлатцу (`q00__HyperCollatz_reaches_base_implies_collatz`):**
    Если все числа $x \le B_0$ сходятся к $1$ в классической динамике Терраса,
    и для каждого числа $N$ существует число гипершагов $r$, за которое орбита
    Гиперколлатца $\mathcal{H}_K$ падает в $[0, B_0]$, то $N$ сходится к $1$ в классической задаче. -/
theorem q00__HyperCollatz_reaches_base_implies_collatz (K B0 N : Nat)
    (hbase : ∀ x ≤ B0, ∃ t : Nat, terrasIter t x = 1)
    (hreach : ∃ r : Nat, hyperIter K r N ≤ B0) :
    ∃ T : Nat, terrasIter T N = 1 := by
  obtain ⟨r, hr⟩ := hreach
  rw [hyperIter_eq_terrasIter K r N] at hr
  obtain ⟨t, ht⟩ := hbase (terrasIter (r * K) N) hr
  refine ⟨t + r * K, ?_⟩
  rw [terrasIter_add t (r * K) N, ht]

end CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
