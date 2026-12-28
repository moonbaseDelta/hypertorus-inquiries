import CollatzRemake.p13__Graph10_MergeUltrametric.f051t__BasinConnectivity

/-!
# Верифицированный Аделический Редуктор Сходимости (`p13__Graph10_MergeUltrametric.f052t__AdelicReducer`)

Использует фундаментальный закон аделической трансдукции для аналитического «схлопывания»
гигантских чисел ($N \sim 2^{128} \dots 2^{256}$) за несколько оконных прыжков:
* `adelicWindowStep K N`: один аналитический прыжок через окно ширины $K$ бит:
  $$N \longmapsto T^K(N \bmod 2^K) + 3^{\text{oddStepsCount } K\ (N \bmod 2^K)} \cdot \lfloor N / 2^K \rfloor.$$
* `adelicWindowStep_eq_terrasIter`: формальное доказательство того, что
  `adelicWindowStep K N = terrasIter K N` для всех $K, N \in \mathbb{N}$.
* `adelicWindowStep_sound`: теорема сохранения бассейна (`InOneBasin (adelicWindowStep K N) → InOneBasin N`).
* `runAdelicReducer`: итеративный редуктор, чередующий оконные прыжки $K$ бит и локальное
  дожатие `terrasStep`, с полной теоремой корректности `runAdelicReducer_sound`.
-/

namespace CollatzRemake.p13__Graph10_MergeUltrametric

open CollatzRemake.p12__Graph9_twoAdicConjugacy

/-- Один аналитический прыжок редуктора по $K$-битному окну:
    вычисляет образ $T^K(N)$ без пошаговой трассировки самого $N$, разлагая
    $N = (N \bmod 2^K) + 2^K \cdot (N / 2^K)$. -/
def adelicWindowStep (K N : Nat) : Nat :=
  let mod2 := 2 ^ K
  let a := N % mod2
  let m := N / mod2
  terrasIter K a + 3 ^ (oddStepsCount K a) * m

/-- **Тождество оконного прыжка (`adelicWindowStep_eq_terrasIter`):**
    Для любых $K, N \in \mathbb{N}$ аналитический оконный прыжок `adelicWindowStep K N`
    строго равен $K$-кратной итерации Терраса $T^K(N)$. -/
theorem adelicWindowStep_eq_terrasIter (K N : Nat) :
    adelicWindowStep K N = terrasIter K N := by
  unfold adelicWindowStep
  have hdecomp : N % 2 ^ K + 2 ^ K * (N / 2 ^ K) = N := Nat.mod_add_div N (2 ^ K)
  have htrans := adelic_transduction_law K (N % 2 ^ K) (N / 2 ^ K)
  rw [hdecomp] at htrans
  exact htrans.symm

/-- **Теорема корректности одного шага редуктора (`adelicWindowStep_sound`):**
    Если результат оконного прыжка `adelicWindowStep K N` сходится к `1`,
    то и исходное число $N$ гарантированно сходится к `1` (`InOneBasin N`). -/
theorem adelicWindowStep_sound (K N : Nat)
    (h : InOneBasin (adelicWindowStep K N)) : InOneBasin N := by
  rw [adelicWindowStep_eq_terrasIter K N] at h
  exact inOneBasin_of_terrasIter K N h

/-- Адаптивный шаг редуктора: если $N \ge 2^K$, делает аналитический оконный прыжок
    `adelicWindowStep K N`; если $N < 2^K$ и $N > 1$, делает локальный шаг `terrasStep N`. -/
def adaptiveReducerStep (K N : Nat) : Nat :=
  if N ≤ 1 then 1
  else if N ≥ 2 ^ K then adelicWindowStep K N
  else terrasStep N

/-- Корректность адаптивного шага редуктора (`adaptiveReducerStep_sound`) -/
theorem adaptiveReducerStep_sound (K N : Nat) (hpos : N ≥ 1)
    (h : InOneBasin (adaptiveReducerStep K N)) : InOneBasin N := by
  unfold adaptiveReducerStep at h
  by_cases hle1 : N ≤ 1
  · have hn1 : N = 1 := by omega
    subst hn1
    exact one_in_basin
  · simp only [hle1, ↓reduceIte] at h
    by_cases hge : N ≥ 2 ^ K
    · simp only [hge, ↓reduceIte] at h
      exact adelicWindowStep_sound K N h
    · simp only [hge, ↓reduceIte] at h
      have h1 : terrasStep N = terrasIter 1 N := rfl
      rw [h1] at h
      exact inOneBasin_of_terrasIter 1 N h

/-- Итеративный запуск редуктора на `steps` аналитических шагов -/
def runAdelicReducer : Nat → Nat → Nat → Nat
  | 0, _, N => N
  | steps + 1, K, N => runAdelicReducer steps K (adaptiveReducerStep K N)

/-- **теорема корректности итеративного редуктора (`runAdelicReducer_sound`):**
    Если для любого $N \ge 1$ редуктор за `steps` шагов привёл $N$ к единице
    (`runAdelicReducer steps K N = 1`), то $N$ формально принадлежит водосборному
    бассейну корня (`InOneBasin N`). -/
theorem runAdelicReducer_sound : ∀ (steps K N : Nat),
    N ≥ 1 → runAdelicReducer steps K N = 1 → InOneBasin N
  | 0, _, N, _, h => by
      simp only [runAdelicReducer] at h
      exact ⟨0, h⟩
  | steps + 1, K, N, hpos, h => by
      simp only [runAdelicReducer] at h
      have hnext_pos : adaptiveReducerStep K N ≥ 1 := by
        unfold adaptiveReducerStep
        by_cases hle1 : N ≤ 1
        · simp [hle1]
        · simp only [hle1, ↓reduceIte]
          by_cases hge : N ≥ 2 ^ K
          · simp only [hge, ↓reduceIte]
            rw [adelicWindowStep_eq_terrasIter]
            clear h hge hle1
            induction K generalizing N with
            | zero => exact hpos
            | succ k ih =>
                simp only [terrasIter]
                apply ih
                unfold terrasStep
                by_cases hev : N % 2 = 0
                · simp [hev]; omega
                · have hodd : (N % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
                  simp [hodd]; omega
          · simp only [hge, ↓reduceIte]
            unfold terrasStep
            by_cases hev : N % 2 = 0
            · simp [hev]; omega
            · have hodd : (N % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
              simp [hodd]; omega
      exact adaptiveReducerStep_sound K N hpos (runAdelicReducer_sound steps K _ hnext_pos h)

end CollatzRemake.p13__Graph10_MergeUltrametric
