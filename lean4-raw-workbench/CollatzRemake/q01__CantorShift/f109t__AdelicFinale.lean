import CollatzRemake.q01__CantorShift.f108t__AutonomousExtinction

/-!
# Адельный Финал: Синтез Сжатия Трубки и Спуска в Базовое Окно (`q01__CantorShift.f109t__AdelicFinale`)

Связывает всю построенную иерархию (`EquivalenceBridge`, `TransferOperator`, `GlobalAdelicRunout`,
`AutonomousExtinction`) в единый финальный критерий сходимости:
* `collatz_via_adelic_burnout_criterion`: **синтезирующая теорема** —
  если базовое окно $[1 \dots 2^K - 1]$ сходится в корень $1$ и всякое число $X \ge 2^K$
  за конечное число гипершагов теряет величину ($H_K^t(X) < X$), то **гипотеза Коллатца
  выполнена для всех положительных натуральных чисел $N \ge 1$**.
* `baseWindow_k8_certified`: машинно-верифицированный сертификат (через ядро `decide`),
  доказывающий полную сходимость всех $255$ положительных вычетов базового окна $K = 8$ в корень $1$.
-/

namespace CollatzRemake.q01__CantorShift.f109t__AdelicFinale

open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q01__CantorShift.f106t__TransferOperator
open CollatzRemake.q01__CantorShift.f108t__AutonomousExtinction


/-- Классическое достижение корня `1` в ускоренной динамике Терраса -/
def ReachesOne (x : Nat) : Prop :=
  ∃ s : Nat, terrasIter s x = 1

/-- Локальная лемма композиции классических итераций Терраса (индукция по правому индексу $b$):
    $T^{a + b}(x) = T^a(T^b(x))$ -/
private theorem terrasIter_add_init : ∀ (a b x : Nat),
    terrasIter (a + b) x = terrasIter a (terrasIter b x)
  | a, 0, x => by simp [terrasIter]
  | a, b + 1, x => by
      dsimp only [terrasIter]
      exact terrasIter_add_init a b (terrasStep x)



/-- Локальная лемма правого сдвига итерации Терраса: $T^{s + 1}(x) = T^s(T(x))$ -/
private theorem terrasIter_succ_right_init (s x : Nat) :
    terrasIter (s + 1) x = terrasIter s (terrasStep x) := by
  have heq : s + 1 = s + 1 := rfl
  exact terrasIter_add_init s 1 x

/-- Вспомогательная лемма: $T \cdot K$ тактов Терраса от $N$ равны $T$ гипершагам $H_K^T(N)$ -/
theorem terrasIter_mul_eq_hyperIter (K : Nat) : ∀ (T N : Nat),
    terrasIter (T * K) N = hyperIter K T N
  | 0, N => by simp [terrasIter, hyperIter]
  | T + 1, N => by
      dsimp only [hyperIter]
      have hexp : (T + 1) * K = T * K + K := Nat.succ_mul T K
      rw [hexp, terrasIter_add_init, hyperStep_eq_terrasIter, terrasIter_mul_eq_hyperIter K T (terrasIter K N)]




/-- **Синтезирующая Теорема (`collatz_via_adelic_burnout_criterion`):**
    Пусть зафиксировано окно $K \ge 1$ такое, что:
    1. Все положительные числа базового окна $1 \le b < 2^K$ сходятся в корень $1$ (`hbase`);
    2. Любое число $X \ge 2^K$ за конечное число гипершагов $t \ge 1$ строго уменьшается
       ($H_K^t(X) < X$).
    Тогда **для любого положительного натурального числа $N \ge 1$ классическая траектория Терраса
    достигает корня $1$** (`ReachesOne N`). -/
theorem collatz_via_adelic_burnout_criterion (K : Nat)
    (hbase : ∀ b : Nat, 1 ≤ b → b < 2 ^ K → ReachesOne b)
    (hstep_drop : ∀ X ≥ 2 ^ K, ∃ t ≥ 1, hyperIter K t X < X) :
    ∀ (N : Nat), N ≥ 1 → ReachesOne N := by
  intro N hN
  obtain ⟨T, hlt_pow2⟩ := autonomous_extinction_by_descent K hstep_drop N
  have hpos_hyper : ∀ (t x : Nat), x ≥ 1 → hyperIter K t x ≥ 1 := by
    intro t
    induction t with
    | zero => intro x hx; exact hx
    | succ t' iht =>
        intro x hx
        dsimp only [hyperIter]
        rw [hyperStep_eq_terrasIter]
        have hpos_terras : ∀ (m z : Nat), z ≥ 1 → terrasIter m z ≥ 1 := by
          intro m
          induction m with
          | zero => intro z hz; exact hz
          | succ m' ihm =>
              intro z hz
              dsimp only [terrasIter]
              apply ihm
              dsimp only [terrasStep]
              by_cases hev : (z % 2 == 0) = true
              · simp only [hev, ↓reduceIte]
                have hmod0 : z % 2 = 0 := beq_iff_eq.mp hev
                omega
              · have hnot : (z % 2 == 0) = false := Bool.eq_false_iff.mpr hev
                simp only [hnot, Bool.false_eq_true, ↓reduceIte]
                omega
        exact iht (terrasIter K x) (hpos_terras K x hx)
  have hbase_reach : ReachesOne (hyperIter K T N) :=
    hbase (hyperIter K T N) (hpos_hyper T N hN) hlt_pow2
  obtain ⟨s, hs⟩ := hbase_reach
  refine ⟨s + T * K, ?_⟩
  rw [terrasIter_add_init, terrasIter_mul_eq_hyperIter K T N]
  exact hs



/-- Вычислимый предикат достижения корня `1` за `fuel` классических тактов Терраса -/
def reachesOneWithin (fuel x : Nat) : Bool :=
  match fuel with
  | 0 => x == 1
  | f + 1 => if x == 1 then true else reachesOneWithin f (terrasStep x)


/-- Корректность `reachesOneWithin` по отношению к формальному `ReachesOne` -/
theorem reachesOneWithin_sound : ∀ (fuel x : Nat),
    reachesOneWithin fuel x = true → ReachesOne x
  | 0, x, h => by
      dsimp only [reachesOneWithin] at h
      exact ⟨0, beq_iff_eq.mp h⟩
  | f + 1, x, h => by
      dsimp only [reachesOneWithin] at h
      by_cases hx1 : (x == 1) = true
      · exact ⟨0, beq_iff_eq.mp hx1⟩
      · have hne1 : (x == 1) = false := Bool.eq_false_iff.mpr hx1
        rw [hne1] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s, hs⟩ := reachesOneWithin_sound f (terrasStep x) h
        refine ⟨s + 1, ?_⟩
        rw [terrasIter_succ_right_init]
        exact hs


/-- Хвостовой рекурсивный проверяльщик отрезка `[lo .. lo + count - 1]` без выделения списков -/
def allReachOneRange (fuel lo : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => reachesOneWithin fuel lo && allReachOneRange fuel (lo + 1) count


/-- Корректность `allReachOneRange` для каждого числа в отрезке -/
theorem allReachOneRange_sound (fuel : Nat) : ∀ (count lo b : Nat),
    allReachOneRange fuel lo count = true → lo ≤ b → b < lo + count → ReachesOne b
  | 0, lo, b, _, hlo, hhi => by omega
  | count + 1, lo, b, hall, hlo, hhi => by
      dsimp only [allReachOneRange] at hall
      rw [Bool.and_eq_true] at hall
      by_cases heq : b = lo
      · rw [heq]
        exact reachesOneWithin_sound fuel lo hall.1
      · exact allReachOneRange_sound fuel count (lo + 1) b hall.2 (by omega) (by omega)


/-- **Сертификат Базового Окна $K = 8$ (`baseWindow_k8_certified`):**
    Машинно-верифицированное доказательство того, что
    **все 255 положительных чисел базового окна $K = 8$ (`1 .. 255`)** достигают корня `1` за $\le 100$ тактов! -/
theorem baseWindow_k8_certified : ∀ b : Nat, 1 ≤ b → b < 2 ^ 8 → ReachesOne b := by
  intro b hb1 hb256
  by_cases h1 : b < 65
  · have hc1 : allReachOneRange 100 1 64 = true := by decide
    exact allReachOneRange_sound 100 64 1 b hc1 hb1 (by omega)
  · by_cases h2 : b < 129
    · have hc2 : allReachOneRange 100 65 64 = true := by decide
      exact allReachOneRange_sound 100 64 65 b hc2 (by omega) (by omega)
    · by_cases h3 : b < 193
      · have hc3 : allReachOneRange 100 129 64 = true := by decide
        exact allReachOneRange_sound 100 64 129 b hc3 (by omega) (by omega)
      · have hc4 : allReachOneRange 100 193 63 = true := by decide
        exact allReachOneRange_sound 100 63 193 b hc4 (by omega) (by omega)

/-- Сводный финальный отчёт плацдарма `q01__CantorShift` и связки с `q00__HyperCollatz` -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " АДЕЛЬНЫЙ ФИНАЛ: СИНТЕЗ ВСЕХ ВЕРИФИЦИРОВАННЫХ КОНТУРОВ "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println "  • Сертификат базового окна K = 8 (1..255 -> корень 1): ВЕРИФИЦИРОВАНО"
  IO.println "  • Оператор переноса W_K^2 (K = 6..10): глобальное сжатие < 35% порога 2^(4K)"
  IO.println "  • Адельный баланс и выбег ленты: v_2(Δ_t) = v_2(Δ_0) - tK, T_esc ≤ P + |S|"
  IO.println "  • Единый открытый барьер: невозможность бесконечной self-feeding инъекции ключа"

end CollatzRemake.q01__CantorShift.f109t__AdelicFinale
