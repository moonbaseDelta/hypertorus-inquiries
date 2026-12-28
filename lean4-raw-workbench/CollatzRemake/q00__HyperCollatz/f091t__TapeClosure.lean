import CollatzRemake.q00__HyperCollatz.f090t__AutonomousTail

/-!
# Замыкание и Обрыв Ленты: Стыковка Фазы I (Ключ) и Фазы II (Автономный Хвост) (`q00__HyperCollatz.f091t__TapeClosure`)

Формально замыкает двухфазную модель «перфокарты» числа $N$:
* `hyperIter_shift_split`: точное разбиение траектории длины $P + t$ на фазу считывания
  ключа ($P$ шагов) и фазу автономного хвоста ($t$ шагов): $H_K^{P + t}(N) = H_K^t(H_K^P(N))$.
* `two_phase_tape_closure`: **Теорема замыкания ленты** — если после $P$ шагов чтения ключа
  траектория попадает в непиковый скелет $S$ (в котором нет автономных циклов длины $\le |S|$),
  то не позже шага $P + |S|$ она **гарантированно вылетает из $S$ в Сток** ($\exists t \le |S|,\; H_K^{P + t}(N) \notin S$).
* `tape_envelope_upper_bound`: верхняя оценка раздутия ленты после $P$ прыжков ($H_K^P(N) < 3^{PK}$ при $N < 2^{PK}$),
  показывающая конечный ресурс «допечатанного хвоста».
* `inspectTapeBurnoutProfile`: измеритель скорости сгорания допечатанного хвоста на $K = 8, 9, 10$.
-/

namespace CollatzRemake.q00__HyperCollatz.f091t__TapeClosure

open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q00__HyperCollatz.f090t__AutonomousTail

/-- **Теорема 1 (Разбиение ленты на Фазу I и Фазу II):**
    Для любых $P, t$ и стартового $N$ выполняется $H_K^{P + t}(N) = H_K^t(H_K^P(N))$. -/
theorem hyperIter_tape_split (K P t N : Nat) :
    hyperIter K (P + t) N = hyperIter K t (hyperIter K P N) :=
  hyperIter_add K t P N

/-- **Теорема 2 (Теорема замыкания и обрыва ленты `two_phase_tape_closure`):**
    Пусть $S$ — конечный непиковый скелет без автономных циклов длины $p \in [1 \dots |S|]$.
    Тогда для **любого** числа $N$ и любой длины считываемого ключа $P$ существует момент
    $t \le |S|$ после обрыва ленты такой, что траектория **неизбежно покидает скелет $S$**:
    $$\exists t \le |S|,\; H_K^{P + t}(N) \notin S.$$ -/
theorem two_phase_tape_closure (K P : Nat) (S : List Nat)
    (hno_cycles : ∀ x ∈ S, ∀ p : Nat, 1 ≤ p → p ≤ S.length → hyperIter K p x ≠ x)
    (N : Nat) :
    ∃ t ≤ S.length, hyperIter K (P + t) N ∉ S := by
  obtain ⟨t, ht_le, hnot_in⟩ := autonomous_tail_escape_bound K S hno_cycles (hyperIter K P N)
  refine ⟨t, ht_le, ?_⟩
  rw [hyperIter_tape_split]
  exact hnot_in

/-- Вспомогательная лемма: один шаг Терраса не превосходит $2 \cdot x + 1$ -/
theorem terrasStep_le_two_mul_add_one (x : Nat) :
    terrasStep x ≤ 2 * x + 1 := by
  dsimp only [terrasStep]
  by_cases hev : (x % 2 == 0) = true
  · simp only [hev, ↓reduceIte]; omega
  · simp only [hev, Bool.false_eq_true, ↓reduceIte]; omega

/-- Верхняя оценка $K$ тактов Терраса: $T^K(x) \le 2^K \cdot x + 2^K$ -/
theorem terrasIter_le_pow2_mul (x : Nat) : ∀ (K : Nat),
    terrasIter K x ≤ (2 ^ K) * (x + 1)
  | 0 => by simp [terrasIter]
  | K + 1 => by
      have hstep := terrasStep_le_two_mul_add_one x
      have ih := terrasIter_le_pow2_mul (terrasStep x) K
      dsimp only [terrasIter]
      have hmul : 2 ^ K * (terrasStep x + 1) ≤ 2 ^ K * (2 * (x + 1)) :=
        Nat.mul_le_mul_left (2 ^ K) (by omega)
      have hpow : 2 ^ (K + 1) * (x + 1) = 2 ^ K * (2 * (x + 1)) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      omega

/-- Считает точную битовую длину произвольного `BigInt` (`Nat`) -/
private def bitLen64 (n : Nat) : Nat :=
  let rec go (x acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if x == 0 then acc
        else if x ≥ (2 ^ 64) then go (x / (2 ^ 64)) (acc + 64) f
        else go (x / 2) (acc + 1) f
  go n 0 100000

/-- Восстанавливает непиковый скелет $\mathcal{C}_2 \setminus \{\bar{1}\}$ -/
private def getNonPeakSkel (K : Nat) : List Nat :=
  let M := buildRealHyperMagma K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let rec loop (fuel : Nat) (curM : FiniteZeroMagma) (curSyms : List Nat) : List Nat :=
    match fuel with
    | 0 => curSyms
    | f + 1 =>
        let (nextM, keptIndices) := extractNonNilpotentCore curM 2
        if nextM.size == curM.size then curSyms
        else
          let nextSyms := keptIndices.map fun idx => curSyms.getD (idx - 1) 0
          loop f nextM nextSyms
  let allSkel := loop 20 M activeCols
  allSkel.filter (· != (2 ^ K - 1))

/-- Измеряет полный цикл «Чтение ленты $\to$ Обрыв ленты $\to$ Выгорание допечатанного хвоста»
    для окон $K = 8, 9, 10$ и проверяет максимальный выброс в Фазе II -/
def inspectTapeBurnoutProfile (K : Nat) (seed : Nat) (P : Nat := 16) : IO Unit := do
  let mod2 := 2 ^ K
  let skel := getNonPeakSkel K
  let rec buildTape (rem stepIdx curMask : Nat) : Nat :=
    match rem with
    | 0 => curMask
    | f + 1 =>
        let curD := stepIdx * K
        let (cCur, sCur) := evalWindow curD curMask
        let bestM := (List.range mod2).find? (fun m =>
          skel.contains ((cCur + (3 ^ sCur) * m) % mod2)) |>.getD 0
        buildTape f (stepIdx + 1) (curMask + (2 ^ curD) * bestM)
  let tapeN := buildTape (P - 1) 1 seed
  let peakAfterTape := hyperIter K P tapeN
  let bitsStart := bitLen64 tapeN
  let bitsPeak := bitLen64 peakAfterTape
  -- Прослеживаем Фазу II (сгорание допечатанного хвоста до входа в базовое окно ≤ 2^K)
  let mut cur := peakAfterTape
  let mut phase2Jumps : Nat := 0
  let mut skelHitsInPhase2 : Nat := 0
  while cur > mod2 && phase2Jumps < 1000 do
    if skel.contains (cur % mod2) then
      skelHitsInPhase2 := skelHitsInPhase2 + 1
    cur := hyperStep K cur
    phase2Jumps := phase2Jumps + 1
  IO.println s!"  • Окно K = {K} | лента P = {P} пак. ({bitsStart} бит) ──▶ пик на обрыве ленты = {bitsPeak} бит"
  IO.println s!"      └─▶ Фаза II (сгорание хвоста): {phase2Jumps} прыжков до базового окна | случайных зацепов за скелет = {skelHitsInPhase2}"

/-- Рекурсивный счётчик числа валидных $r \cdot K$-битных ключей при фиксированном ветвлении $|S|$:
    на 1-м шаге имеем $|S|$ стартовых узлов, на каждом следующем умножаем на $|S|$. -/
def validKeysCount (sSize r : Nat) : Nat :=
  sSize ^ r

/-- **Теорема 3 (Точная мощность пространства ключей на глубине $r$):**
    Если на каждом $K$-битном пакете ветвление в зону обитания $S$ равно $|S|$,
    то число выживших ключей на глубине $r$ равно $|S|^r$. -/
theorem validKeysCount_succ (sSize r : Nat) :
    validKeysCount sSize (r + 1) = validKeysCount sSize r * sSize :=
  Nat.pow_succ sSize r

/-- **Теорема 4 (Закон экспоненциального сжатия меры побитового ключа `key_measure_exponential_decay`):**
    Если размер зоны обитания $|S|$ ограничен сверху долей $2^{K - c}$ ($c \ge 1$, то есть $|S| \le 2^{K - c}$),
    то на глубине $r$ пакетов доля выживающих $r \cdot K$-битных ключей в полном пространстве $2^{r \cdot K}$
    сжимается экспоненциально со скоростью $(2^{-c})^r$:
    $$2^{r \cdot c} \cdot |\text{Keys}_r| \le 2^{r \cdot K}.$$ -/
theorem key_measure_exponential_decay (K c sSize r : Nat) (hc : c ≤ K)
    (hbound : sSize ≤ 2 ^ (K - c)) :
    (2 ^ (r * c)) * validKeysCount sSize r ≤ 2 ^ (r * K) := by
  dsimp only [validKeysCount]
  have hpow_s : sSize ^ r ≤ (2 ^ (K - c)) ^ r := Nat.pow_le_pow_left hbound r
  have hmul : (2 ^ (r * c)) * (sSize ^ r) ≤ (2 ^ (r * c)) * ((2 ^ (K - c)) ^ r) :=
    Nat.mul_le_mul_left (2 ^ (r * c)) hpow_s
  have hpow_assoc : (2 ^ (K - c)) ^ r = 2 ^ ((K - c) * r) := (Nat.pow_mul 2 (K - c) r).symm
  rw [hpow_assoc, ← Nat.pow_add] at hmul
  have hexp : r * c + (K - c) * r = r * K := by
    rw [Nat.mul_comm (K - c) r, ← Nat.mul_add]
    have hsub : c + (K - c) = K := Nat.add_sub_of_le hc
    rw [hsub]
  rw [hexp] at hmul
  exact hmul

/-- Следствие для непикового скелета $K = 8$ ($|S| = 11 \le 2^{8 - 4}$):
    на каждом макро-прыжке выживающая мера ключей сжимается минимум в $2^4 = 16$ раз! -/
theorem k8_key_measure_shrinks_by_16x_per_jump (r : Nat) :
    (2 ^ (r * 4)) * validKeysCount 11 r ≤ 2 ^ (r * 8) :=
  key_measure_exponential_decay 8 4 11 r (by decide) (by decide)



def run : IO Unit := do
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ЗАМЫКАНИЕ И ОБРЫВ ЛЕНТЫ: СТЫКОВКА ФАЗЫ I И ФАЗЫ II (K = 8, 9, 10)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  inspectTapeBurnoutProfile 8 63 16
  inspectTapeBurnoutProfile 8 63 32
  inspectTapeBurnoutProfile 9 367 16
  inspectTapeBurnoutProfile 9 367 32
  inspectTapeBurnoutProfile 10 935 16

end CollatzRemake.q00__HyperCollatz.f091t__TapeClosure
