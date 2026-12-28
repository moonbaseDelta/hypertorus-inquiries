import CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge

/-!
# Теорема 2-адического Выгорания Верхнего Этажа и `BigInt`-лаборатория (`q00__HyperCollatz.f079t__TopLevelBurnout`)

Формально доказывает конечность порядка пикового резонанса $\bar{1} \to \bar{1}$ ($y = 2^K - 1$)
в Гиперколлатце $\mathcal{H}_K$ (аналог Малой теоремы Ферма о конечном ресурсе цикла):
* `terrasIter_pow2_mul_sub_one`: $T^K(2^K \cdot m - 1) = 3^K \cdot m - 1$ для любых $K \ge 0, m \ge 1$.
* `hyperStep_top_level_exact`: точная формула гипершага на верхнем этаже $E_K$.
* `top_level_iter_exact`: после $r$ гипершагов $H_K^r(2^{rK} \cdot q - 1) = 3^{rK} \cdot q - 1$.
* `top_level_burnout_guaranteed`: если $q \ge 1$ нечётно и $K \ge 1$, то после $r$ гипершагов
  остаток $H_K^r(N) \bmod 2^K$ строго меньше $2^K - 1$ — петля $E_K \to E_K$ гарантированно рвётся!
* `runBigIntBurnoutLab`: реальный прогон сверхбольших `BigInt`-чисел (512, 1024 и 2048 бит)
  в Гиперколлатце $\mathcal{H}_{64}$ (1 прыжок = 64 такта Терраса).
-/

namespace CollatzRemake.q00__HyperCollatz.f079t__TopLevelBurnout

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.p12__Graph9_twoAdicConjugacy

/-- Шаг Терраса для нечётного числа вида $2 \cdot m - 1$ ($m \ge 1$) равен $3 \cdot m - 1$ -/
theorem terrasStep_two_mul_sub_one (m : Nat) (hm : m ≥ 1) :
    terrasStep (2 * m - 1) = 3 * m - 1 := by
  dsimp only [terrasStep]
  have hev : ((2 * m - 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  rw [hev]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- **Теорема 1 (Точная формула $K$ тактов на пиковом этаже $y = 2^K - 1$):**
    Для любых $K \ge 0$ и $m \ge 1$ выполняется
    $$T^K(2^K \cdot m - 1) = 3^K \cdot m - 1.$$ -/
theorem terrasIter_pow2_mul_sub_one : ∀ (K m : Nat) (_ : m ≥ 1),
    terrasIter K (2 ^ K * m - 1) = 3 ^ K * m - 1
  | 0, m, _ => by simp [terrasIter]
  | K + 1, m, hm => by
      have hp2 : 2 ^ (K + 1) * m - 1 = 2 * (2 ^ K * m) - 1 := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ K) 2, Nat.mul_assoc]
      have hpos : 2 ^ K * m ≥ 1 := Nat.mul_pos (Nat.pow_pos (by decide)) hm
      rw [hp2]
      simp only [terrasIter]
      rw [terrasStep_two_mul_sub_one (2 ^ K * m) hpos]
      have h3 : 3 * (2 ^ K * m) - 1 = 2 ^ K * (3 * m) - 1 := by
        rw [Nat.mul_left_comm 3 (2 ^ K) m]
      rw [h3, terrasIter_pow2_mul_sub_one K (3 * m) (by omega),
          Nat.pow_succ, Nat.mul_comm (3 ^ K) 3, Nat.mul_assoc,
          Nat.mul_left_comm 3 (3 ^ K) m]

/-- **Теорема 2 (Гипершаг на верхнем уровне $E_K$):**
    Для любого $m \ge 1$ выполняется $H_K(2^K \cdot m - 1) = 3^K \cdot m - 1$. -/
theorem hyperStep_top_level_exact (K m : Nat) (hm : m ≥ 1) :
    hyperStep K (2 ^ K * m - 1) = 3 ^ K * m - 1 := by
  rw [hyperStep_eq_terrasIter K (2 ^ K * m - 1)]
  exact terrasIter_pow2_mul_sub_one K m hm

/-- **Теорема 3 (Итерированный гипершаг на верхнем уровне $E_K$):**
    Если число имеет $r \cdot K$ младших единичных бит ($N = 2^{rK} \cdot q - 1$),
    то после $r$ гипершагов оно переходит в $3^{rK} \cdot q - 1$. -/
theorem hyperIter_top_level_exact : ∀ (K r q : Nat) (_ : q ≥ 1),
    hyperIter K r (2 ^ (r * K) * q - 1) = 3 ^ (r * K) * q - 1
  | _, 0, q, _ => by simp [hyperIter]
  | K, r + 1, q, hq => by
      have hadd : (r + 1) * K = r * K + K := Nat.succ_mul r K
      have hp2 : 2 ^ (r * K + K) * q - 1 = 2 ^ K * (2 ^ (r * K) * q) - 1 := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ (r * K)) (2 ^ K), Nat.mul_assoc]
      have hpos : 2 ^ (r * K) * q ≥ 1 := Nat.mul_pos (Nat.pow_pos (by decide)) hq
      simp only [hyperIter]
      rw [hadd, hp2, hyperStep_top_level_exact K (2 ^ (r * K) * q) hpos]
      have hlin : 3 ^ K * (2 ^ (r * K) * q) - 1 = 2 ^ (r * K) * (3 ^ K * q) - 1 := by
        rw [Nat.mul_left_comm (3 ^ K) (2 ^ (r * K)) q]
      have h3q : 3 ^ K * q ≥ 1 := Nat.mul_pos (Nat.pow_pos (by decide)) hq
      rw [hlin, hyperIter_top_level_exact K r (3 ^ K * q) h3q,
          Nat.pow_add, Nat.mul_comm (3 ^ (r * K)) (3 ^ K), Nat.mul_assoc,
          Nat.mul_left_comm (3 ^ K) (3 ^ (r * K)) q]

/-- **Теорема 4 (Закон 2-адического выгорания верхнего этажа `top_level_burnout_guaranteed`):**
    Пусть $K \ge 1$ и $N = 2^{rK} \cdot q - 1$, где $q \ge 1$ — нечётное число.
    Тогда после $r$ гипершагов остаток $H_K^r(N) \bmod 2^K$ строго меньше $2^K - 1$:
    запас младших единичных бит исчерпан, и траектория **неизбежно покидает пиковый этаж $E_K$**! -/
theorem top_level_burnout_guaranteed (K r q : Nat) (hK : K ≥ 1) (hq_pos : q ≥ 1) (hq_odd : q % 2 = 1) :
    (hyperIter K r (2 ^ (r * K) * q - 1)) % (2 ^ K) < 2 ^ K - 1 := by
  rw [hyperIter_top_level_exact K r q hq_pos]
  have h3_odd : (3 ^ (r * K)) % 2 = 1 := by
    induction (r * K) with
    | zero => decide
    | succ n ihn =>
        rw [Nat.pow_succ, Nat.mul_mod, ihn]
  have hprod_odd : (3 ^ (r * K) * q) % 2 = 1 := by
    rw [Nat.mul_mod, h3_odd, hq_odd]
  have hprod_pos : 3 ^ (r * K) * q ≥ 1 := Nat.mul_pos (Nat.pow_pos (by decide)) hq_pos
  have heven : (3 ^ (r * K) * q - 1) % 2 = 0 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hpow2 : 2 ^ K = 2 * 2 ^ k := by rw [hk, Nat.pow_succ, Nat.mul_comm]
  have h2k_pos : 2 ^ k ≥ 1 := Nat.pow_pos (by decide)
  have htop_odd : (2 ^ K - 1) % 2 = 1 := by rw [hpow2]; omega
  have hne : (3 ^ (r * K) * q - 1) % (2 ^ K) ≠ 2 ^ K - 1 := by
    intro heq
    have hmod2 : ((3 ^ (r * K) * q - 1) % (2 ^ K)) % 2 = (2 ^ K - 1) % 2 :=
      congrArg (· % 2) heq
    have hdvd : 2 ∣ 2 ^ K := ⟨2 ^ k, hpow2⟩
    rw [Nat.mod_mod_of_dvd _ hdvd, heven, htop_odd] at hmod2
    omega
  have hlt : (3 ^ (r * K) * q - 1) % (2 ^ K) < 2 ^ K := Nat.mod_lt _ (by omega)
  omega

-- /-- Считает битовую длину произвольного `BigInt` (`Nat`) -/
-- private def bigBitLen (n : Nat) : Nat :=
--   let rec go (x acc fuel : Nat) : Nat :=
--     match fuel with
--     | 0 => acc
--     | f + 1 => if x == 0 then acc else go (x / 2) (acc + 1) f
--   go n 0 10000
  /-- Считает точную битовую длину произвольного `BigInt` (`Nat`) до 6.4 млн бит -/
private def bigBitLen (n : Nat) : Nat :=
  let rec go64 (x acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if x == 0 then acc
        else if x ≥ (2 ^ 64) then go64 (x / (2 ^ 64)) (acc + 64) f
        else go64 (x / 2) (acc + 1) f
  go64 n 0 100000

/-- Быстрый трекинг сверхбольших `BigInt`-чисел в Гиперколлатце $\mathcal{H}_{64}$ (1 прыжок = 64 такта Терраса) -/
def traceBigIntHyper64 (label : String) (startN : Nat) (maxJumps : Nat := 120) : IO Unit := do
  let K := 64
  let mod2 := 2 ^ K
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" BIGINT-ТРЕКИНГ В ГИПЕРКОЛЛАТЦЕ H_64: {label}"
  IO.println s!" Стартовая длина: {bigBitLen startN} бит (1 прыжок = 64 тактов Терраса)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  let rec go (rem jump cur peakBits burnoutJump sinkJumps : Nat) : IO Unit := do
    match rem with
    | 0 =>
        IO.println s!"  [Лимит {jump} прыжков] текущая длина = {bigBitLen cur} бит | пик = {peakBits} бит"
    | f + 1 =>
        let bits := bigBitLen cur
        let newPeak := if bits > peakBits then bits else peakBits
        if cur ≤ mod2 then
          IO.println s!"  [ФИНИШ на прыжке #{jump} (= {jump * K} тактов Терраса!)]"
          IO.println s!"    • Итоговое значение   : {cur} ≤ 2^64"
          IO.println s!"    • Пиковая высота      : {newPeak} бит"
          IO.println s!"    • Прыжок срыва с E_64 : #{burnoutJump} | Прыжков в Стоке (сжатие): {sinkJumps}"
        else
          let y := cur % mod2
          let (_, s) := evalWindow K y
          let isTop := y == mod2 - 1
          let isSink := (2 ^ K : Nat) > (3 ^ s : Nat)
          let newBurnout := if burnoutJump == 0 && !isTop then jump else burnoutJump
          let newSink := if isSink then sinkJumps + 1 else sinkJumps
          let nxt := hyperStep K cur
          -- Печатаем ключевые контрольные точки: первые 3 прыжка, момент срыва с E_64 и каждые 15 прыжков
          if jump < 3 || (burnoutJump == 0 && !isTop) || jump % 15 == 0 then
            let tag := if isTop then "ПИК E_64" else if isSink then s!"СТОК (s={s})" else s!"Уровень E_{s}"
            IO.println s!"  [Прыжок #{if jump < 10 then s!"0{jump}" else s!"{jump}"}] {bits} бит | {tag} ──▶ {bigBitLen nxt} бит"
          go f (jump + 1) nxt newPeak newBurnout newSink
  go maxJumps 0 startN (bigBitLen startN) 0 0

/-- Запуск `BigInt`-лаборатории на числах 512, 1024 и 2048 бит! -/
def runBigIntBurnoutLab : IO Unit := do
  -- 1. 512-битный максимальный резонанс: 2^512 - 1 (ровно 8 прыжков на пике E_64!)
  traceBigIntHyper64 "N1 = 2^512 - 1 (512 бит, 8 × 64 единиц)" (2 ^ 512 - 1) 120
  -- 2. 1024-битный резонанс со старшим багажом: 2^1024 * 1987 - 1 (16 × 64 единиц)
  traceBigIntHyper64 "N2 = 2^1024 * 1987 - 1 (1035 бит, 16 × 64 единиц)" (2 ^ 1024 * 1987 - 1) 200
  -- 3. 2048-битный гигант: 2^2048 - 1 (32 × 64 единиц, > 130 000 обычных шагов Терраса!)
  traceBigIntHyper64 "N3 = 2^2048 - 1 (2048 бит, 32 × 64 единиц)" (2 ^ 19048 - 1) 3350

def run : IO Unit := do
  runBigIntBurnoutLab

end CollatzRemake.q00__HyperCollatz.f079t__TopLevelBurnout
