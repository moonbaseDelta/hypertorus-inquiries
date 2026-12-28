import CollatzRemake.q01__CantorShift.f098t__AdelicBalance

/-!
# Адельная Плотность Выживания и Объём Трубки (`q01__CantorShift.f099t__AdelicTubeVolume`)

Соединяет 2-адическое сжатие меры канторовых цилиндров $(|S| / 2^K)^t$ с архимедовым
раздутием траектории $(3^{S_t} / 2^{tK})$ в единый **адельный объём трубки выживания**:
$$\mathcal{V}_t = \frac{|S|^t \cdot 3^{S_t}}{2^{2tK}}.$$
* `adelic_tube_contraction_law`: если $|S| \cdot 3^{s_{\max}} \le 2^{2K - c}$ ($c \ge 1$),
  то числитель адельного объёма сжимается относительно $2^{2tK}$ не медленнее, чем $(2^{-c})^t$:
  $$2^{t \cdot c} \cdot \big(|S|^t \cdot 3^{S_t}\big) \le 2^{2 t K}.$$
* `k8_adelic_tube_strict_contraction`: строгое доказательство того, что в окне $K = 8$
  ($|S| = 11$, $s_{\max} = 7$) адельная плотность выживания падает минимум в 2 раза на каждом шаге.
* `inspectAdelicDensitySpectrum`: вычисляет точный коэффициент сжатия адельной плотности
  по всем непиковым уровням $E_s$ для окон $K = 6 \dots 10$.
-/

namespace CollatzRemake.q01__CantorShift.f099t__AdelicTubeVolume

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q01__CantorShift.f097t__UltrametricDynamics

/-- **Теорема 1 (Закон экспоненциального сжатия адельного объёма трубки `adelic_tube_contraction_law`):**
    Пусть на траектории из $t$ макро-прыжков суммарное число подъёмов ограничено сверху:
    $S_t \le t \cdot s_{\max}$, и выполняется локальный критерий адельного сжатия:
    $$2^c \cdot (|S| \cdot 3^{s_{\max}}) \le 2^{2K}.$$
    Тогда на глубине $t$ адельный объём трубки строго сжимается как $(2^{-c})^t$:
    $$2^{t \cdot c} \cdot \big(|S|^t \cdot 3^{S_t}\big) \le 2^{2 \cdot t \cdot K}.$$ -/
theorem adelic_tube_contraction_law (K c sMax sSize t sumS : Nat)
    (hsum : sumS ≤ t * sMax)
    (hstep_bound : (2 ^ c) * (sSize * (3 ^ sMax)) ≤ 2 ^ (2 * K)) :
    (2 ^ (t * c)) * ((sSize ^ t) * (3 ^ sumS)) ≤ 2 ^ (2 * t * K) := by
  have hpow3 : 3 ^ sumS ≤ 3 ^ (t * sMax) := Nat.pow_le_pow_right (by decide) hsum
  have hmul1 : (sSize ^ t) * (3 ^ sumS) ≤ (sSize ^ t) * ((3 ^ sMax) ^ t) := by
    rw [← Nat.pow_mul, Nat.mul_comm sMax t]
    exact Nat.mul_le_mul_left (sSize ^ t) hpow3
  have hcomb_pow : (sSize ^ t) * ((3 ^ sMax) ^ t) = (sSize * (3 ^ sMax)) ^ t :=
    (Nat.mul_pow sSize (3 ^ sMax) t).symm
  rw [hcomb_pow] at hmul1
  have hmul2 : (2 ^ (t * c)) * ((sSize ^ t) * (3 ^ sumS)) ≤
      ((2 ^ c) ^ t) * ((sSize * (3 ^ sMax)) ^ t) := by
    rw [← Nat.pow_mul, Nat.mul_comm c t]
    exact Nat.mul_le_mul_left (2 ^ (t * c)) hmul1
  have hcomb2 : ((2 ^ c) ^ t) * ((sSize * (3 ^ sMax)) ^ t) =
      ((2 ^ c) * (sSize * (3 ^ sMax))) ^ t :=
    (Nat.mul_pow (2 ^ c) (sSize * (3 ^ sMax)) t).symm
  rw [hcomb2] at hmul2
  have hpow_step : ((2 ^ c) * (sSize * (3 ^ sMax))) ^ t ≤ (2 ^ (2 * K)) ^ t :=
    Nat.pow_le_pow_left hstep_bound t
  have hexp_rhs : (2 ^ (2 * K)) ^ t = 2 ^ (2 * t * K) := by
    rw [← Nat.pow_mul]
    have heq : 2 * K * t = 2 * t * K := by rw [Nat.mul_assoc, Nat.mul_comm K t, ← Nat.mul_assoc]
    rw [heq]
  rw [hexp_rhs] at hpow_step
  exact Nat.le_trans hmul2 hpow_step

/-- **Теорема 2 (Безусловное адельное сжатие для непикового скелета $K = 8$):**
    В окне $K = 8$ ($|S| = 11$, $s_{\max} = 7$) для любой траектории длины $t$ в непиковом скелете
    ($S_t \le 7t$) адельный объём трубки выживания сжимается минимум в $2^t$ раз:
    $$2^t \cdot \big(11^t \cdot 3^{S_t}\big) \le 2^{16 \cdot t}.$$ -/
theorem k8_adelic_tube_strict_contraction (t sumS : Nat) (hsum : sumS ≤ t * 7) :
    (2 ^ t) * ((11 ^ t) * (3 ^ sumS)) ≤ 2 ^ (16 * t) := by
  have h := adelic_tube_contraction_law 8 1 7 11 t sumS hsum (by decide)
  have h1 : t * 1 = t := Nat.mul_one t
  have h2 : 2 * t * 8 = 16 * t := by omega
  rw [h1, h2] at h
  exact h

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
  (loop 20 M activeCols).filter (· != (2 ^ K - 1))



/-- Аудитор спектра адельной плотности выживания для окон $K = 6 \dots 10$ -/
def inspectAdelicDensitySpectrum : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " СПЕКТР АДЕЛЬНОЙ ПЛОТНОСТИ ВЫЖИВАНИЯ |S| · 3^s  vs  2^(2K) (K = 6 .. 10)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for K in [6, 7, 8, 9, 10] do
    let S := getNonPeakSkel K
    let sLen := S.length
    let denom := 2 ^ (2 * K)
    let levels := (S.map fun y => (evalWindow K y).2).eraseDups
    IO.println s!"  • Окно K = {K} | |S| = {sLen} | адельный порог 2^(2K) = {denom}:"
    for s in levels do
      let num := sLen * (3 ^ s)
      let ratioPct := (100 * num) / denom
      let status := if num < denom then s!"СЖАТИЕ ({ratioPct}% от порога)" else s!"РАСШИРЕНИЕ ({ratioPct}% от порога)"
      IO.println s!"      └─▶ Уровень E_{s}: |S| · 3^{s} = {num} / {denom} ──▶ {status}"







/-- **Теорема 3 (Закон 2-шагового адельного сжатия `two_step_adelic_contraction_law`):**
    Если на каждом блоке из 2 макро-прыжков суммарное число нечётных подъёмов ограничено
    величиной $S_{\text{pair}}$ ($S_{2t} \le t \cdot S_{\text{pair}}$), и выполняется 2-шаговый
    критерий адельного сжатия:
    $$2^c \cdot \big(|S|^2 \cdot 3^{S_{\text{pair}}}\big) \le 2^{4K},$$
    то на глубине $2t$ прыжков адельный объём трубки выживания сжимается не медленнее, чем $(2^{-c})^t$:
    $$2^{t \cdot c} \cdot \big(|S|^{2t} \cdot 3^{S_{2t}}\big) \le 2^{4 \cdot t \cdot K}.$$ -/
theorem two_step_adelic_contraction_law (K c sPair sSize t sumS : Nat)
    (hsum : sumS ≤ t * sPair)
    (hpair_bound : (2 ^ c) * ((sSize ^ 2) * (3 ^ sPair)) ≤ 2 ^ (4 * K)) :
    (2 ^ (t * c)) * ((sSize ^ (2 * t)) * (3 ^ sumS)) ≤ 2 ^ (4 * t * K) := by
  have h4K : 2 * (2 * K) = 4 * K := by omega
  have h4tK : 2 * t * (2 * K) = 4 * t * K := by
    calc 2 * t * (2 * K)
      _ = (2 * t * 2) * K := (Nat.mul_assoc (2 * t) 2 K).symm
      _ = (4 * t) * K := by congr 1; omega
  have hstep' : (2 ^ c) * ((sSize ^ 2) * (3 ^ sPair)) ≤ 2 ^ (2 * (2 * K)) := by
    rw [h4K]; exact hpair_bound
  have hbase := adelic_tube_contraction_law (2 * K) c sPair (sSize ^ 2) t sumS hsum hstep'
  rw [← Nat.pow_mul sSize 2 t, h4tK] at hbase
  exact hbase

/-- Аудитор 2-шагового адельного баланса на предпиковых узлах $E_{K-1}$ для окон $K = 9, 10$:
    проверяет все переходы $u \to v$ из $E_{K-1}$ внутри непикового скелета (как в символическом
    алфавите $S \times S$, так и на 2-шаговых выживающих связках в $\mathfrak{R}_K$) -/
def inspectTwoStepPrePeakAdelic : IO Unit := do
  IO.println "\n════════════════════════════════════════════════════════════════════════════"
  IO.println " АУДИТОР 2-ШАГОВОГО АДЕЛЬНОГО БАЛАНСА ИЗ ПРЕДПИКОВОГО ЭТАЖА E_{K-1} (K = 9, 10)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for K in [9, 10] do
    let mod2 := 2 ^ K
    let S := getNonPeakSkel K
    let sLen := S.length
    let prePeakNodes := S.filter fun y => (evalWindow K y).2 == K - 1
    let thresh2 := 2 ^ (4 * K)
    let mut totalPairs : Nat := 0
    let mut contractingPairs : Nat := 0
    let mut surviving2StepPairs : Nat := 0
    let mut survivingContracting : Nat := 0
    for u in prePeakNodes do
      let (cu, su) := evalWindow K u
      for v in S do
        let (_, sv) := evalWindow K v
        totalPairs := totalPairs + 1
        let num2 := (sLen ^ 2) * (3 ^ (su + sv))
        if num2 < thresh2 then
          contractingPairs := contractingPairs + 1
        -- Проверяем, удерживается ли пара (u, v) в скелете на 2-м реальном гипершаге
        let m := (List.range mod2).find? (fun k => (cu + (3 ^ su) * k) % mod2 == v) |>.getD 0
        let out2 := hyperStep K (u + mod2 * m)
        if S.contains (out2 % mod2) then
          surviving2StepPairs := surviving2StepPairs + 1
          if num2 < thresh2 then
            survivingContracting := survivingContracting + 1
    IO.println s!"  • Окно K = {K} | |S| = {sLen} | предпиковых узлов E_{K-1} = {prePeakNodes.length} | порог 2^(4K) = {thresh2}:"
    IO.println s!"      ├─▶ Все пары E_{K-1} × S        : сжимают адельный объём {contractingPairs} / {totalPairs} ({if totalPairs == 0 then 0 else (100 * contractingPairs) / totalPairs}%)"
    IO.println s!"      └─▶ Реально выживающие 2-шаговые: сжимают адельный объём {survivingContracting} / {surviving2StepPairs} ({if surviving2StepPairs == 0 then 0 else (100 * survivingContracting) / surviving2StepPairs}%)"




def run : IO Unit := do
  --inspectAdelicDensitySpectrum

  inspectTwoStepPrePeakAdelic

end CollatzRemake.q01__CantorShift.f099t__AdelicTubeVolume
