import CollatzRemake.q00__HyperCollatz.f088t__ResonantAutomaton

/-!
# Фрактальный Спектр Побитовых Ключей и Фазовый Переход (`q00__HyperCollatz.f089t__KeySpectrum`)

Формально задаёт и исследует модель побитового «ключа» (конечной перфокарты числа $N$):
* `key_exhaustion_autonomous_step`: если текущее число $X < 2^K$ (запас старших бит исчерпан),
  то гипершаг переходит в чисто автономный режим $H_K(X) = (evalWindow\ K\ X).1$ (с нулевым множителем $m = 0$).
* `inspectKeyFractalDimension`: строит дерево валидных $r \cdot K$-битных ключей на глубинах $r = 1 \dots 4$
  внутри непикового скелета $\mathcal{C}_2 \setminus \{\bar{1}\}$ и вычисляет фрактальную размерность
  $\dim_H(\mathcal{K}_r) = \frac{\log_2 |\text{Keys}_r|}{r \cdot K}$.
* `inspectTwoPhaseKeyTrajectory`: прослеживает полный цикл жизни экстремала — от считывания
  всех бит ключа до полного падения в корень `1` после обрыва ленты.
-/

namespace CollatzRemake.q00__HyperCollatz.f089t__KeySpectrum

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

/-- **Теорема 1 (Автономный режим после исчерпания ключа `key_exhaustion_autonomous_step`):**
    Если текущее число $X < 2^K$ (то есть все старшие разряды ключа уже считаны и $X / 2^K = 0$),
    то гипершаг $H_K(X)$ зависит исключительно от самого $X$ ($m = 0$):
    $$H_K(X) = c(X).$$ -/
theorem key_exhaustion_autonomous_step (K X : Nat) (hlt : X < 2 ^ K) :
    hyperStep K X = (evalWindow K X).1 := by
  dsimp only [hyperStep]
  rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
  omega

/-- Взаимная простота степеней тройки и двойки: $\gcd(2^K, 3^s) = 1$ -/
theorem coprime_pow2_pow3 (K s : Nat) : Nat.Coprime (2 ^ K) (3 ^ s) :=
  Nat.Coprime.pow K s (by decide : Nat.Coprime 2 3)


/-- Вспомогательная лемма: если $a \ge b$ и $a \bmod n = b \bmod n$ ($n > 0$), то $n \mid (a - b)$ -/
private theorem dvd_sub_of_mod_eq {a b n : Nat} (_ : n > 0) (hle : b ≤ a) (hmod : a % n = b % n) :
    n ∣ (a - b) := by
  have ha : n * (a / n) + a % n = a := Nat.div_add_mod a n
  have hb : n * (b / n) + b % n = b := Nat.div_add_mod b n
  have hdiv_le : b / n ≤ a / n := Nat.div_le_div_right hle
  refine ⟨a / n - b / n, ?_⟩
  rw [Nat.mul_sub]
  omega

/-- **Лемма 1 (Инъективность аффинного сдвига по модулю $2^K$):**
    Для любых $c, s$ и $m_1, m_2 < 2^K$, если $(c + 3^s m_1) \bmod 2^K = (c + 3^s m_2) \bmod 2^K$,
    то $m_1 = m_2$. -/
theorem affine_shift_mod_pow2_inj (K c s m1 m2 : Nat)
    (hm1 : m1 < 2 ^ K) (hm2 : m2 < 2 ^ K)
    (heq : (c + (3 ^ s) * m1) % (2 ^ K) = (c + (3 ^ s) * m2) % (2 ^ K)) :
    m1 = m2 := by
  have hcop := coprime_pow2_pow3 K s
  have hp2 : 2 ^ K > 0 := Nat.pow_pos (by decide)
  by_cases hle : m2 ≤ m1
  · have hdiff_eq : (c + 3 ^ s * m1) - (c + 3 ^ s * m2) = 3 ^ s * (m1 - m2) := by
      rw [Nat.mul_sub]; omega
    have hdvd : 2 ^ K ∣ 3 ^ s * (m1 - m2) := by
      rw [← hdiff_eq]
      exact dvd_sub_of_mod_eq hp2 (by have := Nat.mul_le_mul_left (3 ^ s) hle; omega) heq
    have hdvd_m : 2 ^ K ∣ (m1 - m2) := hcop.dvd_of_dvd_mul_left hdvd
    have hzero : m1 - m2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_m (by omega)
    omega
  · have hlt2 : m1 ≤ m2 := by omega
    have hdiff_eq : (c + 3 ^ s * m2) - (c + 3 ^ s * m1) = 3 ^ s * (m2 - m1) := by
      rw [Nat.mul_sub]; omega
    have hdvd : 2 ^ K ∣ 3 ^ s * (m2 - m1) := by
      rw [← hdiff_eq]
      exact dvd_sub_of_mod_eq hp2 (by have := Nat.mul_le_mul_left (3 ^ s) hlt2; omega) heq.symm
    have hdvd_m : 2 ^ K ∣ (m2 - m1) := hcop.dvd_of_dvd_mul_left hdvd
    have hzero : m2 - m1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_m (by omega)
    omega

/-- Вспомогательная лемма о длине `dom.erase x` при `x ∈ dom` -/
private theorem length_erase_of_mem : ∀ (dom : List Nat) (x : Nat),
    x ∈ dom → (dom.erase x).length + 1 = dom.length
  | [], _, hx => by cases hx
  | a :: as, x, hx => by
      dsimp only [List.erase]
      by_cases hax : a == x
      · simp [hax]
      · simp only [hax,  List.length_cons]
        have hx' : x ∈ as := by
          cases hx with
          | head => exact absurd (beq_iff_eq.mpr rfl) hax
          | tail _ h => exact h
        have ih := length_erase_of_mem as x hx'
        omega

/-- Вспомогательная лемма о списке без дубликатов, содержащемся в списке длины `N`:
    если `Nodup l` и `∀ x ∈ l, x ∈ dom` и `l.length = dom.length`, то `∀ z ∈ dom, z ∈ l` -/
private theorem mem_of_nodup_subset_eq_length : ∀ (l dom : List Nat),
    l.Nodup → (∀ x ∈ l, x ∈ dom) → l.length = dom.length → ∀ z ∈ dom, z ∈ l
  | [], dom, _, _, hlen, z, hz => by
      cases dom with
      | nil => cases hz
      | cons _ _ => simp at hlen
  | x :: xs, dom, hnodup, hsub, hlen, z, hz => by
      have hx_dom : x ∈ dom := hsub x (List.Mem.head xs)
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnodup).1
      have hxs_nodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
      let dom' := dom.erase x
      have hxs_sub : ∀ y ∈ xs, y ∈ dom' := by
        intro y hy
        have hy_dom : y ∈ dom := hsub y (List.Mem.tail x hy)
        have hy_ne : y ≠ x := fun heq => hx_not_xs (heq ▸ hy)
        exact (List.mem_erase_of_ne hy_ne).mpr hy_dom
      have hdom'_len : dom'.length + 1 = dom.length := length_erase_of_mem dom x hx_dom
      have hxs_len : xs.length = dom'.length := by simp at hlen; omega
      by_cases hzx : z = x
      · subst hzx; exact List.Mem.head xs
      · have hz_dom' : z ∈ dom' := (List.mem_erase_of_ne hzx).mpr hz
        exact List.Mem.tail x (mem_of_nodup_subset_eq_length xs dom' hxs_nodup hxs_sub hxs_len z hz_dom')

/-- Вспомогательная лемма: инъективное отображение сохраняет `Nodup` на списке -/
private theorem nodup_map_inj (f : Nat → Nat) : ∀ (l : List Nat),
    l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnodup, hinj => by
      rw [List.map_cons, List.nodup_cons]
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnodup).1
      have hxs_nodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
      refine ⟨?_, nodup_map_inj f xs hxs_nodup (fun a ha b hb =>
        hinj a (List.Mem.tail x ha) b (List.Mem.tail x hb))⟩
      intro hmem
      obtain ⟨y, hy_xs, hy_eq⟩ := List.mem_map.mp hmem
      have hyx : y = x := hinj y (List.Mem.tail x hy_xs) x (List.Mem.head xs) hy_eq
      exact hx_not_xs (hyx ▸ hy_xs)


/-- Вспомогательная лемма: фильтрация списка без дубликатов сохраняет `Nodup` -/
private theorem nodup_filter_self (p : Nat → Bool) : ∀ (l : List Nat),
    l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnodup => by
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnodup).1
      have hxs_nodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
      dsimp only [List.filter]
      by_cases hp : p x = true
      · simp only [hp, List.nodup_cons]
        refine ⟨?_, nodup_filter_self p xs hxs_nodup⟩
        intro hmem
        exact hx_not_xs (List.mem_filter.mp hmem).1
      · simp only [hp]
        exact nodup_filter_self p xs hxs_nodup

/-- **Лемма 2 (Единственность $K$-битного продолжения для любого целевого вычета $z < 2^K$):**
    Для любых $c, s$ и любого целевого остатка $z < 2^K$ список всех $m \in \{0 \dots 2^K - 1\}$,
    удовлетворяющих $(c + 3^s m) \bmod 2^K = z$, имеет длину **ровно $1$**. -/
theorem affine_shift_filter_singleton (K c s z : Nat) (hz : z < 2 ^ K) :
    ((List.range (2 ^ K)).filter (fun m => (c + (3 ^ s) * m) % (2 ^ K) == z)).length = 1 := by
  let f := fun m => (c + (3 ^ s) * m) % (2 ^ K)
  let dom := List.range (2 ^ K)
  let img := dom.map f
  have hp2 : 2 ^ K > 0 := Nat.pow_pos (by decide)
  have hnodup : img.Nodup := by
    refine nodup_map_inj f dom List.nodup_range ?_
    intro m1 hm1 m2 hm2 heq
    exact affine_shift_mod_pow2_inj K c s m1 m2 (List.mem_range.mp hm1) (List.mem_range.mp hm2) heq
  have hsub : ∀ y ∈ img, y ∈ dom := by
    intro y hy
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (Nat.mod_lt _ hp2)
  have hlen : img.length = dom.length := List.length_map f
  have hz_in_img : z ∈ img := mem_of_nodup_subset_eq_length img dom hnodup hsub hlen z (List.mem_range.mpr hz)
  obtain ⟨m0, hm0_dom, hm0_eq⟩ := List.mem_map.mp hz_in_img
  have hm0_lt : m0 < 2 ^ K := List.mem_range.mp hm0_dom
  have hfilt_eq : dom.filter (fun m => f m == z) = [m0] := by
    have hmem : m0 ∈ dom.filter (fun m => f m == z) :=
      List.mem_filter.mpr ⟨hm0_dom, beq_iff_eq.mpr hm0_eq⟩
    have hnodup_f : (dom.filter (fun m => f m == z)).Nodup := nodup_filter_self _ dom List.nodup_range
    have hall_eq : ∀ m ∈ dom.filter (fun m => f m == z), m = m0 := by
      intro m hm
      obtain ⟨hm_d, hm_p⟩ := List.mem_filter.mp hm
      exact affine_shift_mod_pow2_inj K c s m m0 (List.mem_range.mp hm_d) hm0_lt ((beq_iff_eq.mp hm_p).trans hm0_eq.symm)
    cases hfl : dom.filter (fun m => f m == z) with
    | nil => rw [hfl] at hmem; cases hmem
    | cons a as =>
        have ha : a = m0 := hall_eq a (by rw [hfl]; exact List.Mem.head as)
        subst ha
        cases as with
        | nil => rfl
        | cons b bs =>
            have hb : b = a := hall_eq b (by rw [hfl]; exact List.Mem.tail a (List.Mem.head bs))
            subst hb
            rw [hfl] at hnodup_f
            exact absurd (List.Mem.head bs) (List.nodup_cons.mp hnodup_f).1
  rw [hfilt_eq]
  rfl

/-- Вспомогательная лемма разбиения фильтра при непересекающихся условиях `z ∉ zs` -/
private theorem filter_cons_disjoint_length (f : Nat → Nat) (z : Nat) (zs : List Nat) (hz : z ∉ zs) :
    ∀ (l : List Nat),
      (l.filter (fun m => (z :: zs).contains (f m))).length =
      (l.filter (fun m => f m == z)).length + (l.filter (fun m => zs.contains (f m))).length
  | [] => rfl
  | a :: as => by
      have ih := filter_cons_disjoint_length f z zs hz as
      dsimp only [List.contains, List.elem] at ih ⊢
      dsimp only [List.filter]
      by_cases h1 : (f a == z) = true
      · have ha_eq : f a = z := beq_iff_eq.mp h1
        have h2 : List.elem (f a) zs = false := by
          rw [ha_eq]
          cases hmem : List.elem z zs with
          | false => rfl
          | true => exact absurd (List.elem_iff.mp hmem) hz
        rw [h1, h2]
        simp only [List.length_cons]
        omega
      · have h1f : (f a == z) = false := Bool.eq_false_iff.mpr h1
        rw [h1f]
        cases h2 : List.elem (f a) zs with
        | true =>
            simp only [List.length_cons]
            omega
        | false =>
            simp
            exact ih

/-- **Теорема 2 (Точный закон ветвления побитовых ключей `key_branching_exact_count`):**
    Для любого недублирующегося списка целевых вычетов `S` (где каждый $z \in S$ строго меньше $2^K$)
    и любых параметров префикса $(c, s)$ количество $K$-битных продолжений $m \in \{0 \dots 2^K - 1\}$,
    переводящих префикс в множество $S$, **в точности равно $|S|$**:
    $$\#\{m < 2^K \mid (c + 3^s m) \bmod 2^K \in S\} = |S|.$$ -/
theorem key_branching_exact_count (K c s : Nat) : ∀ (S : List Nat),
    S.Nodup → (∀ z ∈ S, z < 2 ^ K) →
    ((List.range (2 ^ K)).filter (fun m => S.contains ((c + (3 ^ s) * m) % (2 ^ K)))).length = S.length
  | [], _, _ => by simp
  | z :: zs, hnodup, hlt => by
      have hz_lt : z < 2 ^ K := hlt z (List.Mem.head zs)
      have hz_not_zs : z ∉ zs := (List.nodup_cons.mp hnodup).1
      have hzs_nodup : zs.Nodup := (List.nodup_cons.mp hnodup).2
      have hzs_lt : ∀ w ∈ zs, w < 2 ^ K := fun w hw => hlt w (List.Mem.tail z hw)
      let f := fun m => (c + (3 ^ s) * m) % (2 ^ K)
      rw [filter_cons_disjoint_length f z zs hz_not_zs (List.range (2 ^ K)),
          affine_shift_filter_singleton K c s z hz_lt,
          key_branching_exact_count K c s zs hzs_nodup hzs_lt]
      simp [Nat.add_comm]



/-- Целочисленный логарифм $\lfloor \log_2(n) \rfloor \times 100$ (через приближение по степеням двойки и битам) -/
private def log2Times100 (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else
    let rec bitLen (x acc fuel : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | f + 1 => if x == 0 then acc else bitLen (x / 2) (acc + 1) f
    let b := bitLen n 0 128
    -- Уточняем дробную часть по старшим 4 битам мантиссы: log2(1 + k/16) ≈ k * 6
    let shift := if b ≥ 5 then b - 5 else 0
    let top5 := n / (2 ^ shift) -- число от 16 до 31
    let frac := ((top5 - 16) * 100) / 16
    (b - 1) * 100 + frac

/-- Восстанавливает непиковый скелет $\mathcal{C}_2 \setminus \{\bar{1}\}$ -/
private def getNonPeakSkeleton (K : Nat) : List Nat :=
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

/-- Строит дерево валидных $r \cdot K$-битных ключей на глубинах $r = 1 \dots maxR$
    и вычисляет **фрактальную размерность пространства ключей** $\dim_H(\mathcal{K}_r) = \frac{\log_2 |\text{Keys}_r|}{r \cdot K}$ -/
def inspectKeyFractalDimension (K : Nat) (maxR : Nat := 4) : IO Unit := do
  let mod2 := 2 ^ K
  let skelSet := getNonPeakSkeleton K
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ФРАКТАЛЬНЫЙ СПЕКТР ПОБИТОВЫХ КЛЮЧЕЙ K = {K} (непиковый скелет = {skelSet.length} узлов)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  let rec go (r : Nat) (validPrefixes : List Nat) : IO Unit := do
    if r > maxR then pure ()
    else
      let totalBits := r * K
      let keyCnt := validPrefixes.length
      let log2Val := log2Times100 keyCnt
      let dimH := if totalBits == 0 then 0 else log2Val / totalBits -- в процентах от 1.00 (0..100)
      let dInt := dimH / 100
      let dFrac := dimH % 100
      let avgBranch := if keyCnt == 0 then 0 else
        let curD := r * K
        let _ := 2 ^ curD
        let nextCnt := validPrefixes.foldl (fun acc pref =>
          let (c, s) := evalWindow curD pref
          let validM := (List.range mod2).filter fun m =>
            skelSet.contains ((c + (3 ^ s) * m) % mod2)
          acc + validM.length) 0
        (100 * nextCnt) / keyCnt
      IO.println s!"  [Глубина r = {r} | длина ключа = {totalBits} бит]"
      IO.println s!"    • Валидных ключей |Keys_{r}|    : {keyCnt} из 2^{totalBits - 1} нечётных масок"
      IO.println s!"    • Фрактальная размерность dim_H: {dInt}.{if dFrac < 10 then s!"0{dFrac}" else s!"{dFrac}"} (мера Лебега → 0 при dim_H < 1)"
      if r < maxR then
        IO.println s!"    └─▶ Среднее ветвление на шаг : {avgBranch / 100}.{if avgBranch % 100 < 10 then s!"0{avgBranch % 100}" else s!"{avgBranch % 100}"} продолжений (из {mod2} возможных)"
        let curD := r * K
        let step2 := 2 ^ curD
        let nextPrefixes := validPrefixes.flatMap fun pref =>
          let (c, s) := evalWindow curD pref
          (List.range mod2).filterMap fun m =>
            if skelSet.contains ((c + (3 ^ s) * m) % mod2) then
              some (pref + step2 * m)
            else
              none
        go (r + 1) nextPrefixes
  go 1 skelSet

/-- Демонстрирует полный двухфазный цикл жизни числа:
    Фаза I (считывание побитового ключа) -> Обрыв ленты -> Фаза II (падение до 1) -/
def inspectTwoPhaseKeyTrajectory (K : Nat := 8) (startSeed : Nat := 63) (keyPackages : Nat := 6) : IO Unit := do
  let mod2 := 2 ^ K
  let skelSet := getNonPeakSkeleton K
  let rec buildKey (rem stepIdx curMask : Nat) : Nat :=
    match rem with
    | 0 => curMask
    | f + 1 =>
        let curD := stepIdx * K
        let (cCur, sCur) := evalWindow curD curMask
        let bestM := (List.range mod2).find? (fun m =>
          skelSet.contains ((cCur + (3 ^ sCur) * m) % mod2)) |>.getD 0
        buildKey f (stepIdx + 1) (curMask + (2 ^ curD) * bestM)
  let N := buildKey (keyPackages - 1) 1 startSeed
  IO.println s!"\n=== ДВУХФАЗНЫЙ ПРОФИЛЬ ЖИЗНИ ЭКСТРЕМАЛА (K = {K}, ключ = {keyPackages} × {K} = {keyPackages * K} бит) ==="
  IO.println s!"  • Стартовое число N = {N}"
  let mut cur := N
  let mut jump := 0
  while cur > 1 && jump < 60 do
    let phase := if jump < keyPackages then "ФАЗА I (чтение ключа)" else "ФАЗА II (хвост m=0)"
    let rem := cur % mod2
    let zone := if skelSet.contains rem then "ЯДРО R_K" else "СТОК"
    if jump ≤ keyPackages + 2 || cur ≤ mod2 then
      IO.println s!"    [Прыжок #{if jump < 10 then s!"0{jump}" else s!"{jump}"}] {phase} │ {zone} │ cur = {cur}"
    cur := hyperStep K cur
    jump := jump + 1
  IO.println s!"  • Полное падение до корня cur = {cur} завершено на прыжке #{jump} (= {jump * K} тактов Терраса)"


/-- Считает точную битовую длину произвольного `BigInt` (`Nat`) -/
private def fastBitLen (n : Nat) : Nat :=
  let rec go64 (x acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if x == 0 then acc
        else if x ≥ (2 ^ 64) then go64 (x / (2 ^ 64)) (acc + 64) f
        else go64 (x / 2) (acc + 1) f
  go64 n 0 100000

/-- Аудитор самовоспроизведения ключа (`KeyReplicationProbe`):
    проверяет, сколько бонусных шагов внутри зоны обитания $\mathfrak{R}_K$ способен выжать
    новообразованный старший битовый хвост после полного исчерпания $P$-пакетного ключа! -/
def inspectKeySelfReplication (K : Nat) (startSeed : Nat) (packageCounts : List Nat) : IO Unit := do
  let mod2 := 2 ^ K
  let skelSet := getNonPeakSkeleton K
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" АУДИТОР САМОВОСПРОИЗВЕДЕНИЯ КЛЮЧА (окно K = {K}, размер скелета = {skelSet.length} узлов)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  for P in packageCounts do
    let rec buildKey (rem stepIdx curMask : Nat) : Nat :=
      match rem with
      | 0 => curMask
      | f + 1 =>
          let curD := stepIdx * K
          let (cCur, sCur) := evalWindow curD curMask
          let bestM := (List.range mod2).find? (fun m =>
            skelSet.contains ((cCur + (3 ^ sCur) * m) % mod2)) |>.getD 0
          buildKey f (stepIdx + 1) (curMask + (2 ^ curD) * bestM)
    let startN := buildKey (P - 1) 1 startSeed
    let startBits := fastBitLen startN
    -- 1. Проходим все P оплаченных пакетов ключа
    let mut cur := startN
    for _ in List.range P do
      cur := hyperStep K cur
    let afterKeyBits := fastBitLen cur
    -- 2. Измеряем бонусный пробег в зоне обитания R_K за счёт новообразованного хвоста
    let mut bonusJumps : Nat := 0
    let mut totalJumps : Nat := P
    let mut inBonusStreak := true
    while cur > 2 && totalJumps < 2000 do
      let rem := cur % mod2
      if inBonusStreak then
        if skelSet.contains rem then
          bonusJumps := bonusJumps + 1
        else
          inBonusStreak := false
      cur := hyperStep K cur
      totalJumps := totalJumps + 1
    IO.println s!"  • Ключ P = {P} пак. ({startBits} бит) ──▶ хвост после ключа = {afterKeyBits} бит (+{if afterKeyBits ≥ startBits then afterKeyBits - startBits else 0} бит)"
    IO.println s!"      └─▶ Бонусный пробег в R_{K} сверх ключа: +{bonusJumps} прыжков | полный финиш за {totalJumps} прыжков"



def run : IO Unit := do
  -- inspectKeyFractalDimension 6 3
  -- inspectKeyFractalDimension 7 3
  -- inspectKeyFractalDimension 8 3
  -- inspectTwoPhaseKeyTrajectory 8 63 6

  inspectKeySelfReplication 8 63 [8, 16, 32, 64]
  inspectKeySelfReplication 9 367 [8, 16, 32]
  inspectKeySelfReplication 9 267 [8, 16, 32]
  inspectKeySelfReplication 9 167 [8, 16, 32]

end CollatzRemake.q00__HyperCollatz.f089t__KeySpectrum
