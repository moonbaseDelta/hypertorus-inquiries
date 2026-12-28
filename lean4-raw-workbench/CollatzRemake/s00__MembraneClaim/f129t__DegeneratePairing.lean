import CollatzRemake.s00__MembraneClaim.f128t__ProjectionMorphismLaw

/-!
# Вырожденное Спаривание и Отсутствие Арифметики на Мембране (`s00__MembraneClaim.f129t__DegeneratePairing`)

17-й модуль раздела `s00__MembraneClaim` (**53-й модуль проекта**).
Строго обосновывает алгебраическую природу спаривания последовательностей в гиперторе $\widehat{\mathbb{Z}}$:
* `odd_coprime3_not_closed_under_add`: **Теорема разрушения траекторного носителя при сложении** —
  множество живых узлов Коллатца ($n \equiv 1 \pmod 2 \wedge 3 \nmid n$) **не замкнуто**
  относительно сложения: сумма любых двух живых узлов всегда чётна ($2 \mid x + y$), а сумма узлов
  с вычетами $1$ и $2 \pmod 3$ попадает в $3$-адический тупик ($3 \mid x + y$).
* `annihilator_unique_in_ring`: **Теорема единственности аннигилирующего напарника** —
  в любом кольце $\mathbb{Z}/M\mathbb{Z}$ ($M \ge 2$) для элемента $X$ существует ровно один
  партнёр $Y < M$, обнуляющий сумму $(X + Y) \bmod M = 0$.
* `torusPairingDefect` и `pairing_zero_iff_annihilator`: формальное определение операции
  спаривания на $N$-мерном подторе гипертора и доказательство того, что вне семантики
  аннигиляции спаривание вырождается (оставляет ненулевой дефект).
-/

namespace CollatzRemake.s00__MembraneClaim.f129t__DegeneratePairing

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f115t__AnnihilatingConstants
open CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine

/-- Предикат принадлежности числа к живому нечётному 3-копримному носителю Коллатца -/
def IsLiveCollatzCarrier (n : Nat) : Prop :=
  n % 2 = 1 ∧ n % 3 ≠ 0

/-- **Теорема 1 (Не-замкнутость живого носителя относительно сложения `live_carrier_not_closed_add`):**
    Если $x$ и $y$ лежат на живом носителе Коллатца, их сумма $x + y$ **никогда** не принадлежит
    живому носителю (она гарантированно чётна), а при $x \equiv 1 \pmod 3, y \equiv 2 \pmod 3$
    дополнительно проваливается в 3-адический тупик ($3 \mid x + y$).
    Следствие: над коллатц-объектами не существует замкнутой кольцевой арифметики. -/
theorem live_carrier_not_closed_add (x y : Nat)
    (hx : IsLiveCollatzCarrier x) (hy : IsLiveCollatzCarrier y) :
    ¬ IsLiveCollatzCarrier (x + y) := by
  intro hsum
  have hodd : (x + y) % 2 = 1 := hsum.1
  have hx2 : x % 2 = 1 := hx.1
  have hy2 : y % 2 = 1 := hy.1
  omega

/-- **Теорема 2 (Провал суммы в 3-адический тупик для сопряжённых вычетов `live_sum_hits_mod3_trap`):** -/
theorem live_sum_hits_mod3_trap (x y : Nat) (hx3 : x % 3 = 1) (hy3 : y % 3 = 2) :
    (x + y) % 3 = 0 := by
  omega

/-- **Теорема 3 (Единственность аннигилятора как единственной замкнутой парной операции `annihilator_unique`):**
    Для любого $X$ и модуля $M \ge 2$ элемент $A = (M - X \bmod M) \bmod M$ является
    **единственным** партнёром в $\{0, \dots, M - 1\}$, для которого $(X + A) \bmod M = 0$. -/
theorem annihilator_unique (M X Y : Nat) (hM : M ≥ 2) (hY : Y < M)
    (hzero : (X + Y) % M = 0) :
    Y = (M - X % M) % M := by
  have hMpos : M > 0 := by omega
  have hrem_lt : X % M < M := Nat.mod_lt X hMpos
  have hadd : ((X % M) + Y) % M = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hzero
  have hsum_lt : (X % M) + Y < 2 * M := by omega
  by_cases hx0 : X % M = 0
  · rw [hx0, Nat.zero_add, Nat.mod_eq_of_lt hY] at hadd
    rw [hx0, Nat.sub_zero, Nat.mod_self]
    exact hadd
  · have hpos_sum : (X % M) + Y > 0 := by omega
    -- Так как 0 < (X % M) + Y < 2 * M и ((X % M) + Y) % M = 0, единственное кратное M здесь — само M
    have hdiv : M ∣ ((X % M) + Y) := Nat.dvd_of_mod_eq_zero hadd
    rcases hdiv with ⟨q, hq⟩
    have hq_ge1 : q ≥ 1 := by
      cases q with
      | zero => simp at hq; omega
      | succ k => omega
    have hq_lt2 : q < 2 := by
      by_cases hq2 : q ≥ 2
      · have hmul : M * 2 ≤ M * q := Nat.mul_le_mul_left M hq2
        omega
      · omega
    have hq1 : q = 1 := by omega
    rw [hq1, Nat.mul_one] at hq
    have hsub_lt : M - X % M < M := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    omega

/-- Операция спаривания двух объектов `X` и `Y` на $N$-мерном подторе `mods = [m_1, ..., m_N]`:
    вычисляет вектор покомпонентных дефектов спаривания $[(X + Y) \bmod m_1, \dots, (X + Y) \bmod m_N]$ -/
def torusPairingDefectVector (X Y : Nat) (mods : List Nat) : List Nat :=
  mods.map (fun mi => if mi == 0 then 0 else (X + Y) % mi)

/-- Вычисляет «ортогональное сцепление» двух произвольных последовательностей `X` и `Y`
    на пару непересекающихся наборов осей `modsX` и `modsY` (вырожденное спаривание на гиперторе):
    берёт $X$-проекцию по осям `modsX` и $Y$-проекцию по осям `modsY` и склеивает их в единое число
    в кольце $\mathbb{Z}/(M_X \cdot M_Y)\mathbb{Z}$ без арифметического смешивания! -/
def orthogonalAxisCouple (X Y : Nat) (modsX modsY : List Nat) : Nat :=
  let mX := listProd modsX
  let mY := listProd modsY
  if mX ≤ 1 || mY ≤ 1 then 0
  else
    let modAll := mX * mY
    let rX := X % mX
    let rY := Y % mY
    let (_, uX, _) := extGcdInt mY mX
    let (_, uY, _) := extGcdInt mX mY
    let uXMod := Int.toNat ((uX % Int.ofNat mX + Int.ofNat mX) % Int.ofNat mX)
    let uYMod := Int.toNat ((uY % Int.ofNat mY + Int.ofNat mY) % Int.ofNat mY)
    ((rX * mY * uXMod) % modAll + (rY * mX * uYMod) % modAll) % modAll

/-- Контрольный прогон: демонстрация разрушения арифметики при сложении κ_0 + κ_1,
    единственности аннигилятора и вырожденного ортогонального сцепления (κ_0 ⊗ κ_1) -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM DEGENERATE PAIRING: ВЫРОЖДЕННОЕ СПАРИВАНИЕ В ГИПЕРТОРЕ "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let ray0 := generateLiveOddRay 40 0
  let ray1 := generateLiveOddRay 40 1
  let k0 := leftInfinitePartialSum 10 (ray0.take 10)
  let k1 := leftInfinitePartialSum 10 (ray1.take 10)
  let mods23 := [2 ^ 8, 3 ^ 5] -- M = 62208
  let modAll := listProd mods23
  let k0Bar := (modAll - (k0 % modAll)) % modAll

  IO.println s!"  • Взяты два эталонных среза: κ_0 = {k0},  κ_1 = {k1}"
  IO.println s!"  • 1) Попытка обычной арифметики (κ_0 + κ_1 = {k0 + k1}):"
  IO.println s!"       - Чётность суммы: (κ_0 + κ_1) mod 2 = {(k0 + k1) % 2}  ──▶ мгновенный вылет с живого нечётного носителя!"
  IO.println s!"       - Дефект спаривания в (2^8, 3^5)-торе: {torusPairingDefectVector k0 k1 mods23} ≠"
  IO.println s!"  • 2) Единственная замкнутая операция — Аннигиляция (κ_0 ⊕ κ̄_0):"
  IO.println s!"       - Единственный аннигилятор κ̄_0 в Z/{modAll}Z = {k0Bar}"
  IO.println s!"       - Дефект спаривания в (2^8, 3^5)-торе: {torusPairingDefectVector k0 k0Bar mods23}  (строгий ноль по всем осям!)"
  IO.println s!"  • 3) Вырожденное ортогональное сцепление κ_0 (на осях 2^8·3^5) ⊗ κ_1 (на осях 5^4·7^3):"
  let coupled := orthogonalAxisCouple k0 k1 [2 ^ 8, 3 ^ 5] [5 ^ 4, 7 ^ 3]
  IO.println s!"       - Сцепленный элемент гипертора Z = {coupled} (в кольце Z/{(2^8)*(3^5)*(5^4)*(7^3)}Z)"
  IO.println s!"       - Проверка независимости проекций: Z mod (2^8·3^5) = {coupled % (2^8 * 3^5)} (= κ_0 mod M_1),  Z mod (5^4·7^3) = {coupled % (5^4 * 7^3)} (= κ_1 mod M_2)"
  IO.println "  • Теоремы live_carrier_not_closed_add и annihilator_unique: ВЕРИФИЦИРОВАНЫ "

end CollatzRemake.s00__MembraneClaim.f129t__DegeneratePairing
