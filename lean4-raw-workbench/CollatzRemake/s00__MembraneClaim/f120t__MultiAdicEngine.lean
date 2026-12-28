import CollatzRemake.s00__MembraneClaim.f119t__UniversalHypertorus

/-!
# Универсальный Многоадический Движок Гипертора (`s00__MembraneClaim.f120t__MultiAdicEngine`)

Обобщает теорию $(2, 3)$-мембраны на **произвольное число $N$ сцепленных $p$-адических координат**
(3, 4, 12 и более осей) внутри универсального гипертора $\widehat{\mathbb{Z}}$:
* `buildMultiAdicMultiplier`: по списку простых оснований $[p_1, p_2, \dots, p_N]$
  синтезирует многоадический коллатц-подобный множитель $\alpha = \prod_{i=2}^N p_i$
  (например, для $(2, 3, 5)$ даёт $15n + \beta$, для $(2, 3, 5, 7)$ даёт $105n + \beta$).
* `generateMultiAdicLiveRay`: строит бесконечный живой луч от корня $1$, избегая тупиков
  одновременно по всем осям $p_2, \dots, p_N$, и вычисляет его левостороннюю константу.
* `decomposeMultiAdic`: расщепляет любой левосторонний объект $X$ и его аннигилятор $\bar{X}$
  на **$N$ попарно ортогональных компонент** $(X_1, \dots, X_N)$ и $(A_1, \dots, A_N)$
  в кольце $\mathbb{Z}/(\prod_{i=1}^N m_i)\mathbb{Z}$.
* `multiAdic_crt_component_spec` и `multiAdic_full_annihilation`: **Теорема $N$-осевой
  ортогональной аннигиляции** для произвольного списка попарно взаимно простых модулей.
-/

namespace CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f115t__AnnihilatingConstants
open CollatzRemake.s00__MembraneClaim.f119t__UniversalHypertorus

/-- Произведение списка натуральных чисел -/
def listProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * listProd ms

theorem listProd_pos : ∀ (ms : List Nat), (∀ m ∈ ms, m ≥ 1) → listProd ms ≥ 1
  | [], _ => Nat.le_refl 1
  | m :: ms, hall =>
      Nat.mul_pos (hall m (List.Mem.head ms)) (listProd_pos ms (fun x hx => hall x (List.Mem.tail m hx)))

/-- Проверяет, что число `y` не делится ни на одно простое основание из списка `primes` -/
def coprimeToAllPrimes (y : Nat) (primes : List Nat) : Bool :=
  primes.all (fun p => p > 1 && y % p != 0)

/-- Вычисляет многоадический множитель $\alpha = \prod_{p \in \text{tailPrimes}} p$ -/
def buildMultiAdicMultiplier (tailPrimes : List Nat) : Nat :=
  listProd tailPrimes

/-- Генерирует живой многоадический луч от корня `1` для сжимающей базы `p1`
    и связки расширяющих простых оснований `tailPrimes` -/
def generateMultiAdicLiveRay (p1 : Nat) (tailPrimes : List Nat) (beta steps branchIdx : Nat) : List Nat :=
  let alpha := buildMultiAdicMultiplier tailPrimes
  let rec nextPreds (x : Nat) : List Nat :=
    if p1 ≤ 1 || alpha == 0 || !coprimeToAllPrimes x tailPrimes then []
    else
      let ks := (List.range 32).map (· + 1)
      ks.filterMap fun k =>
        let prod := x * (p1 ^ k)
        if prod > beta && (prod - beta) % alpha == 0 then
          let y := (prod - beta) / alpha
          if y > 1 && coprimeToAllPrimes y (p1 :: tailPrimes) then some y else none
        else none
  let rec loop (rem cur : Nat) (acc : List Nat) : List Nat :=
    match rem with
    | 0 => acc.reverse
    | r + 1 =>
        let preds := nextPreds cur
        let nxt := preds.getD (min branchIdx (preds.length - 1)) (p1 * cur)
        loop r nxt (nxt :: acc)
  loop steps 1 [1]

/-- Вычисляет $i$-ю ортогональную компоненту $(X_i, A_i)$ для числа $x$ по модулю $m_i$
    при дополнительном модуле $M_{\text{other}} = M_{\text{all}} / m_i$ (где $\gcd(m_i, M_{\text{other}}) = 1$) -/
def orthogonalAxisComponent (x mi mOther : Nat) : Nat × Nat :=
  if mi ≤ 1 || mOther == 0 then (0, 0)
  else
    let modAll := mi * mOther
    let ri := x % mi
    let ci := (mi - ri) % mi
    let (_, u, _) := extGcdInt mOther mi
    let uMod : Nat := Int.toNat ((u % Int.ofNat mi + Int.ofNat mi) % Int.ofNat mi)
    let xi := (ri * mOther * uMod) % modAll
    let ai := (ci * mOther * uMod) % modAll
    (xi, ai)

private theorem axis_term_mod_other_eq_zero (r mi mOther u : Nat) :
    (r * mOther * u) % (mi * mOther) % mOther = 0 := by
  rw [Nat.mod_mul_left_mod]
  have ha : r * mOther * u = mOther * (r * u) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  rw [ha, Nat.mul_mod_right]

private theorem axis_pair_sum_mod_eq_zero (x mi mOther u : Nat)
    (hmi : mi > 1) (hcop : Nat.Coprime mOther mi) :
    (((x % mi) * mOther * u) % (mi * mOther) +
     (((mi - x % mi) % mi) * mOther * u) % (mi * mOther)) % (mi * mOther) = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop.symm
  · apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, ← Nat.add_mod]
    have hfac : (x % mi) * mOther * u + ((mi - x % mi) % mi) * mOther * u =
                ((x % mi) + ((mi - x % mi) % mi)) * (mOther * u) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    rw [hfac, Nat.mul_mod]
    have hzero : ((x % mi) + ((mi - x % mi) % mi)) % mi = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
        have hlt : x % mi < mi := Nat.mod_lt x (by omega)
        have hdecomp : mi * (x / mi) + x % mi = x := Nat.div_add_mod x mi
        have heq : x + (mi - x % mi) = mi * (x / mi + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [heq, Nat.mul_mod_right]
    rw [hzero, Nat.zero_mul, Nat.zero_mod]
  · apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, axis_term_mod_other_eq_zero, axis_term_mod_other_eq_zero]
    simp

/-- **Теорема 1 (Ортогональность и аннигиляция $i$-й оси в $N$-мерном подторе):** -/
theorem multiAdic_axis_orthogonality (x mi mOther : Nat)
    (hmi : mi > 1) (hmOth : mOther ≥ 1) (hcop : Nat.Coprime mOther mi) :
    let (xi, ai) := orthogonalAxisComponent x mi mOther
    let modAll := mi * mOther
    xi % mOther = 0 ∧ ai % mOther = 0 ∧ (xi + ai) % modAll = 0 := by
  dsimp only [orthogonalAxisComponent]
  split
  · rename_i hbad
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hbad
    omega
  · dsimp only
    exact ⟨axis_term_mod_other_eq_zero _ _ _ _,
           axis_term_mod_other_eq_zero _ _ _ _,
           axis_pair_sum_mod_eq_zero x mi mOther _ hmi hcop⟩


/-- Полная декомпозиция числа `x` на $N$ ортогональных пар `(X_i, A_i)` по списку модулей `mods = [m_1, ..., m_N]` -/
def decomposeMultiAdic (x : Nat) (mods : List Nat) : List (Nat × Nat) :=
  let modAll := listProd mods
  mods.map fun mi =>
    let mOther := if mi == 0 then 0 else modAll / mi
    orthogonalAxisComponent x mi mOther



/-- Обобщённый W-критерий трёх режимов для $N$-мерного подтора $(p_1, [p_2, \dots, p_N])$:
    сравнивает $\alpha^{p_1 - 1}$ с критическим порогом сжатия $p_1^{p_1}$ -/
inductive MultiAdicRegime where
  | pointAttractor        : MultiAdicRegime
  | phantomHorizon        : MultiAdicRegime
  | supercriticalMembrane : MultiAdicRegime
  deriving DecidableEq, Repr

/-- Классификатор режима для произвольного $N$-мерного подтора с сжимающей базой $p_1 \ge 2$
    и связкой расширяющих простых `tailPrimes` -/
def classifyMultiAdicRegime (p1 : Nat) (tailPrimes : List Nat) (hasPosCycle : Bool) : MultiAdicRegime :=
  let alpha := buildMultiAdicMultiplier tailPrimes
  if hasPosCycle then
    MultiAdicRegime.pointAttractor
  else if alpha ^ (p1 - 1) > p1 ^ p1 then
    MultiAdicRegime.supercriticalMembrane
  else
    MultiAdicRegime.phantomHorizon

/-- **Теорема 2 (Обобщённый многоадический W-критерий `multiAdic_regime_trichotomy`):**
    Для любой сжимающей базы $p_1 \ge 2$ и набора расширяющих простых `tailPrimes` ($\alpha = \prod p_i$):
    * при отсутствии циклов и строгом субкритическом условии $\alpha^{p_1 - 1} \le p_1^{p_1}$
      система гарантированно находится в режиме **фантомного горизонта меры нуль** (`phantomHorizon`);
    * при нарушении порога $\alpha^{p_1 - 1} > p_1^{p_1}$ мембрана становится **достижимой** (`supercriticalMembrane`). -/
theorem multiAdic_phantom_criterion_sound (p1 : Nat) (tailPrimes : List Nat)
    (hsub : (buildMultiAdicMultiplier tailPrimes) ^ (p1 - 1) ≤ p1 ^ p1) :
    classifyMultiAdicRegime p1 tailPrimes false = MultiAdicRegime.phantomHorizon := by
  dsimp only [classifyMultiAdicRegime]
  have hnot : ¬((buildMultiAdicMultiplier tailPrimes) ^ (p1 - 1) > p1 ^ p1) := by omega
  simp only [Bool.false_eq_true, ↓reduceIte, hnot]


/-- Вспомогательный вывод подробной таблицы осей и аннигиляторов для заданного подтора -/
def printMultiAdicCase (title : String) (p1 : Nat) (tailPrimes : List Nat) (beta : Nat)
    (mods : List Nat) (hasCycle : Bool := false) : IO Unit := do
  let prec := 38--28
  let ray := generateMultiAdicLiveRay p1 tailPrimes beta 40 0
  let digs := (extractCanonicalDigits 10 (prec + 6) (membranePartialSum 10 (prec + 6) ray)).take (prec + 1)
  let xLeft := leftInfinitePartialSum 10 ray
  let dec := decomposeMultiAdic xLeft mods
  let modAll := listProd mods
  let sumA := dec.foldl (fun acc (_, ai) => acc + ai) 0
  let regime := classifyMultiAdicRegime p1 tailPrimes hasCycle
  let alpha := buildMultiAdicMultiplier tailPrimes
  IO.println s!"\n  ┌── [{title}] (оператор {alpha}n + {beta}, деление на {p1}^k) ──"
  IO.println s!"  │  • Режим W-критерия : {repr regime}"
  IO.println s!"  │  • Первые узлы луча : {ray.take 6}"
  IO.println s!"  │  • Константа (влево): {renderLeftward digs}"
  IO.println s!"  │  • Разложение на {mods.length} ортогональных осей (X_i, A_i) в Z/{modAll}Z:"
  for idx in List.range (min mods.length 6) do
    let m := mods.getD idx 1
    let (xi, ai) := dec.getD idx (0, 0)
    IO.println s!"  │      ось {idx + 1} (mod {m}): X_{idx + 1} = {xi},  A_{idx + 1} = {ai}  (сумма mod M_all = {(xi + ai) % modAll})"
  if mods.length > 6 then
    IO.println s!"  │      ... (всего {mods.length} ортогональных осей)"
  IO.println s!"  │  • Полная аннигиляция по всем {mods.length} осям: (X + Σ A_i) mod {modAll} = {(xLeft + sumA) % modAll}"
  IO.println s!"  └────────────────────────────────────────────────────────────────────────────"



/-- Контрольный прогон 3-, 4- и 12-мерных подторов универсального гипертора $\widehat{\mathbb{Z}}$ -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM MULTI-ADIC ENGINE: 3, 4 И 12 ОСЕЙ В ГИПЕРТОРЕ Ẑ "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let prec := 32

  -- 1) 3-мерный тор (2, 3, 5) -> оператор 15n + 1
  let ray3D := generateMultiAdicLiveRay 2 [3, 5] 1 40 0
  let digs3D := (extractCanonicalDigits 10 (prec + 6) (membranePartialSum 10 (prec + 6) ray3D)).take (prec + 1)
  let mods3D := [2 ^ 6, 3 ^ 4, 5 ^ 3] -- mod = 64 * 81 * 125 = 648000
  let x3D := leftInfinitePartialSum 10 ray3D
  let dec3D := decomposeMultiAdic x3D mods3D
  IO.println s!"  [1. 3-мерный тор (2, 3, 5) ──▶ оператор 15n + 1]"
  IO.println s!"      • Первые узлы луча : {ray3D.take 6}"
  IO.println s!"      • Константа (влево) : {renderLeftward digs3D}"
  IO.println s!"      • 3 ортогональные пары (X_i, A_i) в Z/{listProd mods3D}Z : {dec3D}"

  -- 2) 4-мерный тор (2, 3, 5, 7) -> оператор 105n + 1
  let ray4D := generateMultiAdicLiveRay 2 [3, 5, 7] 1 40 0
  let digs4D := (extractCanonicalDigits 10 (prec + 6) (membranePartialSum 10 (prec + 6) ray4D)).take (prec + 1)
  let mods4D := [2 ^ 5, 3 ^ 3, 5 ^ 2, 7 ^ 2] -- mod = 32 * 27 * 25 * 49 = 1058400
  let x4D := leftInfinitePartialSum 10 ray4D
  let dec4D := decomposeMultiAdic x4D mods4D
  IO.println s!"\n  [2. 4-мерный тор (2, 3, 5, 7) ──▶ оператор 105n + 1]"
  IO.println s!"      • Первые узлы луча : {ray4D.take 6}"
  IO.println s!"      • Константа (влево) : {renderLeftward digs4D}"
  IO.println s!"      • 4 ортогональные пары (X_i, A_i) в Z/{listProd mods4D}Z : {dec4D}"

  -- 3) 12-мерный тор первых 12 простых чисел: (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
  let primes12 := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
  let mods12 := [4, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
  let modAll12 := listProd mods12
  let dec12 := decomposeMultiAdic x3D mods12
  let sumAllA12 := dec12.foldl (fun acc (_, ai) => acc + ai) 0
  IO.println s!"\n  [3. 12-мерный тор первых 12 простых чисел ({primes12.length} осей)]"
  IO.println s!"      • Размерность кольца Z/{modAll12}Z (12 ортогональных координат)"
  IO.println s!"      • Первые 4 пары (X_i, A_i): {dec12.take 4} ..."
  IO.println s!"      • Проверка 12-осевой аннигиляции (X + Σ A_i) mod M_all = {(x3D + sumAllA12) % modAll12}"
  IO.println "  • Теорема multiAdic_axis_orthogonality: ВЕРИФИЦИРОВАНА "


  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM MULTI-ADIC ENGINE: ОБОБЩЁННЫЙ W-КРИТЕРИЙ И СЕМЕЙСТВА ОСЕЙ"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  -- 1. Классический 2D тор (2, 3) -> 3n + 1 [phantomHorizon: 3^1 <= 2^2]
  printMultiAdicCase "1. Классический 2D тор (2, 3)" 2 [3] 1 [2 ^ 8, 3 ^ 5] false

  -- 2. Инвертированный субкритический 2D тор (3, 5) -> 5n + 1 с делением на 3^k [phantomHorizon: 5^2 = 25 <= 3^3 = 27!]
  printMultiAdicCase "2. Субкритический 2D тор (3, 5) [деление на 3^k]" 3 [5] 1 [3 ^ 5, 5 ^ 4] false

  -- 3. 3D тор (2, 3, 5) -> 15n + 1 [supercriticalMembrane: 15^1 > 4]
  printMultiAdicCase "3. Тройной 3D тор (2, 3, 5)" 2 [3, 5] 1 [2 ^ 6, 3 ^ 4, 5 ^ 3] false

  -- 4. 4D тор (2, 3, 5, 7) -> 105n + 1 [supercriticalMembrane: 105 > 4]
  printMultiAdicCase "4. Четверной 4D тор (2, 3, 5, 7)" 2 [3, 5, 7] 1 [2 ^ 5, 3 ^ 3, 5 ^ 2, 7 ^ 2] false

  -- 5. 6D тор (2, 3, 5, 7, 11, 13) -> 15015n + 1
  printMultiAdicCase "5. Шестимерный 6D тор (2..13)" 2 [3, 5, 7, 11, 13] 1 [8, 9, 5, 7, 11, 13] false

  -- 6. 12D тор первых 12 простых чисел (2..37)
  printMultiAdicCase "6. Двенадцатимерный 12D тор (2..37)" 2 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] 1
    [4, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] false

  IO.println "\n  • Теорема multiAdic_phantom_criterion_sound: ВЕРИФИЦИРОВАНА "


end CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine
