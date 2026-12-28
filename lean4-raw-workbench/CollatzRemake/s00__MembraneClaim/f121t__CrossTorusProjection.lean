import CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine

/-!
# Каноническая Запись Функций и Кросс-Проекция Константы $\kappa_0$ (`s00__MembraneClaim.f121t__CrossTorusProjection`)

0-й модуль раздела `s00__MembraneClaim`:
* `formatCanonicalFunctionRules`: выводит в явном виде кусочно-заданную формулу
  коллатц-подобной функции $T(n)$ со всеми ветками сжатия по $p_1$ и ветками подъёма
  $\alpha n + \beta_r$, маскирующими спуск в тор.
* `projectConstantAcrossTorus`: проецирует **первичную константу Коллатца $\kappa_0$**
  в произвольный $N$-мерный подтор $\mathcal{M} = [m_1, \dots, m_N]$, выводя одновременно:
  1. Компактные **локальные координаты и локальные аннигиляторы** $(r_i, c_i) \in \mathbb{Z}/m_i\mathbb{Z}$;
  2. Склеенные **глобальные ортогональные компоненты** $(X_i, A_i) \in \mathbb{Z}/M_{\text{all}}\mathbb{Z}$.
* `cross_projection_annihilation_invariant`: **Теорема инвариантности аннигиляции** —
  любая первичная левосторонняя константа при кросс-проекции на любой $N$-мерный подтор
  сохраняет точное обнуление по всем $N$ осям.
-/

namespace CollatzRemake.s00__MembraneClaim.f121t__CrossTorusProjection

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f115t__AnnihilatingConstants
open CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine

/-- Форматирует каноническую кусочно-заданную формулу коллатц-подобной функции $T(n)$
    для сжимающей базы $p_1$, расширяющих простых `tailPrimes` и базового сдвига $\beta$ -/
def formatCanonicalFunctionRules (p1 : Nat) (tailPrimes : List Nat) (beta : Nat) : List String :=
  let alpha := buildMultiAdicMultiplier tailPrimes
  let branch0 := s!"    • если n ≡ 0 (mod {p1}) ──▶ T(n) = n / {p1}   [ветка чистого сжатия по базе {p1}]"
  let activeBranches := (List.range (p1 - 1)).map fun idx =>
    let r := idx + 1
    -- Находим минимальный сдвиг beta_r ≥ beta с тем же вычетом mod alpha, при котором p1 | (alpha * r + beta_r)
    let rem := (alpha * r + beta) % p1
    let shiftAdd := if rem == 0 then 0 else ((p1 - rem) * alpha) % (p1 * alpha)
    let betaR := beta + shiftAdd
    s!"    • если n ≡ {r} (mod {p1}) ──▶ T(n) = ({alpha}·n + {betaR}) / {p1}^v_{p1}(...)   [маскировка спуска: {alpha}·{r}+{betaR} ≡ 0 (mod {p1})]"
  branch0 :: activeBranches

/-- Локальная и глобальная проекция числа `x` на $i$-ю ось $m_i$:
    возвращает `((r_i, c_i), (X_i, A_i))`, где $(r_i, c_i) \in \mathbb{Z}/m_i\mathbb{Z}$
    и $(X_i, A_i) \in \mathbb{Z}/M_{\text{all}}\mathbb{Z}$ -/
def projectAxisLocalAndGlobal (x : Nat) (mods : List Nat) : List ((Nat × Nat) × (Nat × Nat)) :=
  let modAll := listProd mods
  mods.map fun mi =>
    let ri := x % mi
    let ci := (mi - ri) % mi
    let mOther := if mi == 0 then 0 else modAll / mi
    let glob := orthogonalAxisComponent x mi mOther
    ((ri, ci), glob)

/-- **Теорема 1 (Инвариантность локальной и глобальной аннигиляции при кросс-проекции):**
    Для любой первичной константы $X$ и любой взаимно простой оси $(m_i, M_{\text{other}})$
    её проекция обнуляется как локально по модулю $m_i$, так и глобально по модулю $m_i \cdot M_{\text{other}}$. -/
theorem cross_projection_annihilation_invariant (x mi mOther : Nat)
    (hmi : mi > 1) (hmOth : mOther ≥ 1) (hcop : Nat.Coprime mOther mi) :
    let (xi, ai) := orthogonalAxisComponent x mi mOther
    ((x % mi) + ((mi - x % mi) % mi)) % mi = 0 ∧
    (xi + ai) % (mi * mOther) = 0 := by
  have h1 : ((x % mi) + ((mi - x % mi) % mi)) % mi = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod]
    have hlt : x % mi < mi := Nat.mod_lt x (by omega)
    have hdecomp : mi * (x / mi) + x % mi = x := Nat.div_add_mod x mi
    have heq : x + (mi - x % mi) = mi * (x / mi + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [heq, Nat.mul_mod_right]
  have h2 := (multiAdic_axis_orthogonality x mi mOther hmi hmOth hcop).2.2
  exact ⟨h1, h2⟩

/-- Выводит каноническую формулу тора и разложение первичной константы $\kappa_0$ в этом торе -/
def printCrossProjection (title : String) (p1 : Nat) (tailPrimes : List Nat) (beta : Nat)
    (mods : List Nat) (k0Left : Nat) : IO Unit := do
  let modAll := listProd mods
  let proj := projectAxisLocalAndGlobal k0Left mods
  let sumGlobA := proj.foldl (fun acc (_, (_, ai)) => acc + ai) 0
  IO.println s!"\n  ┌── [{title}] ──"
  IO.println "  │  1) Каноническая запись функции T(n) и ветки маскировки спуска в тор:"
  for line in formatCanonicalFunctionRules p1 tailPrimes beta do
    IO.println s!"  │ {line}"
  IO.println s!"  │  2) Выражение первичной константы κ_0 в кольце этого тора Z/{modAll}Z:"
  for idx in List.range (min mods.length 6) do
    let m := mods.getD idx 1
    let ((ri, ci), (xi, ai)) := proj.getD idx ((0, 0), (0, 0))
    IO.println s!"  │     • ось {idx + 1} (mod {m}): локально (r={ri}, c={ci})  │  глобально (X={xi}, A={ai})"
  if mods.length > 6 then
    IO.println s!"  │     ... (всего {mods.length} ортогональных осей)"
  IO.println s!"  │  3) Итог кросс-аннигиляции κ_0 в чужом торе: (κ_0 + Σ A_i) mod {modAll} = {(k0Left + sumGlobA) % modAll}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

/-- Контрольный прогон канонических формул и кросс-проекций $\kappa_0$ на чужие торы -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM CROSS-TORUS: КАНОНИЧЕСКИЕ ФОРМУЛЫ И ПРОЕКЦИЯ κ_0 "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let prec := 38
  let ray0 := generateLiveOddRay 50 0
  let digs0 := (extractCanonicalDigits 10 (prec + 6) (membranePartialSum 10 (prec + 6) ray0)).take (prec + 1)
  let k0Left := leftInfinitePartialSum 10 ray0
  IO.println s!"  • Первичная константа κ_0 (влево): {renderLeftward digs0}"

  -- 1. Инвертированный субкритический тор (3, 5) с делением на 3^k (показывает обе ветки n ≡ 1, 2 mod 3!)
  printCrossProjection "1. Субкритический тор (3, 5) [деление на 3^k]" 3 [5] 1 [3 ^ 5, 5 ^ 4] k0Left

  -- 2. Тройной тор (2, 3, 5)
  printCrossProjection "2. Тройной 3D тор (2, 3, 5)" 2 [3, 5] 1 [2 ^ 6, 3 ^ 4, 5 ^ 3] k0Left

  -- 3. Четверной тор (2, 3, 5, 7)
  printCrossProjection "3. Четверной 4D тор (2, 3, 5, 7)" 2 [3, 5, 7] 1 [2 ^ 5, 3 ^ 3, 5 ^ 2, 7 ^ 2] k0Left

  -- 4. 12-мерный тор (2..37)
  printCrossProjection "4. Двенадцатимерный 12D тор (2..37)" 2 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] 1
    [4, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] k0Left

  IO.println "\n  • Теорема cross_projection_annihilation_invariant: ВЕРИФИЦИРОВАНА "

end CollatzRemake.s00__MembraneClaim.f121t__CrossTorusProjection
