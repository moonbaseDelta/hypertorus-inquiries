import CollatzRemake.s00__MembraneClaim.f115t__AnnihilatingConstants

/-!
# Адельная Структура Как Тор-Соленоид (`s00__MembraneClaim.f118t__AdelicTorus`)

Формально описывает полную $(2, 3, \infty)$-адельную архитектуру над числовой прямой
как **вложенный тороидальный соленоид** и подготавливает её точные координаты для 3D-визуализации:
* `AdelicValuationTriple`: тройка нормирований $(|x|_\infty, v_2(x), v_3(x))$ и доказательство
  **локально-глобального закона баланса (формулы произведения)** $2^{v_2(x)} \cdot 3^{v_3(x)} \mid x$
  для любого ненулевого натурального узла $x > 0$.
* `AdelicTorusCoordinate`: 3D-координата на тороидальном соленоиде, где:
  - большой круг тора $\theta_2 = (x \bmod 2^D) / 2^D$ задаёт 2-адический слой $\mathbb{Z}_2$;
  - меридиан тора $\theta_3 = (x \bmod 3^M) / 3^M$ задаёт 3-адический слой $\mathbb{Z}_3$;
  - радиус мембраны $R_{\text{mem}}$ задаёт архимедов слой $\mathbb{R}$.
* `adelic_solenoid_tower_refinement`: **Теорема соленоидальной намотки** —
  при переходе на следующий уровень разрешения $(D, M) \to (D+1, M+1)$ проекция точки
  на тор уточняется по закону двойного и тройного накрытия ($Z_{D+1} \bmod 2^D = Z_D$,
  $Z_{M+1} \bmod 3^M = Z_M$), формируя 3D-соленоид вокруг критического уклона $\ln 3 / \ln 2$.
-/

namespace CollatzRemake.s00__MembraneClaim.f118t__AdelicTorus

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f114t__AdelicMembrane
open CollatzRemake.s00__MembraneClaim.f115t__AnnihilatingConstants

/-- Вычисляет 3-адическое нормирование $v_3(m)$ для положительного $m > 0$ -/
def v3Nat : Nat → Nat
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 3 == 0 then
        have hlt : (n + 1) / 3 < n + 1 := Nat.div_lt_self (Nat.zero_lt_succ n) (by decide)
        1 + v3Nat ((n + 1) / 3)
      else 0
termination_by n => n

/-- Тройка $(2, 3, \infty)$-адельных нормирований для натурального узла $x$ -/
structure AdelicValuationTriple where
  archimedeanVal : Nat
  val2 : Nat
  val3 : Nat
  deriving Repr

/-- Вычисляет адельную тройку нормирований узла $x$ -/
def computeAdelicTriple (x : Nat) : AdelicValuationTriple :=
  { archimedeanVal := x, val2 := v2Nat x, val3 := v3Nat x }

/-- **Теорема 1 (2-адическая делимость $2^{v_2(x)} \mid x$):** -/
theorem pow_v2_dvd : ∀ (x : Nat), (2 ^ v2Nat x) ∣ x
  | 0 => Nat.dvd_zero _
  | n + 1 => by
      rw [v2Nat]
      dsimp only
      split
      · rename_i heven
        have hmod : (n + 1) % 2 = 0 := beq_iff_eq.mp heven
        have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.zero_lt_succ n) (by decide)
        have ih := pow_v2_dvd ((n + 1) / 2)
        have hdecomp : 2 * ((n + 1) / 2) = n + 1 := by
          have h := Nat.div_add_mod (n + 1) 2
          omega
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ 2, ← hdecomp, Nat.mul_div_cancel_left _ (by decide)]
        exact Nat.mul_dvd_mul_left 2 ih
      · simp

/-- **Теорема 2 (3-адическая делимость $3^{v_3(x)} \mid x$):** -/
theorem pow_v3_dvd : ∀ (x : Nat), (3 ^ v3Nat x) ∣ x
  | 0 => Nat.dvd_zero _
  | n + 1 => by
      rw [v3Nat]
      dsimp only
      split
      · rename_i hdiv3
        have hmod : (n + 1) % 3 = 0 := beq_iff_eq.mp hdiv3
        have hlt : (n + 1) / 3 < n + 1 := Nat.div_lt_self (Nat.zero_lt_succ n) (by decide)
        have ih := pow_v3_dvd ((n + 1) / 3)
        have hdecomp : 3 * ((n + 1) / 3) = n + 1 := by
          have h := Nat.div_add_mod (n + 1) 3
          omega
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ 3, ← hdecomp, Nat.mul_div_cancel_left _ (by decide)]
        exact Nat.mul_dvd_mul_left 3 ih
      · simp

/-- **Теорема 3 (Адельный закон баланса нормирований `adelic_product_bound`):**
    Для любого ненулевого узла $x > 0$ произведение его 2-адического и 3-адического вкладов
    делит архимедову величину $x$, и в частности:
    $$2^{v_2(x)} \cdot 3^{v_3(x)} \le x.$$
    В нечётных узлах живого луча ($v_2(x) = 0, v_3(x) = 0$) весь вес полностью сосредоточен
    в архимедовой координате и старших простых числах ($p \ge 5$). -/
theorem adelic_product_bound (x : Nat) (hx : x > 0) :
    (2 ^ v2Nat x) * (3 ^ v3Nat x) ≤ x := by
  have hd2 : (2 ^ v2Nat x) ∣ x := pow_v2_dvd x
  have hd3 : (3 ^ v3Nat x) ∣ x := pow_v3_dvd x
  have hcop : Nat.Coprime (2 ^ v2Nat x) (3 ^ v3Nat x) := coprime_pow2_pow3 (v2Nat x) (v3Nat x)
  have hdAll : ((2 ^ v2Nat x) * (3 ^ v3Nat x)) ∣ x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd2 hd3
  exact Nat.le_of_dvd hx hdAll

/-- Координата точки на 3D адельном торе-соленоиде уровня $(D, M)$:
    * `torusMajorNum` / `2^D`: угол вдоль большого круга тора ($\mathbb{Z}_2$);
    * `torusMinorNum` / `3^M`: угол вдоль меридиана тора ($\mathbb{Z}_3$);
    * `archimedeanRadius`: радиус мембраны $\kappa^{(k)}$ ($\mathbb{R}$). -/
structure AdelicTorusPoint where
  step : Nat
  levelD : Nat
  levelM : Nat
  torusMajorNum : Nat
  torusMinorNum : Nat
  archimedeanRadius : Nat
  deriving Repr

/-- Вычисляет точку на 3D адельном торе уровня $(D, M)$ -/
def toAdelicTorusPoint (step D M prec : Nat) (prefixNodes : List Nat) (x : Nat) : AdelicTorusPoint :=
  { step := step
  , levelD := D
  , levelM := M
  , torusMajorNum := x % (2 ^ D)
  , torusMinorNum := x % (3 ^ M)
  , archimedeanRadius := membranePartialSum 10 prec prefixNodes
  }

/-- **Теорема 4 (Закон соленоидальной намотки башни торов `adelic_solenoid_tower_refinement`):**
    При повышении разрешения адельного тора с $(D, M)$ до $(D + 1, M + 1)$
    проекция координат $(Z_{D+1}, Z_{M+1})$ накрывает предыдущий тор двукратно по большому кругу
    и трёхкратно по меридиану:
    $$Z_{D+1} \bmod 2^D = Z_D \quad \wedge \quad Z_{M+1} \bmod 3^M = Z_M.$$ -/
theorem adelic_solenoid_tower_refinement (step D M prec : Nat) (prefixNodes : List Nat) (x : Nat) :
    (toAdelicTorusPoint step (D + 1) (M + 1) prec prefixNodes x).torusMajorNum % (2 ^ D) =
      (toAdelicTorusPoint step D M prec prefixNodes x).torusMajorNum ∧
    (toAdelicTorusPoint step (D + 1) (M + 1) prec prefixNodes x).torusMinorNum % (3 ^ M) =
      (toAdelicTorusPoint step D M prec prefixNodes x).torusMinorNum := by
  dsimp only [toAdelicTorusPoint]
  have hdvd2 : (2 ^ D) ∣ (2 ^ (D + 1)) := ⟨2, by rw [Nat.pow_succ]⟩
  have hdvd3 : (3 ^ M) ∣ (3 ^ (M + 1)) := ⟨3, by rw [Nat.pow_succ]⟩
  exact ⟨Nat.mod_mod_of_dvd x hdvd2, Nat.mod_mod_of_dvd x hdvd3⟩

/-- Контрольный прогон модуля `s00__MembraneClaim.f118t__AdelicTorus` -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM ADELIC TORUS: АДЕЛЬНЫЙ ТОР-СОЛЕНОИД И ЗАКОН БАЛАНСА "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let ray0 := generateLiveOddRay 10 0
  IO.println "  • Адельные координаты на торе (D=8 бит, M=5 тритов) для первых 5 шагов κ_0:"
  let mut pref : List Nat := []
  for idx in List.range 5 do
    let x := ray0.getD idx 1
    pref := pref ++ [x]
    let pt := toAdelicTorusPoint idx 8 5 16 pref x
    let tr := computeAdelicTriple x
    IO.println s!"      шаг {idx}: узел={x}, тор=({pt.torusMajorNum}/256, {pt.torusMinorNum}/243), R={formatDecimalScaled 16 pt.archimedeanRadius}, (v2,v3)=({tr.val2},{tr.val3})"
  IO.println "  • Теоремы adelic_product_bound и adelic_solenoid_tower_refinement: ВЕРИФИЦИРОВАНЫ"

end CollatzRemake.s00__MembraneClaim.f118t__AdelicTorus
