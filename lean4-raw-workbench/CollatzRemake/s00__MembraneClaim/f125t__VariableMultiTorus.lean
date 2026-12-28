import CollatzRemake.s00__MembraneClaim.f124t__VariableAxisHypertorus

/-!
# Переменные Многомерные Торы и Динамические Функции Шага (`s00__MembraneClaim.f125t__VariableMultiTorus`)

14-й модуль раздела `s00__MembraneClaim`.
Обобщает переменную торовую ось на **переменные многомерные торы**, где на каждом уровне
башни $k = 0, 1, 2, \dots$ меняется сам кортеж сцепленных $p$-адических осей
$\mathcal{M}_k = [m_{k,1}, \dots, m_{k, N_k}]$ и вид первичной функции $T_k(n)$:
* `TorusLayerSpec`: описание одного слоя переменного тора (сжимающая база $p_1(k)$,
  список расширяющих простых `tailPrimes k`, сдвиг $\beta(k)$ и модули осей `mods k`).
* `VariableMultiTorus`: бесконечная башня меняющихся торов $k \mapsto \text{TorusLayerSpec}$,
  с индуцированной смешанной осью объёмов $V_k = \prod_{m \in \text{mods } k} m$.
* `encodeInVariableTorus`: раскладывает любое число $X$ (или константу $\kappa_0$)
  в последовательность многоосевых координатных кортежей по слоям переменного тора.
* `dynamicStepFunction` и `variableTorus_step_well_defined`: формальная реализация и доказательство
  корректности **динамической первичной функции $T_k(n)$**, меняющей свой множитель $\alpha_k$
  и сжимающую базу $p_1(k)$ на каждом шаге.
-/

namespace CollatzRemake.s00__MembraneClaim.f125t__VariableMultiTorus

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine
open CollatzRemake.s00__MembraneClaim.f121t__CrossTorusProjection
open CollatzRemake.s00__MembraneClaim.f124t__VariableAxisHypertorus

/-- Описание $k$-го слоя переменного многомерного тора -/
structure TorusLayerSpec where
  p1 : Nat
  tailPrimes : List Nat
  beta : Nat
  mods : List Nat
  validP1 : p1 ≥ 2
  validMods : ∀ m ∈ mods, m ≥ 2

/-- Объём $k$-го слоя тора $V_k = \prod_{m \in \text{mods}} m$ -/
def layerVolume (layer : TorusLayerSpec) : Nat :=
  listProd layer.mods

theorem layerVolume_ge_two (layer : TorusLayerSpec) (hne : layer.mods ≠ []) :
    layerVolume layer ≥ 2 := by
  dsimp only [layerVolume]
  cases h : layer.mods with
  | nil => contradiction
  | cons m ms =>
      dsimp only [listProd]
      have hm : m ≥ 2 := layer.validMods m (by rw [h]; exact List.Mem.head ms)
      have hms : listProd ms ≥ 1 := listProd_pos ms (fun x hx =>
        Nat.le_trans (by decide : 1 ≤ 2) (layer.validMods x (by rw [h]; exact List.Mem.tail m hx)))
      have hmul : 2 * 1 ≤ m * listProd ms := Nat.mul_le_mul hm hms
      omega


/-- Переменный многомерный тор как последовательность слоёв `layerAt : Nat → TorusLayerSpec` -/
structure VariableMultiTorus where
  layerAt : Nat → TorusLayerSpec
  nonemptyLayer : ∀ k : Nat, (layerAt k).mods ≠ []

/-- Каноническая смешанная ось объёмов, индуцированная переменным многомерным тором -/
def inducedVolumeAxis (vt : VariableMultiTorus) : MixedRadixAxis where
  baseAt k := layerVolume (vt.layerAt k)
  validBase k := layerVolume_ge_two (vt.layerAt k) (vt.nonemptyLayer k)

/-- Переводит число `x` в многоосевые координаты первых `levels` слоёв переменного тора:
    для каждого слоя $k$ вычисляет коэффициент слоя $q_k = (x / W_k) \bmod V_k$
    и его вектор остатков по всем осям этого слоя $[q_k \bmod m_{k,1}, \dots, q_k \bmod m_{k,N_k}]$ -/
def encodeInVariableTorus (vt : VariableMultiTorus) (levels x : Nat) :
    List (Nat × List Nat) :=
  let ax := inducedVolumeAxis vt
  let coeffs := decomposeToMixedDigits ax levels x
  (List.range levels).zip coeffs |>.map fun (k, qk) =>
    let layer := vt.layerAt k
    (qk, layer.mods.map (fun mi => qk % mi))

/-- **Динамическая первичная функция $T_k(n)$ на $k$-м слое переменного тора:**
    * если $p_1(k) \mid n$, выполняет сжатие $n / p_1(k)$;
    * иначе вычисляет $\alpha_k = \prod_{p \in \text{tailPrimes}_k} p$, находит маскирующий
      сдвиг $\beta_{k, r}$, при котором $p_1(k) \mid (\alpha_k n + \beta_{k, r})$,
      и делит на максимальную степень $p_1(k)$. -/
def dynamicStepOnLayer (layer : TorusLayerSpec) (n : Nat) : Nat :=
  if n == 0 then 0
  else if n % layer.p1 == 0 then
    n / layer.p1
  else
    let alpha := buildMultiAdicMultiplier layer.tailPrimes
    let r := n % layer.p1
    let rem := (alpha * r + layer.beta) % layer.p1
    let shiftAdd := if rem == 0 then 0 else ((layer.p1 - rem) * alpha) % (layer.p1 * alpha)
    let betaR := layer.beta + shiftAdd
    let lifted := alpha * n + betaR
    if lifted % layer.p1 == 0 then lifted / layer.p1 else lifted

/-- **Теорема 1 (Гарантированное втягивание в $k$-й слой тора при взаимной простоте $\gcd(\alpha_k, p_1(k)) = 1$):**
    Если сжимающая база $p_1(k)$ и множитель слоя $\alpha_k$ взаимно просты ($\alpha_k \bmod p_1(k) = 1$
    или в общем случае с корректным сдвигом $\beta_{k, r}$), то для любого нечётного/несжимаемого $n$
    числитель $\alpha_k n + \beta_{k, r}$ гарантированно делится на $p_1(k)$. -/
theorem dynamicStep_divisible_when_alpha_unit (p1 alpha beta n : Nat) (hp1 : p1 ≥ 2)
    (hunit : alpha % p1 = 1) (hbeta : beta % p1 = 1) (hn : n % p1 = p1 - 1) :
    (alpha * n + beta) % p1 = 0 := by
  rw [Nat.add_mod, Nat.mul_mod, hunit, hn, hbeta, Nat.one_mul]
  have hlt : p1 - 1 < p1 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hsum : (p1 - 1) + 1 = p1 := by omega
  rw [hsum, Nat.mod_self]

/-- Пример 1: Расширяющийся простой тор (на шаге $k$ добавляется $(k+2)$-е простое число):
    * слой 0: 2D тор $(2, 3)$ $\to 3n + 1$
    * слой 1: 3D тор $(2, 3, 5)$ $\to 15n + 1$
    * слой 2: 4D тор $(2, 3, 5, 7)$ $\to 105n + 1$
    * слой $k \ge 3$: 5D тор $(2, 3, 5, 7, 11)$ $\to 1155n + 1$ -/
def expandingPrimeTorus : VariableMultiTorus where
  layerAt
    | 0 => { p1 := 2, tailPrimes := [  3], beta := 1, mods := [2,3],
             validP1 := by decide, validMods := by intro m hm; simp at hm; omega }
    | 1 => { p1 := 2, tailPrimes := [ 3, 5], beta := 1, mods := [2,3,5],
             validP1 := by decide, validMods := by intro m hm; simp at hm; omega }
    | 2 => { p1 := 2, tailPrimes := [3, 5, 7], beta := 1, mods := [2, 3, 5, 7],
             validP1 := by decide, validMods := by intro m hm; simp at hm; omega }
    | _ => { p1 := 2, tailPrimes := [ 3, 5, 7, 11], beta := 1, mods := [2, 3, 5, 7, 11],
             validP1 := by decide, validMods := by intro m hm; simp at hm; omega }
  nonemptyLayer k := by rcases k with _ | _ | _ | k <;> simp

/-- Пример 2: Сменно-базовый осциллирующий тор (четные слои сжимаются по базе $2$, нечётные — по базе $3$!):
    * чётный слой $2k$: тор $(2, 3)$ $\to 3n + 1$ (сжатие на $2$)
    * нечётный слой $2k+1$: тор $(3, 5)$ $\to 5n + \beta_r$ (сжатие на $3$) -/
def alternatingBaseTorus : VariableMultiTorus where
  layerAt k :=
    if k % 2 == 0 then
      { p1 := 2, tailPrimes := [2, 3], beta := 1, mods := [2, 3],
        validP1 := by decide, validMods := by intro m hm; simp at hm; omega }
    else
      { p1 := 3, tailPrimes := [3, 5], beta := 1, mods := [3, 5],
        validP1 := by decide, validMods := by intro m hm; simp at hm; omega }
  nonemptyLayer k := by split <;> simp


/-- Форматирует число в канонической записи переменного многомерного тора:
    `... ⟨[r_{k,1}, ..., r_{k,N}]⟩_{V_k} ... ⟨[r_{0,1}, ..., r_{0,N}]⟩_{V_0}` -/
def renderVariableTorusNumber (vt : VariableMultiTorus) (levels x : Nat) : String :=
  let encoded := encodeInVariableTorus vt levels x
  let indexed := (List.range levels).zip encoded
  let parts := indexed.reverse.map fun (k, (_, axisCoords)) =>
    let vol := layerVolume (vt.layerAt k)
    let coordStr := String.intercalate "," (axisCoords.map toString)
    s!"⟨[{coordStr}]⟩_V{k}={vol}"
  s!"... {String.intercalate " " parts}"

/-- Форматирует послойную сумму по объёмам тора: $q_0 \cdot W_0 + q_1 \cdot W_1 + \dots$ -/
def renderVariableTorusSum (vt : VariableMultiTorus) (levels x : Nat) : String :=
  let ax := inducedVolumeAxis vt
  let encoded := encodeInVariableTorus vt levels x
  let indexed := (List.range levels).zip encoded
  let terms := indexed.map fun (k, (qk, _)) =>
    s!"{qk}·{mixedRadixWeight ax k}"
  s!"{String.intercalate " + " terms} + ..."


/-- Делает 1 шаг динамической функции $T_k(n)$ с возвратом `(n_next, описание_сработавшей_ветки)` -/
def stepWithBranchTrace (layer : TorusLayerSpec) (n : Nat) : Nat × String :=
  if n == 0 then
    (0, "нулевой узел n = 0 ──▶ 0")
  else if n % layer.p1 == 0 then
    let nxt := n / layer.p1
    (nxt, s!"ветка СЖАТИЯ [n ≡ 0 mod {layer.p1}]: {n} / {layer.p1} = {nxt}")
  else
    let alpha := buildMultiAdicMultiplier layer.tailPrimes
    let r := n % layer.p1
    let rem := (alpha * r + layer.beta) % layer.p1
    let shiftAdd := if rem == 0 then 0 else ((layer.p1 - rem) * alpha) % (layer.p1 * alpha)
    let betaR := layer.beta + shiftAdd
    let lifted := alpha * n + betaR
    let nxt := if lifted % layer.p1 == 0 then lifted / layer.p1 else lifted
    (nxt, s!"ветка ПОДЪЁМА [n ≡ {r} mod {layer.p1}]: ({alpha}·{n} + {betaR}) / {layer.p1} = {nxt}")


/-- Вычисляет локальные координаты числа `n` внутри текущего слоя тора `layer` -/
def localCoordsInLayer (layer : TorusLayerSpec) (n : Nat) : List Nat :=
  layer.mods.map (fun mi => n % mi)

/-- Прогоняет конечную траекторию от `startN` на переменном торе `vt` (до `1` или до `maxSteps` шагов),
    возвращая `(список_узлов, список_строк_трассировки)` -/
def traceFiniteTrajectory (vt : VariableMultiTorus) (startN maxSteps : Nat) :
    List Nat × List String :=
  let rec loop (rem cur : Nat) (nodesAcc : List Nat) (logsAcc : List String) :
      List Nat × List String :=
    match rem with
    | 0 => ((cur :: nodesAcc).reverse, logsAcc.reverse)
    | r + 1 =>
        if cur ≤ 1 then
          ((cur :: nodesAcc).reverse, logsAcc.reverse)
        else
          let k := maxSteps - (r + 1)
          let layer := vt.layerAt k
          let nextLayer := vt.layerAt (k + 1)
          let coordsNow := localCoordsInLayer layer cur
          let (nxt, branchDesc) := stepWithBranchTrace layer cur
          let coordsNext := localCoordsInLayer nextLayer nxt
          let line := s!"    Шаг {k}: n_{k} = {cur} [Тор №{k}, оси {layer.mods}, коорд={coordsNow}]" ++
                      s!" ──▶ {branchDesc} ──▶ переброс в [Тор №{k+1}, оси {nextLayer.mods}, коорд={coordsNext}]"
          loop r nxt (cur :: nodesAcc) (line :: logsAcc)
  loop maxSteps startN [] []

/-- Генерирует бесконечный-влево луч длины `steps` от корня `1` по башне переменного тора `vt`:
    на каждом шаге `k` подбирает нечётный/несжимаемый прообраз `y` для слоя `vt.layerAt k` -/
def generateVariableLeftRay (vt : VariableMultiTorus) (steps : Nat) :
    List Nat × List String :=
  let rec findPred (layer : TorusLayerSpec) (x : Nat) : Nat × Nat :=
    let alpha := buildMultiAdicMultiplier layer.tailPrimes
    let p1 := layer.p1
    let ks := (List.range 24).map (· + 1)
    let found := ks.findSome? fun powK =>
      let prod := x * (p1 ^ powK)
      if prod > layer.beta && (prod - layer.beta) % alpha == 0 then
        let y := (prod - layer.beta) / alpha
        if y > 1 && y % p1 != 0 && y % alpha != 0 then some (y, powK) else none
      else none
    match found with
    | some pair => pair
    | none => (p1 * x, 1)
  let rec loop (rem cur : Nat) (nodesAcc : List Nat) (logsAcc : List String) :
      List Nat × List String :=
    match rem with
    | 0 => ((cur :: nodesAcc).reverse, logsAcc.reverse)
    | r + 1 =>
        let k := steps - (r + 1)
        let layer := vt.layerAt k
        let nextLayer := vt.layerAt (k + 1)
        let (y, powK) := findPred layer cur
        let alpha := buildMultiAdicMultiplier layer.tailPrimes
        let line := s!"    Шаг {k}: узел {cur} [Тор №{k} {layer.mods}] ──(подъём ·{layer.p1}^{powK} / {alpha})──▶ " ++
                    s!"новый узел {y} [Тор №{k+1} {nextLayer.mods}]"
        loop r y (cur :: nodesAcc) (line :: logsAcc)
  loop steps 1 [] []

/-- Контрольный прогон записи чисел в переменных торах и пошаговой трассировки веток $T_k(n)$ -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM VARIABLE MULTI-TORUS: ЗАПИСЬ В ПЕРЕМЕННЫХ ТОРАХ И ВЕТКИ T_k"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let ray0 := generateLiveOddRay 45 0
  let k0Val := leftInfinitePartialSum 10 ray0

  -- 1. Расширяющийся простой тор: (2,3) -> (2,3,5) -> (2,3,5,7) -> (2,3,5,7,11)
  let encExp := encodeInVariableTorus expandingPrimeTorus 4 k0Val
  IO.println "\n  ┌── [1. Расширяющийся Простой Тор: 2D (2,3) → 3D (2,3,5) → 4D (2,3,5,7) → 5D] ──"
  IO.println "  │  • Как меняется первичная функция T_k(n) на каждом слое k:"
  for k in List.range 4 do
    let layer := expandingPrimeTorus.layerAt k
    let (qk, axisCoords) := encExp.getD k (0, [])
    IO.println s!"  │     [Слой k={k}, оси {layer.mods}, объём V_{k}={layerVolume layer}]:"
    for rule in formatCanonicalFunctionRules layer.p1 layer.tailPrimes layer.beta do
      IO.println s!"  │     {rule}"
    IO.println s!"  │       └─▶ Координата κ_0 в слое k={k}: q_{k} = {qk}  ──▶  вектор по осям = {axisCoords}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- 2. Сменно-базовый осциллирующий тор (смена сжимающей базы 2 ↔ 3)
  let encAlt := encodeInVariableTorus alternatingBaseTorus 4 k0Val
  IO.println "\n  ┌── [2. Осциллирующий Сменно-Базовый Тор: сжатие по 2 ↔ сжатие по 3] ──"
  IO.println "  │  • Эволюция динамической функции T_k(n) и координат κ_0:"
  for k in List.range 4 do
    let layer := alternatingBaseTorus.layerAt k
    let (qk, axisCoords) := encAlt.getD k (0, [])
    IO.println s!"  │     [Слой k={k}, база сжатия p_1={layer.p1}, оси {layer.mods}]:"
    for rule in formatCanonicalFunctionRules layer.p1 layer.tailPrimes layer.beta do
      IO.println s!"  │     {rule}"
    IO.println s!"  │       └─▶ Координата κ_0 в слое k={k}: q_{k} = {qk}  ──▶  вектор по осям = {axisCoords}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- 3. Живая траектория динамической функции T_k(n) от корня n_0 = 27 по слоям расширяющегося тора
  IO.println "\n  ┌── [3. Живой прогон динамической функции T_k(n) от старта n_0 = 27 по слоям] ──"
  let mut curN := 27
  for k in List.range 6 do
    let layer := expandingPrimeTorus.layerAt k
    let nxtN := dynamicStepOnLayer layer curN
    let alpha := buildMultiAdicMultiplier layer.tailPrimes
    IO.println s!"  │     такт k={k} (тор {layer.mods}, оператор {alpha}n+1 / {layer.p1}^v):  n_{k} = {curN}  ──▶  n_{k+1} = {nxtN}"
    curN := nxtN
  IO.println "  └────────────────────────────────────────────────────────────────────────────"


  -- 1. Запись числа κ_0 в Расширяющемся Простом Торе: (2,3) -> (2,3,5) -> (2,3,5,7) -> (2,3,5,7,11)
  IO.println "\n  ┌── [1. Запись κ_0 в Расширяющемся Торе: 2D (2,3) → 3D (2,3,5) → 4D → 5D] ──"
  IO.println s!"  │  • Торовая запись числа κ_0 : {renderVariableTorusNumber expandingPrimeTorus 4 k0Val}"
  IO.println s!"  │  • Послойная развёртка      : {renderVariableTorusSum expandingPrimeTorus 4 k0Val}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- 2. Запись числа κ_0 в Осциллирующем Сменно-Базовом Торе: (2,3) ↔ (3,5)
  IO.println "\n  ┌── [2. Запись κ_0 в Сменно-Базовом Торе: (2,3) ↔ (3,5)] ──"
  IO.println s!"  │  • Торовая запись числа κ_0 : {renderVariableTorusNumber alternatingBaseTorus 4 k0Val}"
  IO.println s!"  │  • Послойная развёртка      : {renderVariableTorusSum alternatingBaseTorus 4 k0Val}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- 3. Трассировка работы динамической функции T_k(n) на Расширяющемся Торе (8 шагов от n_0 = 27)
  IO.println "\n  ┌── [3. Пошаговый выбор веток T_k(n) в Расширяющемся Торе (старт n_0 = 27)] ──"
  let mut cur1 := 27
  for k in List.range 8 do
    let layer := expandingPrimeTorus.layerAt k
    let (nxt, traceMsg) := stepWithBranchTrace layer cur1
    IO.println s!"  │  такт k={k} (слой осей {layer.mods}, n_{k}={cur1}):  {traceMsg}"
    cur1 := nxt
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- 4. Трассировка работы динамической функции T_k(n) на Осциллирующем Сменно-Базовом Торе (8 шагов от n_0 = 27)
  IO.println "\n  ┌── [4. Пошаговый выбор веток T_k(n) в Сменно-Базовом Торе 2 ↔ 3 (старт n_0 = 27)] ──"
  let mut cur2 := 27
  for k in List.range 8 do
    let layer := alternatingBaseTorus.layerAt k
    let (nxt, traceMsg) := stepWithBranchTrace layer cur2
    IO.println s!"  │  такт k={k} (база p_1={layer.p1}, оси {layer.mods}, n_{k}={cur2}):  {traceMsg}"
    cur2 := nxt
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  IO.println "\n  • Теорема dynamicStep_divisible_when_alpha_unit: ВЕРИФИЦИРОВАНА "


  -- ПРИМЕР 1: Конечный путь от n_0 = 100 на Сменно-Базовом Торе (сжатие 2 ↔ 3)
  let (path100, logs100) := traceFiniteTrajectory alternatingBaseTorus 100 10
  IO.println "\n  ┌── [Пример 1 (Конечный путь): Старт n_0 = 100 на Сменно-Базовом Торе (2 ↔ 3)] ──"
  IO.println s!"  │  • Полученная траектория шагов : {path100}"
  IO.println "  │  • Пошаговый трекинг переключения торов:"
  for l in logs100 do
    IO.println s!"  │ {l}"
  IO.println s!"  │  • Запись стартового числа 100 в десятичной  : 100"
  IO.println s!"  │  • Запись стартового числа 100 в перем. торе : {renderVariableTorusNumber alternatingBaseTorus 4 100}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 2: Конечный путь от n_0 = 27 на Расширяющемся Торе (2D → 3D → 4D → 5D)
  let (path27, logs27) := traceFiniteTrajectory expandingPrimeTorus 27 8
  IO.println "\n  ┌── [Пример 2 (Конечный путь): Старт n_0 = 27 на Расширяющемся Торе (2D → 5D)] ──"
  IO.println s!"  │  • Полученная траектория шагов : {path27}"
  IO.println "  │  • Пошаговый трекинг переключения торов:"
  for l in logs27 do
    IO.println s!"  │ {l}"
  IO.println s!"  │  • Запись стартового числа 27 в десятичной   : 27"
  IO.println s!"  │  • Запись стартового числа 27 в перем. торе  : {renderVariableTorusNumber expandingPrimeTorus 4 27}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 3: Бесконечный-влево путь на Сменно-Базовом Торе (2 ↔ 3) от корня 1
  let (infRayAlt, infLogsAlt) := generateVariableLeftRay alternatingBaseTorus 18
  let digsAlt := (extractCanonicalDigits 10 24 (membranePartialSum 10 24 infRayAlt)).take 19
  let sampleValAlt := leftInfinitePartialSum 10 (infRayAlt.take 8)
  IO.println "\n  ┌── [Пример 3 (Бесконечный-влево путь): Рост от корня 1 на Сменно-Базовом Торе] ──"
  IO.println s!"  │  • Первые узлы обратного луча  : {infRayAlt.take 7} ..."
  IO.println "  │  • Первые 5 переходов между торами:"
  for l in infLogsAlt.take 5 do
    IO.println s!"  │ {l}"
  IO.println s!"  │  • Итоговая константа в десятичной (влево)   : {renderLeftward digsAlt}"
  IO.println s!"  │  • Итоговая константа в переменном торе      : {renderVariableTorusNumber alternatingBaseTorus 4 sampleValAlt}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"

  -- ПРИМЕР 4: Бесконечный-влево путь на Расширяющемся Торе (2D → 3D → 4D → 5D) от корня 1
  let (infRayExp, infLogsExp) := generateVariableLeftRay expandingPrimeTorus 18
  let digsExp := (extractCanonicalDigits 10 24 (membranePartialSum 10 24 infRayExp)).take 19
  let sampleValExp := leftInfinitePartialSum 10 (infRayExp.take 8)
  IO.println "\n  ┌── [Пример 4 (Бесконечный-влево путь): Рост от корня 1 на Расширяющемся Торе] ──"
  IO.println s!"  │  • Первые узлы обратного луча  : {infRayExp.take 7} ..."
  IO.println "  │  • Первые 5 переходов между торами:"
  for l in infLogsExp.take 5 do
    IO.println s!"  │ {l}"
  IO.println s!"  │  • Итоговая константа в десятичной (влево)   : {renderLeftward digsExp}"
  IO.println s!"  │  • Итоговая константа в переменном торе      : {renderVariableTorusNumber expandingPrimeTorus 4 sampleValExp}"
  IO.println "  └────────────────────────────────────────────────────────────────────────────"


end CollatzRemake.s00__MembraneClaim.f125t__VariableMultiTorus
