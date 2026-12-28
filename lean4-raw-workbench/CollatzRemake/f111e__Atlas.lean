import CollatzRemake.p15__Graph12_PermutohedronOrder.f062t__ScaleLowerBound
import CollatzRemake.p12__Graph9_twoAdicConjugacy.f041d__Defs
import CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent
import CollatzRemake.p17__Graph14_Crystallography.f069t__SyngonyClassification
import CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
import CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph


/-!
# Единый Атлас и Паспорт числа Коллатца (`CollatzRemake.f111e__Atlas`)

Агрегирует проекции всех 12 уровней формальной архитектуры для произвольного нечётного числа $N$:
* **Уровни 1–5 (`Graph1`–`Graph5`):** нечётный спуск и каноническое слово $W \in \mathcal{L}_{\text{norm}}$ (`normalWord`).
* **Уровень 8 (`p11__Graph8_MacroTree`):** детерминированная реконструкция пути из корня `1`.
* **Уровень 9 (`p12__Graph9_twoAdicConjugacy`):** $m$-битный 2-адический адрес спуска $Q_m(n)$.
* **Уровень 10 (`p13__Graph10_MergeUltrametric`):** активный опорный мост по остатку $N \bmod 9$.
* **Уровни 11–12 (`Graph11`–`Graph12`):** вектор намотки $(c_B, c_R, c_{K_0}, c_{K_1})$,
  инвариантный масштаб $M = 2^a / 3^b$, аффинный сдвиг $\delta(W) = N - M$,
  потолок пермутоэдра $Q_{\max}$ и относительная глубина инверсий `inv / maxInv`.
-/

namespace CollatzRemake.f111e__Atlas

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p08__Graph5_NormalWords
open CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent
open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.p15__Graph12_PermutohedronOrder
open CollatzRemake.p17__Graph14_Crystallography


open CollatzRemake.q00__HyperCollatz
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph

/-- Единый структурный паспорт нечётного числа $N$ через все уровни проекта -/
structure CollatzProfile where
  n              : Nat
  normalWord     : List FreeOp
  primitiveWord  : List FreeOp
  isNormal       : Bool
  winding        : Nat × Nat × Nat × Nat   -- (cB, cR, cK0, cK1)
  scaleExp       : Nat × Nat               -- (a, b) для M = 2^a / 3^b
  affineShiftNum : Int                     -- числитель δ(W) = N * 3^b - 2^a
  qCeiling       : Int × Nat               -- потолок пермутоэдра Q_max = (num, den)
  inversionDepth : Nat × Nat               -- (invToMax, maxPermInv)
  parityAddr8    : Nat                     -- 8-битный 2-адический адрес спуска Q_8(n)
  mod9BridgeHint : String                  -- опорный мост по остатку N mod 9

private def stripLeadingRedLocal : List FreeOp → List FreeOp
  | .red :: rest => stripLeadingRedLocal rest
  | ws => ws

private def windingVectorLocal (W : List FreeOp) : Nat × Nat × Nat × Nat :=
  (countOp .blue W, countOp .red W, countOp .black0 W, countOp .black1 W)

private def invToMaxLocal : List FreeOp → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => opRank x < opRank y)).length + invToMaxLocal xs

private def maxPermInvLocal (cB cR cK0 cK1 : Nat) : Nat :=
  cB * (cR + cK0 + cK1) + cR * (cK0 + cK1) + cK0 * cK1

private def mod9Hint (n : Nat) : String :=
  match n % 9 with
  | 0 => "тупик кратности 3 (только расширение K1 -> 4n+1)"
  | 1 => "активный остаток 1 mod 9 -> 1-шаговый мост [K1]"
  | 2 => "активный остаток 2 mod 9 -> сжимающий мост [B, R]"
  | 3 => "тупик кратности 3 (только расширение K1 -> 4n+1)"
  | 4 => "активный остаток 4 mod 9 -> сжимающий мост [R, B] (8n-5)/9 < n"
  | 5 => "активный остаток 5 mod 9 -> мост [B, K1]"
  | 6 => "тупик кратности 3 (только расширение K1 -> 4n+1)"
  | 7 => "активный остаток 7 mod 9 -> мост [R, K1]"
  | 8 => "активный остаток 8 mod 9 -> сжимающий мост [B, B] (4n-5)/9 < n"
  | _ => ""

/-- Сборка полного паспорта числа $N$ из реконструкции обратного дерева -/
def buildProfile (n : Nat) : Option CollatzProfile :=
  match reconstructPathFromOne n with
  | none => none
  | some (syr, _) =>
      let wNorm := compressToNormalWord syr
      let wPrim := stripLeadingRedLocal wNorm
      let (cB, cR, cK0, cK1) := windingVectorLocal wPrim
      let a := pow2Exp wPrim
      let b := pow3Exp wPrim
      let shiftNum : Int := (n : Int) * ((3 ^ b : Nat) : Int) - ((2 ^ a : Nat) : Int)
      let wMax := sortDesc wPrim
      let qCeil := evalRat wMax (1, 1)
      let inv := invToMaxLocal wPrim
      let mInv := maxPermInvLocal cB cR cK0 cK1
      some {
        n := n
        normalWord := wNorm
        primitiveWord := wPrim
        isNormal := p08__Graph5_NormalWords.isNormalWord  wNorm
        winding := (cB, cR, cK0, cK1)
        scaleExp := (a, b)
        affineShiftNum := shiftNum
        qCeiling := qCeil
        inversionDepth := (inv, mInv)
        parityAddr8 := parityAddress 8 n
        mod9BridgeHint := mod9Hint n
      }


/-- Автоматическая структурная диагностика числа N на основе его паспорта -/
def diagnoseProfile (p : CollatzProfile) : String :=
  let (inv, _) := p.inversionDepth
  let (cB, _, _, _) := p.winding
  let noteExtremal :=
    if inv == 0 then "Экстремальная вершина пермутоэдра (W = W_max, нулевые инверсии)."
    else "Внутренняя вершина решётки пермутоэдра."
  let noteBlue :=
    if cB == 0 then " Беспрепятственный слой (cB = 0): действует строгая граница N ≥ M + 1."
    else ""
  let noteMod3 :=
    if p.n % 3 == 0 then " Узел кратен 3: прямое 3-адическое сжатие заблокировано (тупик ветвления)."
    else " Узел открыт для 3-адического ветвления."
  noteExtremal ++ noteBlue ++ noteMod3


/-- Печать человекочитаемого паспорта числа N по всем 12 уровням -/
def printProfile (n : Nat) : IO Unit := do
  IO.println s!"══════════════════════════════════════════════════════════"
  IO.println s!" ПАСПОРТ ЧИСЛА N = {n} (mod 9 = {n % 9}, mod 8 = {n % 8})"
  IO.println s!"══════════════════════════════════════════════════════════"
  match buildProfile n with
  | none =>
      IO.println "  [!] Не удалось реконструировать путь из корня 1."
  | some p =>
      let (cB, cR, cK0, cK1) := p.winding
      let (a, b) := p.scaleExp
      let (qNum, qDen) := p.qCeiling
      let (inv, mInv) := p.inversionDepth
      let invPct := if mInv == 0 then 0 else (100 * inv) / mInv
      let denInt : Int := (qDen : Int)
      let mApprox := if denInt == 0 then 0 else ((2 ^ a : Nat) : Int) / denInt
      let qMaxApprox := if denInt == 0 then 0 else qNum / denInt
      IO.println s!"  1. Язык L_norm (Graph5/8) : длина = {p.primitiveWord.length} (нормальное = {p.isNormal})"
      IO.println s!"     примитивное слово W    : {p.primitiveWord}"
      IO.println s!"  2. Намотка (Graph12)      : (cB={cB}, cR={cR}, cK0={cK0}, cK1={cK1})"
      IO.println s!"  3. Коридор пермутоэдра    : масштаб M = 2^{a}/3^{b} ≈ {mApprox}  <  N = {n}  ≤  Q_max ≈ {qMaxApprox}"
      IO.println s!"     аффинный сдвиг δ(W)    : +{p.affineShiftNum} / 3^{b}"
      IO.println s!"  4. Решётка инверсий       : {inv} / {mInv} ({invPct}% глубины от Q_max)"
      IO.println s!"  5. 2-адика (Graph9)       : 8-битный адрес спуска Q_8(N) = {p.parityAddr8}"
      IO.println s!"  6. Аделический мост (G10) : {p.mod9BridgeHint}"
      IO.println s!"  7. Диагностика            : {diagnoseProfile p}"

/-- Справочник-легенда всех 6 проекций Паспорта числа (для самодостаточного чтения вывода) -/
def printGlossary : IO Unit := do
  IO.println "╔══════════════════════════════════════════════════════════════════════════╗"
  IO.println "║  СПРАВОЧНИК ПАСПОРТА ЧИСЛА В ФОРМАЛЬНОЙ СИСТЕМЕ COLLATZ_REMAKE (G1–G12)  ║"
  IO.println "╠══════════════════════════════════════════════════════════════════════════╣"
  IO.println "║ 1. Примитивное слово W ∈ L_norm (Graph 4, 5, 7, 8):                      ║"
  IO.println "║    Уникальная запись обратного пути 1 → N в 4-буквенном алфавите:        ║"
  IO.println "║      B: (2q-1)/3,  R: (4q-1)/3,  K0: (8q-1)/3,  K1: 4q+1.                ║"
  IO.println "║    Примитивность означает удаление тривиальных начальных R (R(1)=1),     ║"
  IO.println "║    поэтому любое слово для N > 1 стартует строго с K1 (Теорема Врат).    ║"
  IO.println "║ 2. Намотка (cB, cR, cK0, cK1) (Graph 6, 12):                             ║"
  IO.println "║    Координаты слоя-пермутоэдра P(cB, cR, cK0, cK1) — мультимножество     ║"
  IO.println "║    букв слова W (общее число шагов L = cB + cR + cK0 + cK1).             ║"
  IO.println "║ 3. Коридор пермутоэдра M < N ≤ Q_max и сдвиг δ(W) (Graph 11, 12):        ║"
  IO.println "║    • M = 2^a / 3^b — чистый мультипликативный масштаб всего слоя,        ║"
  IO.println "║      где a = cB + 2cR + 3cK0 + 2cK1, b = cB + cR + cK0.                  ║"
  IO.println "║    • Q_max = π_Q(K1^cK1 K0^cK0 R^cR B^cB) — глобальный верхний потолок   ║"
  IO.println "║      всех перестановок данного слоя (если Q_max < 1, слой пуст).         ║"
  IO.println "║    • δ(W) = N - M > 0 — накопленный положительный аффинный задел.        ║"
  IO.println "║ 4. Решётка инверсий inv / maxInv (Graph 12):                             ║"
  IO.println "║    Число попарных перестановок (X, Y) → (Y, X) с B < R < K0 < K1,        ║"
  IO.println "║    отделяющих слово W от потолка Q_max (0% = вершина, 100% = дно).       ║"
  IO.println "║ 5. 2-адический адрес спуска Q_8(N) (Graph 9):                            ║"
  IO.println "║    8-битный код чётностей первых 8 шагов Терраса (биекция Z/2^8Z).       ║"
  IO.println "║ 6. Аделический мост mod 9 (Graph 7, 10):                                 ║"
  IO.println "║    Локальное правило ветвления в обратном дереве по остатку N mod 9:     ║"
  IO.println "║    остатки {0, 3, 6} тупиковые для сжатия (только K1), остальные 6       ║"
  IO.println "║    имеют гарантированные короткие мосты к соседним узлам дерева.         ║"
  IO.println "╚══════════════════════════════════════════════════════════════════════════╝\n"


/-! ### Паспорт № 2: Слой-пермутоэдр постоянной намотки `PermutohedronProfile` -/

-- /-- Структурный паспорт целого слоя-пермутоэдра P(cB, cR, cK0, cK1) -/
-- structure PermutohedronProfile where
--   winding         : Nat × Nat × Nat × Nat   -- (cB, cR, cK0, cK1)
--   wordLen         : Nat                     -- L = cB + cR + cK0 + cK1
--   scaleExp        : Nat × Nat               -- (a, b) для M = 2^a / 3^b
--   qCeiling        : Int × Nat               -- потолок Q_max = evalRat (sortDesc W)
--   isSterile       : Bool                    -- true <=> Q_max < 1 (слой гарантированно пуст в N >= 1)
--   isBlueFree      : Bool                    -- true <=> cB = 0 (действует точная граница N >= M + 1)
--   maxInversions   : Nat                     -- диаметр решётки инверсий от Q_max до Q_min
--   criticalBlueCap : Nat                     -- минимальное cB*, при котором потолок падает ниже 1
/-- Расширенный геометрический, кристаллографический и гиперколлатцев паспорт слова в пермутоэдре -/
structure PermutohedronProfile where
  cB             : Nat     -- число шагов B
  cR             : Nat     -- число шагов R
  cK0            : Nat     -- число шагов K0
  cK1            : Nat     -- число шагов K1
  wordLen        : Nat                     -- L = cB + cR + cK0 + cK1
  scaleExp       : Nat × Nat               -- (a, b) для M = 2^a / 3^b
  qCeiling        : Int × Nat               -- потолок Q_max = evalRat (sortDesc W)
  isSterile       : Bool                    -- true <=> Q_max < 1 (слой гарантированно пуст в N >= 1)
  isBlueFree      : Bool                    -- true <=> cB = 0 (действует точная граница N >= M + 1)
  maxInversions   : Nat                     -- диаметр решётки инверсий от Q_max до Q_min
  criticalBlueCap : Nat                     -- минимальное cB*, при котором потолок падает ниже 1
  syngonyTag     : String  -- кристаллографическая сингония (0D..3D и активные генераторы)
  syngonyDim     : Nat     -- комбинаторная размерность пермутоэдра (0..3)
  isoscaleU      : Int     -- координата вдоль оси e1 = (-1, +2, -1, 0)
  isoscaleV      : Int     -- координата вдоль оси e2 = (+2, -2, 0, +1)
  -- hyperEnergy8   : String  -- состояние в Гиперколлатце H_8 ("SINK (Сток)" или "Level E_s")
  -- hyperStep8     : Nat     -- результат первого гипершага H_8(N)
  -- invToMax       : Nat     -- число инверсий относительно потолка W_max
  -- maxInv         : Nat     -- максимальный диаметр решётки (число инверсий W_min)
  -- invPercent     : Nat     -- процент погружения в пермутоэдр (0% = W_max, 100% = W_min)
  -- ceilingNum     : Int     -- числитель потолка Q_max = evalRat W_max
  -- ceilingDen     : Nat     -- знаменатель потолка Q_max
  -- criticalBlue   : Nat     -- порог стерильности cB* (минимальное cB, при котором Q_max < 1)
  -- isObstacleFree : Bool    -- true <=> cB = 0 (беспрепятственный кристалл)
  deriving Repr


/-- Вычисляет минимальное число синих букв cB* (при фиксированных cR, cK0, cK1),
    начиная с которого весь пермутоэдр становится стерильным (Q_max < 1) -/
private def findCriticalBlue (cR cK0 cK1 : Nat) : Nat :=
  let rec go (cb fuel : Nat) : Nat :=
    match fuel with
    | 0 => cb
    | f + 1 =>
        let wMax := List.replicate cK1 .black1 ++ List.replicate cK0 .black0 ++
                    List.replicate cR .red ++ List.replicate cb .blue
        let (num, den) := evalRat wMax (1, 1)
        if num < (den : Int) then cb else go (cb + 1) f
  go 0 (4 * (cR + cK0 + cK1) + 20)


private def formatSyngonyTag (s : SyngonySig) : String :=
  let dim := syngonyDim s
  let gens :=
    [if s.hasB then "B" else "", if s.hasR then "R" else "",
     if s.hasK0 then "K0" else "", if s.hasK1 then "K1" else ""].filter (· ≠ "")
  s!"[{dim}D: {String.intercalate "," gens}]"

private def formatHyperEnergy8 (n : Nat) : String :=
  match tileEnergy 8 n with
  | .sink => "SINK (Сток: сжатие 2^8 > 3^s)"
  | .level s => s!"Level E_{s} (возбуждение 3^{s} > 2^8)"

/-- Вычисляет паспорт слоя пермутоэдра и его кристаллографическую сингонию по вектору частот `(cB, cR, cK0, cK1)` -/
def buildPermutohedronProfile (cB cR cK0 cK1 : Nat) : PermutohedronProfile :=
  let wMax := List.replicate cK1 .black1 ++ List.replicate cK0 .black0 ++
              List.replicate cR .red ++ List.replicate cB .blue
  let (qNum, qDen) := evalRat wMax (1, 1)
  let a := pow2Exp wMax
  let b := pow3Exp wMax
  let syn : SyngonySig := { hasB := cB > 0, hasR := cR > 0, hasK0 := cK0 > 0, hasK1 := cK1 > 0 }
  {
    cB              := cB
    cR              := cR
    cK0             := cK0
    cK1             := cK1
    wordLen         := cB + cR + cK0 + cK1
    scaleExp        := (a, b)
    qCeiling        := (qNum, qDen)
    isSterile       := qNum < (qDen : Int)
    isBlueFree      := cB == 0
    maxInversions   := cB * (cR + cK0 + cK1) + cR * (cK0 + cK1) + cK0 * cK1
    criticalBlueCap := findCriticalBlue cR cK0 cK1
    syngonyTag      := formatSyngonyTag syn
    syngonyDim      := syngonyDim syn
    isoscaleU       := -(cK0 : Int)
    isoscaleV       := (cK1 : Int)
  }
-- /-- Сборка паспорта слоя-пермутоэдра по вектору намотки (cB, cR, cK0, cK1) -/
-- def buildPermutohedronProfile (cB cR cK0 cK1 : Nat) : PermutohedronProfile :=
--   let wMax := List.replicate cK1 .black1 ++ List.replicate cK0 .black0 ++
--               List.replicate cR .red ++ List.replicate cB .blue
--   let a := cB + 2 * cR + 3 * cK0 + 2 * cK1
--   let b := cB + cR + cK0
--   let (qNum, qDen) := evalRat wMax (1, 1)
--   {
--     winding := (cB, cR, cK0, cK1)
--     wordLen := cB + cR + cK0 + cK1
--     scaleExp := (a, b)
--     qCeiling := (qNum, qDen)
--     isSterile := qNum < (qDen : Int)
--     isBlueFree := cB == 0
--     maxInversions := maxPermInvLocal cB cR cK0 cK1
--     criticalBlueCap := findCriticalBlue cR cK0 cK1
--   }

/-- Печать паспорта слоя-пермутоэдра -/
def printPermutohedronProfile (cB cR cK0 cK1 : Nat) : IO Unit := do
  let p := buildPermutohedronProfile cB cR cK0 cK1
  let (a, b) := p.scaleExp
  let (qNum, qDen) := p.qCeiling
  let denInt : Int := (qDen : Int)
  let mApprox : Int := if denInt == 0 then 0 else ((2 ^ a : Nat) : Int) / denInt
  let qMaxApprox : Int := if denInt == 0 then 0 else qNum / denInt
  let status :=
    if p.isSterile then "СТЕРИЛЕН (Q_max < 1: 0 натуральных решений по WindingCeiling)"
    else if p.isBlueFree then s!"ОТКРЫТ (беспрепятственный слой: окно [{mApprox + 1} .. {qMaxApprox}])"
    else s!"ОТКРЫТ (коридор существования: ({mApprox} .. {qMaxApprox}])"
  IO.println s!"──────────────────────────────────────────────────────────"
  IO.println s!" ПАСПОРТ ПЕРМУТОЭДРА P(cB={cB}, cR={cR}, cK0={cK0}, cK1={cK1}) | длина L = {p.wordLen}"
  IO.println s!"──────────────────────────────────────────────────────────"
  IO.println s!"  • Масштаб слоя M         : 2^{a} / 3^{b} ≈ {mApprox}"
  IO.println s!"  • Потолок слоя Q_max     : {qNum}/{qDen} (≈ {qMaxApprox})"
  IO.println s!"  • Статус слоя            : {status}"
  IO.println s!"  • Диаметр решётки        : {p.maxInversions} элементарных перестановок"
  IO.println s!"  • Порог обрыва по синим  : cB* = {p.criticalBlueCap} (запас до стерильности = {if p.criticalBlueCap > cB then p.criticalBlueCap - cB else 0})"
  -- -- IO.println s!"  • Сингония кристалла      : {p.perm.syngonyTag} (dim = {p.perm.syngonyDim})"
  -- -- IO.println s!"  • Изомасштабный базис     : u = {p.perm.isoscaleU} (ось e1), v = {p.perm.isoscaleV} (ось e2)"
  -- -- IO.println s!"  • Гиперколлатц H_8        : {p.perm.hyperEnergy8} | H_8({p.n}) = {p.perm.hyperStep8}"


/-- Демонстрация паспортов характерных пермутоэдров -/
def demoPermutohedra : IO Unit := do
  IO.println "\n=== ПАСПОРТА СЛОЁВ-ПЕРМУТОЭДРОВ ==="
  for (cb, cr, ck0, ck1) in [(0, 1, 1, 3), (2, 1, 1, 1), (6, 1, 1, 1), (24, 12, 4, 4), (31, 12, 4, 4)] do
    printPermutohedronProfile cb cr ck0 ck1

/-! ### Паспорт № 3: Суффиксный мост-оператор `BridgeOperatorProfile` -/

/-- Компилирует слово-мост U в точную рациональную форму U(x) = (2^a * x + shift) / 3^b -/
private def compileBridgeAffine (U : List FreeOp) : Nat × Nat × Int :=
  -- Поддерживаем (a, b, shift), где текущее значение = (2^a * x + shift) / 3^b
  U.foldl (fun (acc : Nat × Nat × Int) op =>
    let (a, b, sh) := acc
    let p3 : Int := ((3 ^ b : Nat) : Int)
    match op with
    | .blue   => (a + 1, b + 1, 2 * sh - p3)
    | .red    => (a + 2, b + 1, 4 * sh - p3)
    | .black0 => (a + 3, b + 1, 8 * sh - p3)
    | .black1 => (a + 2, b,     4 * sh + p3)
  ) (0, 0, 0)

/-- Паспорт отдельного суффиксного моста U : N' ↦ N -/
structure BridgeOperatorProfile where
  bridgeWord     : List FreeOp
  isNormalBridge : Bool
  scaleExp       : Nat × Nat     -- (a, b): U(x) = (2^a * x + shift) / 3^b
  affineShift    : Int           -- shift
  isContracting  : Bool          -- true <=> 2^a > 3^b (при спуске N -> N' число строго убывает!)
  contractionMin : Int           -- порог N_crit: при N > N_crit гарантировано N' < N

/-- Сборка паспорта моста U -/
def buildBridgeOperatorProfile (U : List FreeOp) : BridgeOperatorProfile :=
  let (a, b, sh) := compileBridgeAffine U
  let p2 : Int := ((2 ^ a : Nat) : Int)
  let p3 : Int := ((3 ^ b : Nat) : Int)
  let contr := p2 > p3
  -- Условие N' < N <=> (3^b * N - sh) / 2^a < N <=> (2^a - 3^b) * N > -sh
  let nCrit : Int :=
    if !contr then -1
    else if -sh < 0 then 0
    else (-sh) / (p2 - p3) + 1
  {
    bridgeWord := U
    isNormalBridge :=  p08__Graph5_NormalWords.isNormalWord U
    scaleExp := (a, b)
    affineShift := sh
    isContracting := contr
    contractionMin := nCrit
  }

/-- Печать паспорта суффиксного моста -/
def printBridgeOperatorProfile (U : List FreeOp) : IO Unit := do
  let p := buildBridgeOperatorProfile U
  let (a, b) := p.scaleExp
  let status :=
    if p.isContracting then s!"СЖИМАЮЩИЙ (2^{a} > 3^{b}: для любого N > {p.contractionMin} имеем N' < N)"
    else s!"РАСШИРЯЮЩИЙ / НЕЙТРАЛЬНЫЙ (2^{a} ≤ 3^{b}: уводит в большее N' ≥ N)"
  IO.println s!"──────────────────────────────────────────────────────────"
  IO.println s!" ПАСПОРТ МОСТА U = {p.bridgeWord} (нормальное слово = {p.isNormalBridge})"
  IO.println s!"──────────────────────────────────────────────────────────"
  IO.println s!"  • Формула подъёма N' ↦ N : N = (2^{a} · N' + ({p.affineShift})) / 3^{b}"
  IO.println s!"  • Формула спуска  N ↦ N' : N' = (3^{b} · N - ({p.affineShift})) / 2^{a}"
  IO.println s!"  • Динамический режим     : {status}"

/-! ### Паспорт № 4: Нечётный класс вычетов `ResidueBridgeProfile` (mod 2^m) -/

/-- Симулирует m шагов Терраса вниз от нечётного остатка r (mod 2^m)
    и возвращает (остаток после m шагов, число нечётных шагов b, бинарный след Сиракуз) -/
private def traceResidueTerras (m r : Nat) : Nat × Nat × List Nat :=
  let rec go (step cur oddCnt : Nat) (acc : List Nat) : Nat × Nat × List Nat :=
    match step with
    | 0 => (cur, oddCnt, acc)
    | k + 1 =>
        if cur % 2 == 1 then
          go k ((3 * cur + 1) / 2) (oddCnt + 1) (acc ++ [1])
        else
          go k (cur / 2) oddCnt (acc ++ [0])
  go m r 0 []

/-- Преобразует побитовый след шагов Терраса в нормальный суффиксный мост в обратном алфавите -/
private def syracuseTraceToBridge (r : Nat) (m : Nat) : List FreeOp :=
  let rec findOddTail (s cur lastOdd : Nat) : Nat :=
    match s with
    | 0 => if cur % 2 == 1 then cur else lastOdd
    | k + 1 =>
        if cur % 2 == 1 then findOddTail k ((3 * cur + 1) / 2) cur
        else findOddTail k (cur / 2) lastOdd
  let targetOdd := findOddTail m r r
  let rec div2 (v c fuel : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (v, c)
    | f + 1 => if v % 2 == 0 then div2 (v / 2) (c + 1) f else (v, c)
  let rec buildOps (cur : Nat) (fuel : Nat) (acc : List FreeOp) : List FreeOp :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if cur == targetOdd then acc
        else
          let val := 3 * cur + 1
          let (nxt, k2) := div2 val 0 (val + 1)
          if k2 == 1 then
            buildOps nxt f (.blue :: acc)
          else if k2 == 2 then
            buildOps nxt f (.red :: acc)
          else if k2 == 3 then
            buildOps nxt f (.black0 :: acc)
          else
            buildOps nxt f (.red :: acc)
  buildOps r (m + 1) []

/-- Паспорт класса вычетов r (mod 2^m) в аделическом дереве спуска -/
structure ResidueBridgeProfile where
  modulusExp    : Nat            -- m (модуль 2^m)
  residue       : Nat            -- нечётный остаток r ∈ {1, 3, ..., 2^m - 1}
  parityAddr    : Nat            -- m-битный адрес спуска Q_m(r)
  oddSteps      : Nat            -- число нечётных шагов b за m шагов Терраса
  inducedBridge : List FreeOp    -- индуцированный суффиксный мост U_r
  isSwept       : Bool           -- true <=> 2^m > 3^b (класс выметен по индукции!)

/-- Сборка паспорта класса вычетов r (mod 2^m) -/
def buildResidueBridgeProfile (m r : Nat) : ResidueBridgeProfile :=
  let (_, oddCnt, _) := traceResidueTerras m r
  let br := syracuseTraceToBridge r m
  {
    modulusExp := m
    residue := r
    parityAddr := parityAddress m r
    oddSteps := oddCnt
    inducedBridge := br
    isSwept := (2 ^ m : Nat) > (3 ^ oddCnt : Nat)
  }

/-- Печать паспорта класса вычетов r (mod 2^m) -/
def printResidueBridgeProfile (m r : Nat) : IO Unit := do
  let p := buildResidueBridgeProfile m r
  let status :=
    if p.isSwept then s!"ВЫМЕТЕН (2^{m} > 3^{p.oddSteps}: класс N ≡ {r} (mod {2^m}) сводится к N' < N!)"
    else s!"УПРЯМЫЙ (2^{m} ≤ 3^{p.oddSteps}: требует большего горизонта m' > {m})"
  IO.println s!"  • Класс N ≡ {r} (mod 2^{m} = {2^m}) | Q_{m} = {p.parityAddr} | нечётных шагов b = {p.oddSteps} → {status}"
  IO.println s!"      индуцированный мост U_r = {p.inducedBridge}"

/-- Демонстрация паспортов мостов и выметания классов вычетов mod 2^4 = 16 -/
def demoBridgesAndResidues : IO Unit := do
  IO.println "\n=== ПАСПОРТА СУФФИКСНЫХ МОСТОВ ==="
  for u in [[.red, .blue], [.blue, .blue], [.blue, .red], [.black1], [.blue, .black1]] do
    printBridgeOperatorProfile u
  IO.println "\n=== ПАСПОРТА НЕЧЁТНЫХ КЛАССОВ ВЫЧЕТОВ (mod 2^4 = 16) ==="
  let mut swept := 0
  for k in List.range 8 do
    let r := 2 * k + 1
    let prof := buildResidueBridgeProfile 4 r
    if prof.isSwept then swept := swept + 1
    printResidueBridgeProfile 4 r
  IO.println s!"  => Итого по горизонту m = 4: выметено {swept} из 8 нечётных классов ({(100 * swept) / 8}%)."


/-! ### Паспорт № 5 (Этап 4): Макро-скелет однобуквенных каскадов `CascadeSkeletonProfile` -/

/-- Сжимает слово W в run-length список однобуквенных каскадов (α, k) -/
def compressToRuns : List FreeOp → List (FreeOp × Nat)
  | [] => []
  | x :: xs =>
      let rec go (cur : FreeOp) (cnt : Nat) : List FreeOp → List (FreeOp × Nat)
        | [] => [(cur, cnt)]
        | y :: ys =>
            if y == cur then go cur (cnt + 1) ys
            else (cur, cnt) :: go y 1 ys
      go x 1 xs

/-- Паспорт макро-скелета слова W (разложение на диагонализованные серии B^k, R^k, K0^k, K1^k) -/
structure CascadeSkeletonProfile where
  n               : Nat
  totalLetters    : Nat
  macroBlocks     : List (FreeOp × Nat) -- сжатый скелет [(α_1, k_1), ..., (α_s, k_s)]
  blockCount      : Nat                 -- число макро-блоков s
  compressionPct  : Nat                 -- сжатие длины слова при переходе к макро-блокам
  longestBlueRun  : Nat                 -- максимальный «синий водопад» B^k
  longestK1Run    : Nat                 -- максимальная «башня роста» K1^k

/-- Сборка паспорта макро-скелета по нечётному числу N -/
def buildCascadeSkeletonProfile (n : Nat) : Option CascadeSkeletonProfile :=
  match reconstructPathFromOne n with
  | none => none
  | some (syr, _) =>
      let wPrim := stripLeadingRedLocal (compressToNormalWord syr)
      let runs := compressToRuns wPrim
      let maxB := runs.foldl (fun acc (op, k) => if op == .blue then Nat.max acc k else acc) 0
      let maxK1 := runs.foldl (fun acc (op, k) => if op == .black1 then Nat.max acc k else acc) 0
      let len := wPrim.length
      let bCnt := runs.length
      let comp := if len == 0 then 0 else (100 * (len - bCnt)) / len
      some {
        n := n
        totalLetters := len
        macroBlocks := runs
        blockCount := bCnt
        compressionPct := comp
        longestBlueRun := maxB
        longestK1Run := maxK1
      }

private def formatRuns (runs : List (FreeOp × Nat)) : String :=
  String.intercalate " · " (runs.map fun (op, k) => if k == 1 then s!"{op}" else s!"{op}^{k}")

/-- Печать паспорта макро-скелета каскадов -/
def printCascadeSkeletonProfile (n : Nat) : IO Unit := do
  IO.println s!"──────────────────────────────────────────────────────────"
  IO.println s!" ПАСПОРТ МАКРО-СКЕЛЕТА КАСКАДОВ ДЛЯ N = {n}"
  IO.println s!"──────────────────────────────────────────────────────────"
  match buildCascadeSkeletonProfile n with
  | none => IO.println "  [!] Путь из корня 1 не найден."
  | some p =>
      IO.println s!"  • Длина слова L = {p.totalLetters} → макро-блоков s = {p.blockCount} (сжатие = {p.compressionPct}%)"
      IO.println s!"  • Диагонализованный скелет : {formatRuns p.macroBlocks}"
      IO.println s!"  • Пиковые серии            : синий водопад B^{p.longestBlueRun}, башня K1^{p.longestK1Run}"

/-- Демонстрация паспортов макро-скелетов для характерных траекторий -/
def demoCascadeSkeletons : IO Unit := do
  IO.println "\n=== ПАСПОРТА МАКРО-СКЕЛЕТОВ ОДНОБУКВЕННЫХ КАСКАДОВ ==="
  for n in [27, 151, 277, 1987, 16383] do
    printCascadeSkeletonProfile n


/-! ### Паспорт № 6: Аделическая мозаичная плитка `MosaicTileProfile` (Z/2^m Z × Z/3^h Z)
    и морфизм склейки паспортов `applyBridgeToProfile` -/

/-- Структурный паспорт двумерной аделической плитки τ = (r2 mod 2^m, r3 mod 3^h) -/
structure MosaicTileProfile where
  exp2            : Nat            -- m (2-адическое разрешение: модуль 2^m)
  exp3            : Nat            -- h (3-адическое разрешение: модуль 3^h)
  res2            : Nat            -- нечётный остаток r2 ∈ {1, 3, ..., 2^m - 1}
  res3            : Nat            -- остаток r3 ∈ {0, 1, ..., 3^h - 1}
  crtModulus      : Nat            -- общий период плитки M_τ = 2^m · 3^h (по КТО)
  crtRepresentative : Nat          -- канонический представитель N_0 ≡ r2 (mod 2^m), N_0 ≡ r3 (mod 3^h)
  parityAddr      : Nat            -- m-битный адрес спуска Q_m(r2)
  oddStepsInM     : Nat            -- число нечётных шагов b за m шагов Терраса
  isContracting   : Bool           -- true <=> 2^m > 3^b (плитка сжимает N → N' < N)
  isMod3Blocked   : Bool           -- true <=> r3 % 3 == 0 (обратное ветвление {B, R, K0} заблокировано)
  allowedUpOps    : List FreeOp    -- разрешённые 1-шаговые обратные операторы из плитки

/-- Находит наименьшее N_0 < 2^m * 3^h с N_0 ≡ r2 (mod 2^m) и N_0 ≡ r3 (mod 3^h) -/
private def solveCrtTile (m h r2 r3 : Nat) : Nat :=
  let mod2 := 2 ^ m
  let mod3 := 3 ^ h
  let rec go (k fuel : Nat) : Nat :=
    match fuel with
    | 0 => r2
    | f + 1 =>
        let cand := r2 + mod2 * k
        if cand % mod3 == r3 % mod3 then cand else go (k + 1) f
  go 0 (mod3 + 1)

/-- Сборка паспорта аделической плитки τ = (r2 mod 2^m, r3 mod 3^h) -/
def buildMosaicTileProfile (m h r2 r3 : Nat) : MosaicTileProfile :=
  let oddCnt := (traceResidueTerras m r2).2.1
  let mod2 := 2 ^ m
  let mod3 := 3 ^ h
  let n0 := solveCrtTile m h (r2 % mod2) (r3 % mod3)
  let upOps : List FreeOp :=
    match r3 % 3 with
    | 1 => [.red, .black1]
    | 2 => [.blue, .black0, .black1]
    | _ => [.black1]
  {
    exp2 := m
    exp3 := h
    res2 := r2 % mod2
    res3 := r3 % mod3
    crtModulus := mod2 * mod3
    crtRepresentative := n0
    parityAddr := parityAddress m (r2 % mod2)
    oddStepsInM := oddCnt
    isContracting := mod2 > (3 ^ oddCnt : Nat)
    isMod3Blocked := (r3 % 3) == 0
    allowedUpOps := upOps
  }

/-- Печать паспорта мозаичной плитки -/
def printMosaicTileProfile (m h r2 r3 : Nat) : IO Unit := do
  let t := buildMosaicTileProfile m h r2 r3
  let regime :=
    if t.isContracting && !t.isMod3Blocked then
      "АКТИВНАЯ СЖИМАЮЩАЯ ПЛИТКА (2^m > 3^b и открыто 3-адическое ветвление)"
    else if t.isContracting && t.isMod3Blocked then
      "СЖИМАЮЩАЯ СПУСКОМ, НО ТУПИКОВАЯ ВВЕРХ (3 | r3: вверх только K1)"
    else if !t.isContracting && !t.isMod3Blocked then
      "УПРЯМАЯ ПЛИТКА РОСТА (2^m ≤ 3^b, требует измельчения m' > m)"
    else
      "ДВОЙНОЙ БАРЬЕР (2^m ≤ 3^b и 3 | r3)"
  IO.println s!"──────────────────────────────────────────────────────────"
  IO.println s!" ПАСПОРТ ПЛИТКИ τ = ({t.res2} mod 2^{m}, {t.res3} mod 3^{h}) | период = {t.crtModulus}"
  IO.println s!"──────────────────────────────────────────────────────────"
  IO.println s!"  • Базовый житель плитки  : N_0 = {t.crtRepresentative} (семейство {t.crtRepresentative} + {t.crtModulus}·k)"
  IO.println s!"  • 2-адический след Q_{m}   : {t.parityAddr} (нечётных шагов b = {t.oddStepsInM} из {m})"
  IO.println s!"  • Обратное ветвление     : {t.allowedUpOps}"
  IO.println s!"  • Режим плитки           : {regime}"

/-- Морфизм склейки паспортов Φ_U : CollatzProfile(N') × BridgeOperatorProfile(U) → Option CollatzProfile(N).
    Проверяет 3-адическую стыковку U на числе N' и при успехе строит паспорт нового числа N! -/
def applyBridgeToProfile (p : CollatzProfile) (U : List FreeOp) : Option CollatzProfile :=
  let (a, b, sh) := compileBridgeAffine U
  let den : Int := ((3 ^ b : Nat) : Int)
  let rawNum : Int := ((2 ^ a : Nat) : Int) * (p.n : Int) + sh
  if rawNum > 0 && rawNum % den == 0 then
    let nextN := (rawNum / den).toNat
    if nextN % 2 == 1 then
      buildProfile nextN
    else none
  else none

/-- Демонстрация мозаичных плиток (2^3 × 3^2 = 72) и морфизма склейки паспортов -/
def demoMosaicTiles : IO Unit := do
  IO.println "\n=== ПАСПОРТА АДЕЛИЧЕСКИХ МОЗАИЧНЫХ ПЛИТОК (Z/8Z × Z/9Z, период 72) ==="
  for (r2, r3) in [(1, 1), (3, 4), (5, 0), (7, 2), (7, 8)] do
    printMosaicTileProfile 3 2 r2 r3
  IO.println "\n=== ДЕМОНСТРАЦИЯ МОРФИЗМА СКЛЕЙКИ ПАСПОРТОВ Φ_U ==="
  match buildProfile 31 with
  | none => pure ()
  | some p31 =>
      IO.println s!"  • Исходный узел: N' = {p31.n}, намотка = {p31.winding}"
      for u in [[.red, .blue], [.black1], [.blue, .black0]] do
        match applyBridgeToProfile p31 u with
        | none => IO.println s!"    × Мост U = {u} заблокирован 3-адическим фильтром на N' = {p31.n}"
        | some pNext =>
            IO.println s!"    ✓ Мост U = {u} сработал! Получен паспорт N = {pNext.n} (намотка = {pNext.winding}, коридор M < {pNext.n} ≤ Q_max)"



/-- Пошаговая трассировка орбиты числа `N` в медленном времени Гиперколлатца H_K -/
def printHyperTrajectory (K N : Nat) (maxSteps : Nat := 15) : IO Unit := do
  let mod2 := 2 ^ K
  IO.println s!"════════════════════════════════════════════════════════════════════"
  IO.println s!" ТРАЕКТОРИЯ В ГИПЕРКОЛЛАТЦЕ H_{K} ДЛЯ N = {N} (1 прыжок = {K} тактов Терраса)"
  IO.println s!"════════════════════════════════════════════════════════════════════"
  let rec go (step cur : Nat) : IO Unit := do
    if cur ≤ mod2 then
      IO.println s!"  [Шаг {step}] N = {cur} ≤ 2^{K} ({mod2}) ──▶ ПОПАДАНИЕ В БАЗОВОЕ ОКНО!"
    else if step ≥ maxSteps then
      IO.println s!"  [Шаг {step}] N = {cur} (достигнут лимит {maxSteps} гипершагов)"
    else
      let y := cur % mod2
      let m := cur / mod2
      let (c, s) := evalWindow K y
      let nxt := hyperStep K cur
      let stStr := match tileEnergy K cur with
        | .sink => s!"СТОК (2^{K} > 3^{s}, сжатие)"
        | .level _ => s!"Уровень E_{s} (3^{s} > 2^{K}, рост)"
      let arrow := if nxt < cur then "▼" else "▲"
      IO.println s!"  [Шаг {step}] N = {cur} (y={y}, m={m}) | {stStr} ──{arrow} H_{K}(N) = {nxt}"
      go (step + 1) nxt
  go 0 N

/-- Единый сводный отчёт по Гиперколлатцу H_K (граф E_K + примеры траекторий) -/
def printHyperAtlas (K : Nat := 8) : IO Unit := do
  CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph.printEnergyGraph K
  printHyperTrajectory K 27 15
  printHyperTrajectory K 1987 15
  printHyperTrajectory K (2 ^ 30 + 27) 15


/-- Демонстрационный прогон паспортов для характерных узлов дерева -/
def run : IO Unit := do
  -- for n in [7, 27, 31, 41, 151, 277, 1987] do
  --   printProfile n

  -- printGlossary
  --demoPermutohedra
  --demoBridgesAndResidues
  ---demoCascadeSkeletons
  --demoMosaicTiles

  printHyperAtlas 8
end CollatzRemake.f111e__Atlas
