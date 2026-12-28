import CollatzRemake.p17__Graph14_Crystallography.f069t__SyngonyClassification
import CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent
import CollatzRemake.p15__Graph12_PermutohedronOrder.f062t__ScaleLowerBound

/-!
# Вычислительные зонды кристаллографии и изомасштабной решётки (`p17__Graph14_Crystallography.f070e__Examples`)
-/

namespace CollatzRemake.p17__Graph14_Crystallography.f070e__Examples

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent
open CollatzRemake.p15__Graph12_PermutohedronOrder

private def stripLeadingRedLocal : List FreeOp → List FreeOp
  | .red :: rest => stripLeadingRedLocal rest
  | ws => ws

private def syngonyLabel (s : SyngonySig) : String :=
  let dim := syngonyDim s
  let gens :=
    [if s.hasB then "B" else "", if s.hasR then "R" else "",
     if s.hasK0 then "K0" else "", if s.hasK1 then "K1" else ""].filter (· ≠ "")
  s!"[{dim}D: {String.intercalate "," gens}]"

/-- 1. Перепись населения всех 8 живых кристаллографических сингоний на N ∈ [3 .. 5001] -/
def inspectSyngonyCensus : IO Unit := do
  IO.println "\n1. Кристаллографическая перепись N ∈ [3 .. 5001] (2500 нечётных чисел) по 8 живым сингониям:"
  let liveSyngonies := all16Syngonies.filter (fun s => s.hasK1)
  for s in liveSyngonies do
    let mut cnt : Nat := 0
    let mut samples : List Nat := []
    for k in List.range 2500 do
      let n := 2 * k + 3
      match reconstructPathFromOne n with
      | none => pure ()
      | some (syr, _) =>
          let wPrim := stripLeadingRedLocal (compressToNormalWord syr)
          if wordSyngony wPrim == s then
            cnt := cnt + 1
            if samples.length < 5 then
              samples := samples ++ [n]
    IO.println s!"  • {syngonyLabel s} : {cnt} чисел | первые представители: {samples}"

/-- 2. Поиск изомасштабных двойников (одинаковый масштаб 2^a / 3^b, но разные пермутоэдры)
       и разложение вектора сдвига по базису Δc = u·e1 + v·e2 -/
def inspectIsoscaleTwins : IO Unit := do
  IO.println "\n2. Изомасштабные двойники на решётке ker(a, b) среди N ∈ [3 .. 1001]:"
  let mut records : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := []
  for k in List.range 500 do
    let n := 2 * k + 3
    match reconstructPathFromOne n with
    | none => pure ()
    | some (syr, _) =>
        let wPrim := stripLeadingRedLocal (compressToNormalWord syr)
        let a := pow2Exp wPrim
        let b := pow3Exp wPrim
        let cb := countOp .blue wPrim
        let cr := countOp .red wPrim
        let ck0 := countOp .black0 wPrim
        let ck1 := countOp .black1 wPrim
        records := records ++ [(a, b, n, cb, cr, ck0, ck1)]
  let mut shown : Nat := 0
  for i in List.range records.length do
    if shown < 8 then
      match records[i]? with
      | none => pure ()
      | some (a1, b1, n1, cb1, cr1, ck0_1, ck1_1) =>
          for j in List.range records.length do
            if j > i && shown < 8 then
              match records[j]? with
              | none => pure ()
              | some (a2, b2, n2, cb2, cr2, ck0_2, ck1_2) =>
                  if a1 == a2 && b1 == b2 && (cb1, cr1, ck0_1, ck1_1) != (cb2, cr2, ck0_2, ck1_2) then
                    let u : Int := -((ck0_2 : Int) - (ck0_1 : Int))
                    let v : Int := (ck1_2 : Int) - (ck1_1 : Int)
                    shown := shown + 1
                    IO.println s!"  • Масштаб 2^{a1}/3^{b1}: N1 = {n1} в {(cb1, cr1, ck0_1, ck1_1)}  ⟷  N2 = {n2} в {(cb2, cr2, ck0_2, ck1_2)}"
                    IO.println s!"      сдвиг по базису ядра: Δc = ({u})·e1 + ({v})·e2 (ΔL = {v})"



/-- Определяет порядок первого появления генераторов {B, R, K0} в примитивном слове W -/
private def firstAppearanceOrder (W : List FreeOp) : List FreeOp :=
  W.foldl (fun acc op =>
    if op == .black1 || acc.contains op then acc else acc ++ [op]
  ) []

/-- Вычисляет порог стерильности cB* (минимальное cB, при котором Q_max < 1) -/
private def criticalBlueLocal (cR cK0 cK1 : Nat) : Nat :=
  let rec go (cb fuel : Nat) : Nat :=
    match fuel with
    | 0 => cb
    | f + 1 =>
        let wMax := List.replicate cK1 .black1 ++ List.replicate cK0 .black0 ++
                    List.replicate cR .red ++ List.replicate cb .blue
        let (num, den) := evalRat wMax (1, 1)
        if num < (den : Int) then cb else go (cb + 1) f
  go 0 (4 * (cR + cK0 + cK1) + 20)

/-- 3. Внутренняя анатомия 3D-сингонии {B, R, K0, K1} на N ∈ [3 .. 5001]:
       разбиение на 6 секторов зарождения, B-доминантность и запас до стерильности -/
def inspect3DSyngonyAnatomy : IO Unit := do
  IO.println "\n3. Внутренняя анатомия 3D-сингонии [3D: B,R,K0,K1] на N ∈ [3 .. 5001]:"
  let sectors : List (List FreeOp) := [
    [.blue, .red, .black0],
    [.blue, .black0, .red],
    [.red, .blue, .black0],
    [.red, .black0, .blue],
    [.black0, .blue, .red],
    [.black0, .red, .blue]
  ]
  for sec in sectors do
    let mut cnt : Nat := 0
    let mut samples : List Nat := []
    for k in List.range 2500 do
      let n := 2 * k + 3
      match reconstructPathFromOne n with
      | none => pure ()
      | some (syr, _) =>
          let wPrim := stripLeadingRedLocal (compressToNormalWord syr)
          let s := wordSyngony wPrim
          if s.hasB && s.hasR && s.hasK0 && s.hasK1 then
            if firstAppearanceOrder wPrim == sec then
              cnt := cnt + 1
              if samples.length < 5 then
                samples := samples ++ [n]
    IO.println s!"  • Сектор (K1 → {sec}) : {cnt} чисел | первые: {samples}"

  let mut total3D : Nat := 0
  let mut blueDom : Nat := 0
  let mut nearCeiling : Nat := 0
  let mut minMargin : Nat := 999
  let mut minMarginN : Nat := 0
  for k in List.range 2500 do
    let n := 2 * k + 3
    match reconstructPathFromOne n with
    | none => pure ()
    | some (syr, _) =>
        let wPrim := stripLeadingRedLocal (compressToNormalWord syr)
        let s := wordSyngony wPrim
        if s.hasB && s.hasR && s.hasK0 && s.hasK1 then
          total3D := total3D + 1
          let cb := countOp .blue wPrim
          let cr := countOp .red wPrim
          let ck0 := countOp .black0 wPrim
          let ck1 := countOp .black1 wPrim
          if cb > cr + ck0 + ck1 then
            blueDom := blueDom + 1
          let cbStar := criticalBlueLocal cr ck0 ck1
          let margin := if cbStar > cb then cbStar - cb else 0
          if margin ≤ 3 then
            nearCeiling := nearCeiling + 1
          if margin < minMargin then
            minMargin := margin
            minMarginN := n
  IO.println s!"  • B-доминантных слов в 3D (cB > cR + cK0 + cK1): {blueDom} из {total3D} ({(100 * blueDom) / total3D}%)"
  IO.println s!"  • В приповерхностной коре (запас до стерильности cB* - cB ≤ 3): {nearCeiling} из {total3D} (мин. запас = {minMargin} при N = {minMarginN})"

private def invToMaxLocal : List FreeOp → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => opRank x < opRank y)).length + invToMaxLocal xs

/-- 4. Зонд Закона Отступа в 3D-сингонии на N ∈ [3 .. 13001]:
       отслеживает минимальное число инверсий minInv(L) и минимальный запас до стерильности cB* - cB
       в зависимости от длины слова L -/
def inspect3DInversionFloor : IO Unit := do
  IO.println "\n4. Зонд Закона Отступа в 3D-сингонии (минимальные инверсии и запас по синим по диапазонам длины L):"
  let buckets : List (Nat × Nat × String) := [
    (5, 9,   "L ∈ [5 .. 9]   (короткие 3D-слова)"),
    (10, 19, "L ∈ [10 .. 19] (средние 3D-слова)"),
    (20, 34, "L ∈ [20 .. 34] (длинные 3D-слова)"),
    (35, 99, "L ≥ 35         (глубокие 3D-траектории)")
  ]
  for (lo, hi, label) in buckets do
    let mut cnt : Nat := 0
    let mut minInv : Nat := 999999
    let mut minInvN : Nat := 0
    let mut minMargin : Nat := 999999
    let mut minMarginN : Nat := 0
    for k in List.range 6500 do
      let n := 2 * k + 3
      match reconstructPathFromOne n with
      | none => pure ()
      | some (syr, _) =>
          let wPrim := stripLeadingRedLocal (compressToNormalWord syr)
          let len := wPrim.length
          let s := wordSyngony wPrim
          if s.hasB && s.hasR && s.hasK0 && s.hasK1 && len ≥ lo && len ≤ hi then
            cnt := cnt + 1
            let inv := invToMaxLocal wPrim
            if inv < minInv then
              minInv := inv
              minInvN := n
            let cb := countOp .blue wPrim
            let cr := countOp .red wPrim
            let ck0 := countOp .black0 wPrim
            let ck1 := countOp .black1 wPrim
            let cbStar := criticalBlueLocal cr ck0 ck1
            let margin := if cbStar > cb then cbStar - cb else 0
            if margin < minMargin then
              minMargin := margin
              minMarginN := n
    if cnt > 0 then
      IO.println s!"  • {label}: {cnt} слов | minInv = {minInv} (N = {minInvN}) | min(cB* - cB) = {minMargin} (N = {minMarginN})"
    else
      IO.println s!"  • {label}: 0 слов"


def run : IO Unit := do
  --inspectSyngonyCensus
  --inspectIsoscaleTwins
  --inspect3DSyngonyAnatomy
  inspect3DInversionFloor

end CollatzRemake.p17__Graph14_Crystallography.f070e__Examples
