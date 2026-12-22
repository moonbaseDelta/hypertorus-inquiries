import CollatzRemake.p05__Graph3_Mosaic.f015d__Defs

namespace CollatzRemake.p05__Graph3_Mosaic.f016e__Examples

open CollatzRemake.p04__Graph3_Ternary
open CollatzRemake.p05__Graph3_Mosaic

/-- Подсчёт уникальных `MacroTile` при фиксации композитной пары `(mod 3, mod 2^k)` -/
partial def countCompositeMacros (scanDepth : Nat) (horizon : Nat)
    (targetTile : TileType) (mod2Pow : Nat) (rem2 : Nat) : Nat :=
  let rec insertUnique (x : MacroTile) : List MacroTile → List MacroTile
    | [] => [x]
    | y :: ys => if x == y then y :: ys else y :: insertUnique x ys

  let rec walk (st : TernaryState) (src : FanSource) (d : Nat) (acc : List MacroTile) : List MacroTile :=
    let t := tileOf st src
    let matchMod2 := if mod2Pow <= 1 then true else (st.m % mod2Pow == rem2)
    let acc' :=
      if t == targetTile && matchMod2 then
        insertUnique (extractMacro st src horizon) acc
      else acc
    if d == 0 then acc'
    else
      (ternaryChildren st).foldl (fun cur (e, ch) =>
        walk ch (stepSource st.m e src) (d - 1) cur
      ) acc'

  (walk { m := 1, createdBy := none } .src1 scanDepth []).length

/-- Просмотр всех встречающихся композитных меток вида `mod4 -> Black1/1/3` -/
partial def scanCompositeStates (scanDepth : Nat) (mod2k : Nat) : List (String × Nat) :=
  let rec addFreq (lbl : String) : List (String × Nat) → List (String × Nat)
    | [] => [(lbl, 1)]
    | (k, v) :: rest => if k == lbl then (k, v + 1) :: rest else (k, v) :: addFreq lbl rest

  let rec walk (st : TernaryState) (src : FanSource) (d : Nat) (acc : List (String × Nat)) : List (String × Nat) :=
    let lbl := s!"{mod2k} -> {compositeLabel st src mod2k}"
    let acc' := addFreq lbl acc
    if d == 0 then acc'
    else
      (ternaryChildren st).foldl (fun cur (e, ch) =>
        walk ch (stepSource st.m e src) (d - 1) cur
      ) acc'

  (walk { m := 1, createdBy := none } .src1 scanDepth []).mergeSort (fun a b => a.1 < b.1)


/-- Подсчёт уникальных `MacroTile` при фиксации произвольного модуля `modN` -/
partial def countModN (scanDepth : Nat) (horizon : Nat)
    (targetTile : TileType) (modN : Nat) (remN : Nat) : Nat :=
  let rec insertUnique (x : MacroTile) : List MacroTile → List MacroTile
    | [] => [x]
    | y :: ys => if x == y then y :: ys else y :: insertUnique x ys
  let rec walk (st : TernaryState) (src : FanSource) (d : Nat) (acc : List MacroTile) : List MacroTile :=
    let acc' :=
      if tileOf st src == targetTile && st.m % modN == remN then
        insertUnique (extractMacro st src horizon) acc
      else acc
    if d == 0 then acc'
    else
      (ternaryChildren st).foldl (fun cur (e, ch) =>
        walk ch (stepSource st.m e src) (d - 1) cur
      ) acc'
  (walk { m := 1, createdBy := none } .src1 scanDepth []).length

def run : IO Unit := do
  IO.println "=== 1. Проверка гипотезы: композитные модули (mod 3 + mod 4 / mod 8) ==="
  let target := TileType.black .src1 1
  for h in [1, 2, 3, 4] do
    let allVars := countCompositeMacros 16 h target 1 0
    let m4_1    := countCompositeMacros 16 h target 4 1
    let m4_3    := countCompositeMacros 16 h target 4 3
    let m8_1    := countCompositeMacros 16 h target 8 1
    let m8_5    := countCompositeMacros 16 h target 8 5
    IO.println s!"Горизонт h={h} для {target}:"
    IO.println s!"  Без фильтра mod 2^k    : {allVars} вариантов"
    IO.println s!"  4 -> Black1/1/1 : {m4_1} | 4 -> Black1/1/3 : {m4_3}"
    IO.println s!"  8 -> Black1/1/1 : {m8_1} | 8 -> Black1/1/5 : {m8_5}"

  IO.println "\n=== 2. Реестр живых композитных состояний для mod 4 (глубина 14) ==="
  for (lbl, cnt) in scanCompositeStates 14 4 do
    IO.println s!"  [{cnt}x]  {lbl}"

  -- IO.println "\n=== 3. Проверка 3-адического детерминизма (фиксация mod 9 и mod 27) ==="
  -- -- Проверяем, как остаток mod 9 полностью детерминирует 1-шаговый тайл (всегда 1 вариант!)
  -- for r9 in [1, 4, 7] do -- все остатки mod 9, дающие mod 3 = 1
  --   let c1 := countCompositeMacros 14 1 target 1 0 -- общий случай
  --   -- Фильтруем по mod 9 = r9
  --   let rec countMod9 (rem9 : Nat) : Nat :=
  --     let rec ins (x : MacroTile) : List MacroTile → List MacroTile

  --       | [] => [x] | y :: ys => if x == y then y :: ys else y :: ins x ys
  --     let rec walk (st : TernaryState) (src : FanSource) (d : Nat) (acc : List MacroTile) : List MacroTile :=
  --       let acc' := if tileOf st src == target && st.m % 9 == rem9 then ins (extractMacro st src 1) acc else acc
  --       if d == 0 then acc' else (ternaryChildren st).foldl (fun c (e, ch) => walk ch (stepSource st.m e src) (d - 1) c) acc'
  --     (walk { m := 1, createdBy := none } .src1 14 []).length
  --   IO.println s!"  Black1/1 при mod 9 = {r9}: уникальных 1-шаговых тайлов = {countMod9 r9} (из {c1})"

  -- IO.println "\n=== 4. Расщепление цветов по mod 8 (глубина 14) ==="
  -- for (lbl, cnt) in scanCompositeStates 14 8 do
  --   IO.println s!"  [{cnt}x]  {lbl}"

  IO.println "\n=== 3. Проверка 3-адического детерминизма (mod 9 -> h=1, mod 27 -> h=2) ==="
  for r9 in [1, 4, 7] do
    IO.println s!"  Black1/1 при mod 9 = {r9}: h=1 -> {countModN 14 1 target 9 r9} вариант"
  for r27 in [1, 4, 7, 10, 13, 16, 19, 22, 25] do
    IO.println s!"  Black1/1 при mod 27 = {r27}: h=2 -> {countModN 14 2 target 27 r27} вариант"

  IO.println "\n=== 4. Расщепление цветов по mod 8 (глубина 14) ==="
  for (lbl, cnt) in scanCompositeStates 14 8 do
    IO.println s!"  [{cnt}x]  {lbl}"

  IO.println "\n=== 5. Полная проверка 3-адического детерминизма по ВСЕМ 8 живым тайлам ==="
  let liveTiles : List (TileType × Nat) := [
    (.black .src0 0, 0), (.black .src0 1, 1),
    (.black .src1 0, 0), (.black .src1 1, 1),
    (.red .src0 0, 0),   (.red .src1 0, 0),
    (.red .src0 1, 1),   (.red .src1 1, 1),
    (.blue .src0 0, 0),  (.blue .src1 0, 0),
    (.blue .src0 1, 1),  (.blue .src1 1, 1)
  ]
  for (tile, rem3) in liveTiles do
    let rems9 := [rem3, rem3 + 3, rem3 + 6]
    let varsH1 := rems9.map (fun r9 => countModN 14 1 tile 9 r9)
    let rems27 := (List.range 9).map (fun k => rem3 + 3 * k)
    let varsH2 := rems27.map (fun r27 => countModN 14 2 tile 27 r27)
    IO.println s!"  {tile}: по mod 9 -> {varsH1} | по mod 27 -> {varsH2}"


end CollatzRemake.p05__Graph3_Mosaic.f016e__Examples
