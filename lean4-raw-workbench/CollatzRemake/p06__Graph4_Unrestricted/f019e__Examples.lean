import CollatzRemake.p06__Graph4_Unrestricted.f018d__Defs

namespace CollatzRemake.p06__Graph4_Unrestricted.f019e__Examples

open CollatzRemake.p06__Graph4_Unrestricted

/-- Визуализация дерева L-системы с показом и несокращённой дроби `LNode`,
    и сокращённого значения `QNum` (подсвечивает живые нечётные числа `[ODD]`) -/
partial def renderLSystemTree (node : LNode) (maxDepth : Nat)
    (prefixStr : String := "") (edgeLbl : String := "ROOT") : String :=
  let q := node.toQNum
  let tag := if q.isLiveOdd then s!"[ODD = {q}]" else if q.den == 1 then s!"[ROOT = {q}]" else s!"({q})"
  let line := s!"{prefixStr}{edgeLbl}── {node}  {tag}\n"
  if maxDepth == 0 then line
  else
    let kids := lSystemChildren node
    let rec renderKids : List (FreeOp × LNode) → String
      | [] => ""
      | [(op, ch)] =>
          renderLSystemTree ch (maxDepth - 1) (prefixStr ++ "    ") s!"└─{op}"
      | (op, ch) :: rest =>
          renderLSystemTree ch (maxDepth - 1) (prefixStr ++ "│   ") s!"├─{op}" ++ renderKids rest
    line ++ renderKids kids

/-- Подсчёт доли живых нечётных чисел (`den = 1, num > 1`) по слоям 4-арной L-системы -/
def scanOddSkeleton (maxDepth : Nat) : IO Unit := do
  let rec loop (d : Nat) (layer : List QNum) : IO Unit := do
    let total := layer.length
    let odds := layer.filter QNum.isLiveOdd
    IO.println s!"Слой {d} (всего 4^{d} = {total}): нечётных узлов = {odds.length} (первые 10)-> {odds.take 10}"
    if d < maxDepth then
      let nextLayer := layer.flatMap fun q => (freeChildren q).map Prod.snd
      loop (d + 1) nextLayer
  loop 0 [QNum.ofNat 1]


/-- Применение цепочки операций `List FreeOp` к рациональному числу `q` -/
def applyWordQ (w : List FreeOp) (q : QNum) : QNum :=
  w.foldl (fun cur op => freeStepDown op cur) q

/-- Поиск «телепортаций» (коллизий): разных L-слов глубины ≤ `maxDepth`,
    приводящих из корня `1` в одну и ту же сокращённую дробь `q ∈ ℚ` -/
def scanTeleportations (maxDepth : Nat) : IO Unit := do
  -- Храним (дробь, список слов, которые в неё попали)
  let rec insertHit (q : QNum) (w : List FreeOp) : List (QNum × List (List FreeOp)) → List (QNum × List (List FreeOp))
    | [] => [(q, [w])]
    | (k, ws) :: rest =>
        if k == q then (k, ws ++ [w]) :: rest
        else (k, ws) :: insertHit q w rest

  let rec walk (q : QNum) (w : List FreeOp) (d : Nat)
      (acc : List (QNum × List (List FreeOp))) : List (QNum × List (List FreeOp)) :=
    let acc' := insertHit q w acc
    match d with
    | 0 => acc'
    | d' + 1 =>
        [.blue, .red, .black0, .black1].foldl (fun curAcc op =>
          walk (freeStepDown op q) (w ++ [op]) d' curAcc
        ) acc'

  let allHits := walk (QNum.ofNat 1) [] maxDepth []
  let collisions := allHits.filter (fun (_, ws) => ws.length > 1)
  IO.println s!"Найдено точек телепортации (коллизий в ℚ) на глубине ≤ {maxDepth}: {collisions.length}"
  for (q, ws) in collisions.take 12 do
    IO.println s!"  Узел {q}  <==  {ws}"

def run : IO Unit := do
  IO.println "=== 1. Свободная 4-арная L-система от корня 1 (сверка с ручным расчётом!) ==="
  IO.println (renderLSystemTree { rawNum := 1, depth := 0 } 3)

  IO.println "=== 2. Скелет нечётных чисел внутри 4-арного дерева (слои 0..5) ==="
  scanOddSkeleton 5

  IO.println "\n=== 3. Проверка обратимости в ℚ на произвольной дроби q = 7/5 ==="
  let q0 := QNum.mkNorm 7 5
  for op in [.blue, .red, .black0, .black1] do
    let down := freeStepDown op q0
    let back := freeStepUp op down
    IO.println s!"  {q0} --({op})--> {down} --(inv {op})--> {back}"

  IO.println "\n=== 4. Отрицательные циклы Коллатца в 4-арной L-системе ==="
  let neg1 := applyWordQ [.blue] (QNum.mkNorm (-1) 1)
  let neg5 := applyWordQ [.red, .blue] (QNum.mkNorm (-5) 1)
  let neg17 := applyWordQ [.blue, .blue, .blue, .red, .blue, .blue, .red] (QNum.mkNorm (-17) 1)
  IO.println s!"  Цикл -1  по слову [B]:                 -1 ==> {neg1}"
  IO.println s!"  Цикл -5  по слову [R, B]:              -5 ==> {neg5}"
  IO.println s!"  Цикл -17 по слову [B,B,B,R,B,B,R]:    -17 ==> {neg17}"

  IO.println "\n=== 5. Карта «телепортаций» (коллизий в ℚ) на глубине ≤ 4 ==="
  scanTeleportations 4


end CollatzRemake.p06__Graph4_Unrestricted.f019e__Examples
