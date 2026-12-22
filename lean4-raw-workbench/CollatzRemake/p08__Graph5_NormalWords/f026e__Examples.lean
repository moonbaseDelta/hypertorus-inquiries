import CollatzRemake.p08__Graph5_NormalWords.f025d__Defs

namespace CollatzRemake.p08__Graph5_NormalWords.f026e__Examples

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p08__Graph5_NormalWords

/-- Проверка полного отсутствия коллизий в `ℚ` среди всех канонических слов глубины ≤ `maxDepth` -/
def verifyNoCollisions (maxDepth : Nat) : IO Unit := do
  let rec insertHit (q : QNum) (w : List FreeOp) : List (QNum × List (List FreeOp)) → List (QNum × List (List FreeOp))
    | [] => [(q, [w])]
    | (k, ws) :: rest =>
        if k == q then (k, ws ++ [w]) :: rest
        else (k, ws) :: insertHit q w rest

  let rec walk (q : QNum) (w : List FreeOp) (prev : Option FreeOp) (d : Nat)
      (acc : List (QNum × List (List FreeOp))) : List (QNum × List (List FreeOp)) :=
    let acc' := insertHit q w acc
    match d with
    | 0 => acc'
    | d' + 1 =>
        (nextNormalOps prev).foldl (fun curAcc op =>
          walk (freeStepDown op q) (w ++ [op]) (some op) d' curAcc
        ) acc'

  let allHits := walk (QNum.ofNat 1) [] none maxDepth []
  let collisions := allHits.filter (fun (_, ws) => ws.length > 1)
  IO.println s!"Уникальных узлов на глубине ≤ {maxDepth}: {allHits.length}"
  IO.println s!"Коллизий (телепортаций) среди канонических слов: {collisions.length}"

/-- Подсчёт числа канонических слов по слоям (рост ветвления с собственным числом 2 + √3 ≈ 3.732) -/
def scanNormalGrowth (maxDepth : Nat) : IO Unit := do
  let rec loop (d : Nat) (layer : List (Option FreeOp)) : IO Unit := do
    IO.println s!"Слой {d}: канонических слов = {layer.length} (против 4^{d} = {4 ^ d})"
    if d < maxDepth then
      let nextLayer := layer.flatMap fun prev =>
        (nextNormalOps prev).map some
      loop (d + 1) nextLayer
  loop 0 [none]

def run : IO Unit := do
  IO.println "=== 1. Проверка отсутствия коллизий в ℚ (глубина ≤ 5) ==="
  verifyNoCollisions 5

  IO.println "\n=== 2. Рост числа канонических слов (собственное число 2 + √3 ≈ 3.732) ==="
  scanNormalGrowth 6

  IO.println "\n=== 3. Канонические L-слова для нечётных чисел и проверка isNormalRootWord ==="
  for oddN in [5, 13, 21, 25, 27, 12345] do
    let w := oddNumberToLWord 200 oddN
    let wn := normalizeRootWord w
    let hit := resolveWordToNat wn
    IO.println s!"Число {oddN}: канонично? {isNormalRootWord w} | длина={wn.length} | сверка={hit}"

end CollatzRemake.p08__Graph5_NormalWords.f026e__Examples
