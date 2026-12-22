import CollatzRemake.p10__Graph7_ResonanceGroup.f031d__Defs
import CollatzRemake.p09__Graph6_Permutohedron.f029e__Examples

namespace CollatzRemake.p10__Graph7_ResonanceGroup.f032e__Examples

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p07__Graph5_FactorSurface
open CollatzRemake.p09__Graph6_Permutohedron
open CollatzRemake.p09__Graph6_Permutohedron.f029e__Examples
open CollatzRemake.p10__Graph7_ResonanceGroup

/-- Построение полной орбиты (связной компоненты) слова `startW` под действием генераторов `gens` -/
def computeOrbit (gens : List ResonanceOp) (startW : List FreeOp) : List (List FreeOp) :=
  let rec bfs (fuel : Nat) (queue : List (List FreeOp)) (visited : List (List FreeOp)) : List (List FreeOp) :=
    match fuel, queue with

    | 0, _ | _, [] => visited
    | f + 1, cur :: rest =>
        let nexts := (resonanceNeighbors gens cur).map (fun (_, _, _, w') => w')
        let fresh := nexts.filter (fun w' => !visited.contains w')
        bfs f (rest ++ fresh) (visited ++ fresh)
  bfs 5000 [startW] [startW]

/-- Подсчёт числа связных орбит, на которые генераторы `gens` разбивают список слов `targetWords` -/
def countOrbitComponents (gens : List ResonanceOp) (targetWords : List (List FreeOp)) : List (List (List FreeOp)) :=
  let rec loop (fuel : Nat) (rem : List (List FreeOp)) (comps : List (List (List FreeOp))) : List (List (List FreeOp)) :=
    match fuel, rem with

    | 0, _ | _, [] => comps
    | f + 1, w :: rest =>
        let orb := computeOrbit gens w
        let inOrb := targetWords.filter (fun x => orb.contains x)
        let stillRem := rest.filter (fun x => !orb.contains x)
        loop f stillRem (comps ++ [inOrb])
  loop (targetWords.length + 1) targetWords []

/-- Проверка полноты базиса `basisGeneratorsUpTo4` на всех мультиплетах глубин `5 .. maxD` -/
def analyzeGroupTransitivity (maxD : Nat) : IO Unit := do
  for d in List.range (maxD + 1) do
    if d >= 5 then
      let vectors := allWindingVectors d
      let mut totalMultiplets := 0
      let mut singleOrbitCount := 0
      let mut splitCases : List (WindingVector × List (List Nat)) := []
      for wv in vectors do
        let words := generateCanonicalLayer wv
        let hits := words.filterMap fun w =>
          match resolveWordToNat w with
          | some n => some (n, w)
          | none   => none
        if hits.length >= 2 then
          totalMultiplets := totalMultiplets + 1
          let hitWords := hits.map Prod.snd
          let comps := countOrbitComponents basisGeneratorsUpTo4 hitWords
          if comps.length == 1 then
            singleOrbitCount := singleOrbitCount + 1
          else
            let numComps := comps.map fun c =>
              c.filterMap resolveWordToNat
            splitCases := splitCases ++ [(wv, numComps)]
      IO.println s!"Глубина d={d}: всего мультиплетов={totalMultiplets} | склеено в 1 ось базисом L≤4: {singleOrbitCount} | расщеплено: {splitCases.length}"
      for (wv, numComps) in splitCases.take 4 do
        IO.println s!"    ⚡ Расщепление в намотке {wv}: отдельные орбиты {numComps}"

/-- Детальный разбор расщеплённых орбит на глубине `d`:
    показывает конкретные слова, разделённые барьером длины ≥ 5. -/
def inspectSplitOrbits (d : Nat) : IO Unit := do
  let vectors := allWindingVectors d
  for wv in vectors do
    let words := generateCanonicalLayer wv
    let hits := words.filterMap fun w =>
      match resolveWordToNat w with
      | some n => some (n, w)
      | none   => none
    if hits.length >= 2 then
      let hitWords := hits.map Prod.snd
      let comps := countOrbitComponents basisGeneratorsUpTo4 hitWords
      if comps.length >= 2 then
        IO.println s!"  • Расщеплённый слой {wv} ({comps.length} орбиты):"
        for (c, idx) in comps.zip (List.range comps.length) do
          IO.println s!"      Орбита #{idx + 1}:"
          for w in c do
            IO.println s!"        Число {resolveWordToNat w} <== {w}"

/-- Анализ заселённости фасет (граней коразмерности 1) пермутоэдра на глубине `d`:
    проверяет, на каких входных гранях (первая буква) и выходных гранях (последняя буква)
    концентрируются все живые нечётные числа. -/
def analyzeFacetDistribution (d : Nat) : IO Unit := do
  let vectors := allWindingVectors d
  let mut totalHits := 0
  let mut startB := 0; let mut startK0 := 0; let mut startK1 := 0
  let mut endB := 0; let mut endR := 0; let mut endK0 := 0; let mut endK1 := 0
  for wv in vectors do
    let words := generateCanonicalLayer wv
    for w in words do
      if (resolveWordToNat w).isSome then
        totalHits := totalHits + 1
        match w.head? with
        | some .blue   => startB := startB + 1
        | some .black0 => startK0 := startK0 + 1
        | some .black1 => startK1 := startK1 + 1
        | _            => pure ()
        match w.getLast? with
        | some .blue   => endB := endB + 1
        | some .red    => endR := endR + 1
        | some .black0 => endK0 := endK0 + 1
        | some .black1 => endK1 := endK1 + 1
        | _            => pure ()
  IO.println s!"Глубина d={d} (всего живых нечётных чисел = {totalHits}):"
  IO.println s!"  • Входные фасеты (первая буква слова):  B={startB} | R=0 (запрещено) | K0={startK0} | K1={startK1}"
  IO.println s!"  • Выходные фасеты (последняя буква слова): B={endB} | R={endR} | K0={endK0} | K1={endK1}"

/-- Автоматический генератор всех неприводимых резонансных операторов длины `L ∈ [3 .. maxLen]` -/
def generateBasisUpTo (maxLen : Nat) : List ResonanceOp :=
  let rec build (fuel : Nat) (len : Nat) (acc : List ResonanceOp) : List ResonanceOp :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if len > maxLen then acc
        else
          let denom : Int := (3 ^ len : Nat)
          let vectors := allWindingVectors len
          let newOps := vectors.foldl (fun opsAcc wv =>
            let words := generateInternalWords wv
            words.foldl (fun opsAcc2 p =>
              let bP := (compileLWord p).coeffB
              words.foldl (fun opsAcc3 q =>
                let bQ := (compileLWord q).coeffB
                if bQ > bP && (bQ - bP) % denom == 0 then
                  let orbShort := computeOrbit (acc ++ opsAcc3) p
                  if !orbShort.contains q then
                    let jump := (bQ - bP) / denom
                    opsAcc3 ++ [{ name := s!"τ{len}_{opsAcc3.length + 1}", lhs := p, rhs := q, len := len, jump := jump }]
                  else opsAcc3
                else opsAcc3
              ) opsAcc2
            ) opsAcc
          ) []
          build f (len + 1) (acc ++ newOps)
  build (maxLen + 1) 3 []


/-- Сравнение транзитивности группы при расширении базиса генераторов с `L ≤ 4` до `L ≤ 5` -/
def compareHierarchyTransitivity (maxD : Nat) : IO Unit := do
  let gens4 := generateBasisUpTo 4
  let gens5 := generateBasisUpTo 5
  IO.println s!"Размер базиса: |G(L≤4)| = {gens4.length} операторов | |G(L≤5)| = {gens5.length} операторов"
  for d in List.range (maxD + 1) do
    if d >= 5 then
      let vectors := allWindingVectors d
      let mut totalMult := 0
      let mut glued4 := 0
      let mut glued5 := 0
      let mut stillSplit5 : List (WindingVector × List (List Nat)) := []
      for wv in vectors do
        let words := generateCanonicalLayer wv
        let hits := words.filterMap fun w =>
          match resolveWordToNat w with
          | some n => some (n, w)
          | none   => none
        if hits.length >= 2 then
          totalMult := totalMult + 1
          let hitWords := hits.map Prod.snd
          if (countOrbitComponents gens4 hitWords).length == 1 then
            glued4 := glued4 + 1
          let comps5 := countOrbitComponents gens5 hitWords
          if comps5.length == 1 then
            glued5 := glued5 + 1
          else
            let numComps := comps5.map fun c => c.filterMap resolveWordToNat
            stillSplit5 := stillSplit5 ++ [(wv, numComps)]
      IO.println s!"Глубина d={d} (мультиплетов={totalMult}):"
      IO.println s!"  • Склеено базисом L≤4: {glued4} / {totalMult}"
      IO.println s!"  • Склеено базисом L≤5: {glued5} / {totalMult}  (осталось расщеплено: {stillSplit5.length})"
      for (wv, numComps) in stillSplit5.take 3 do
        IO.println s!"      ⚡ Не склеено даже на L≤5 в {wv}: орбиты {numComps}"

/-- Распределение всех живых нечётных чисел по 4 кромкам `[K1, X, ...]`
    внутри входной фасеты `K1` на глубинах `d = 2 .. maxD`. -/
def analyzeK1Edges (maxD : Nat) : IO Unit := do
  for d in List.range (maxD + 1) do
    if d >= 2 then
      let vectors := allWindingVectors d
      let mut total := 0
      let mut k1B := 0; let mut k1R := 0; let mut k1K0 := 0; let mut k1K1 := 0
      for wv in vectors do
        let words := generateCanonicalLayer wv
        for w in words do
          if (resolveWordToNat w).isSome then
            total := total + 1
            match w with
            | .black1 :: .blue   :: _ => k1B  := k1B  + 1
            | .black1 :: .red    :: _ => k1R  := k1R  + 1
            | .black1 :: .black0 :: _ => k1K0 := k1K0 + 1
            | .black1 :: .black1 :: _ => k1K1 := k1K1 + 1
            | _                       => pure ()
      IO.println s!"Глубина d={d} (всего={total}):  [K1, B]={k1B}  |  [K1, R]={k1R}  |  [K1, K0]={k1K0}  |  [K1, K1]={k1K1}"

/-- Анализ иерархии живых стволов (префиксов длины `k = 1..5`):
    показывает, какие префиксы длины `k` являются целыми числами,
    сколько из них не кратны 3 (способны расти дальше)
    и сколько потомков на глубине `d = 8` живёт на каждом стволе! -/
def analyzeTrunkHierarchy (maxPrefixLen : Nat) (targetDepth : Nat) : IO Unit := do
  let allTargetWords := (allWindingVectors targetDepth).flatMap generateCanonicalLayer
  let liveTargetWords := allTargetWords.filter (fun w => (resolveWordToNat w).isSome)
  for k in List.range (maxPrefixLen + 1) do
    if k >= 1 then
      let prefixes := (allWindingVectors k).flatMap generateCanonicalLayer
      let livePrefixes := prefixes.filterMap fun p =>
        match resolveWordToNat p with
        | some n => some (n, p)
        | none   => none
      IO.println s!"Этаж стволов k={k}: всего канонических префиксов={prefixes.length} | ЦЕЛЫХ (живых)={livePrefixes.length}"
      for (n, p) in livePrefixes do
        let descendants := liveTargetWords.filter (fun w => w.take k == p)
        let mod3Tag := if n % 3 == 0 then " [ЛИСТ: n % 3 == 0, тупик!]" else ""
        IO.println s!"  • Ствол {p}  ==>  число {n}{mod3Tag}  |  потомков на глубине d={targetDepth}: {descendants.length}"


def run : IO Unit := do
  IO.println "=== 1. Проверка валидности базисных генераторов группы (L ≤ 4) ==="
  for g in basisGeneratorsUpTo4 do
    IO.println s!"  • {g}  | valid = {g.isValid}"

  IO.println "\n=== 2. Проверка транзитивности группы (L ≤ 4) на всех мультиплетах d = 5..8 ==="
  analyzeGroupTransitivity 8

  IO.println "\n=== 3. Граф переходов вдоль оси триплета (B=0, R=0, K0=1, K1=7) ==="
  let wStart := [FreeOp.black1, .black0, .black1, .black1, .black1, .black1, .black1, .black1]
  let orb := computeOrbit basisGeneratorsUpTo4 wStart
  IO.println s!"Размер орбиты из слова числа {resolveWordToNat wStart}: {orb.length} слов(а)"
  for w in orb do
    IO.println s!"  • Число {resolveWordToNat w} <== {w}"
    for (g, dir, pos, w') in resonanceNeighbors basisGeneratorsUpTo4 w do
      let arrow := if dir then "-->" else "<--"
      IO.println s!"      {arrow} [{g.name} @ pos={pos}] ==> {resolveWordToNat w'}"

  IO.println "\n=== 4. Анатомия расщеплённых орбит на глубине d = 7 (барьер L ≥ 5) ==="
  inspectSplitOrbits 7

  IO.println "\n=== 5. Геометрия фасет (граней) кристалла на глубинах d = 5..8 ==="
  for d in [5, 6, 7, 8] do
    analyzeFacetDistribution d

  IO.println "\n=== 6. Иерархия транзитивности: расширение группы с L ≤ 4 до L ≤ 5 (d = 5..8) ==="
  compareHierarchyTransitivity 8

  IO.println "\n=== 7. Распределение живых нечётных чисел по кромкам [K1, X, ...] (d = 2..8) ==="
  analyzeK1Edges 8

  IO.println "\n=== 8. Иерархия стволов (префиксов k = 1..5) и их плотность на глубине d = 8 ==="
  analyzeTrunkHierarchy 5 8

end CollatzRemake.p10__Graph7_ResonanceGroup.f032e__Examples
