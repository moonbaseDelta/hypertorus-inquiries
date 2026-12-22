import CollatzRemake.p09__Graph6_Permutohedron.f028d__Defs

namespace CollatzRemake.p09__Graph6_Permutohedron.f029e__Examples

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p07__Graph5_FactorSurface
open CollatzRemake.p09__Graph6_Permutohedron

/-- Анализ одного слоя пермутоэдра с заданным вектором намотки `wv` -/
def inspectPermutohedronLayer (label : String) (wv : WindingVector) : IO Unit := do
  let words := generateCanonicalLayer wv
  let hits := words.filterMap fun w =>
    match resolveWordToNat w with
    | some n => some (n, w)
    | none   => none
  let minS := words.foldl (fun acc w => min acc (wordSumS w)) (words.headD [] |> wordSumS)
  let maxS := words.foldl (fun acc w => max acc (wordSumS w)) (words.headD [] |> wordSumS)
  let d := wv.cntB + wv.cntR + wv.cntK0 + wv.cntK1
  let denom : Int := (3 ^ d : Nat)
  IO.println s!"Слой {label} | намотка {wv} (глубина d={d}, 3^d={denom}):"
  IO.println s!"  • Всего канонических перестановок в слое: {words.length}"
  IO.println s!"  • Диапазон S(w)/3^d по слою: [{minS / denom} .. {maxS / denom}]"
  IO.println s!"  • Целых нечётных попаданий (3^d | S(w)): {hits.length}"
  for (n, w) in hits do
    IO.println s!"      -> Число {n}  по слову {w}"

/-- Генерация всех разбиений глубины `d` на 4 неотрицательных слагаемых `(b, r, k0, k1)` -/
def allWindingVectors (d : Nat) : List WindingVector :=
  (List.range (d + 1)).flatMap fun b =>
    (List.range (d + 1 - b)).flatMap fun r =>
      (List.range (d + 1 - b - r)).map fun k0 =>
        let k1 := d - b - r - k0
        { cntB := b, cntR := r, cntK0 := k0, cntK1 := k1 }

/-- Сканирование всех слоёв пермутоэдра на глубинах `1 .. maxD`
    на предмет наличия слоёв-дублетов (`≥ 2` целых нечётных попаданий) -/
def scanExclusionPrinciple (maxD : Nat) : IO Unit := do
  for d in List.range (maxD + 1) do
    if d >= 1 then
      let vectors := allWindingVectors d
      let mut totalLayers := 0
      let mut hit1Layers := 0
      let mut doubletLayers : List (WindingVector × List (Nat × List FreeOp)) := []
      for wv in vectors do
        let words := generateCanonicalLayer wv
        if !words.isEmpty then
          totalLayers := totalLayers + 1
          let hits := words.filterMap fun w =>
            match resolveWordToNat w with
            | some n => some (n, w)
            | none   => none
          if hits.length == 1 then
            hit1Layers := hit1Layers + 1
          else if hits.length >= 2 then
            doubletLayers := doubletLayers ++ [(wv, hits)]
      IO.println s!"Глубина d={d}: непустых слоёв={totalLayers} | с 1 числом={hit1Layers} | с ≥2 числами (дублетов)={doubletLayers.length}"
      for (wv, hits) in doubletLayers.take 5 do
        let nums := hits.map Prod.fst
        IO.println s!"    ★ ДУБЛЕТ в намотке {wv}: числа {nums}"
        for (n, w) in hits do
          IO.println s!"        {n} <== {w}"

/-- Генерация всех внутренне канонических слов (без подслова `[B, K1]`)
    для заданного вектора состава `(cntB, cntR, cntK0, cntK1)`. -/
def generateInternalWords (wv : WindingVector) : List (List FreeOp) :=
  let rec go (rem : Nat) (b r k0 k1 : Nat) (prev : Option FreeOp) : List (List FreeOp) :=
    match rem with
    | 0 => [[]]
    | rem' + 1 =>
        let lB := match b with
          | 0 => []
          | b' + 1 => (go rem' b' r k0 k1 (some .blue)).map (.blue :: ·)
        let lR := match r with
          | 0 => []
          | r' + 1 => (go rem' b r' k0 k1 (some .red)).map (.red :: ·)
        let lK0 := match k0 with
          | 0 => []
          | k0' + 1 => (go rem' b r k0' k1 (some .black0)).map (.black0 :: ·)
        let lK1 := match k1, prev with

          | 0, _ | _, some .blue => []
          | k1' + 1, _ => (go rem' b r k0 k1' (some .black1)).map (.black1 :: ·)
        lB ++ lR ++ lK0 ++ lK1
  let total := wv.cntB + wv.cntR + wv.cntK0 + wv.cntK1
  go total wv.cntB wv.cntR wv.cntK0 wv.cntK1 none

/-- Поиск всех фундаментальных резонансных пар `(P, Q)` одинакового состава длины `L`,
    для которых $3^L \mid (B_Q - B_P)$ и $B_Q > B_P$. -/
def scanResonantBlocks (maxLen : Nat) : IO Unit := do
  for len in List.range (maxLen + 1) do
    if len >= 2 then
      let denom : Int := (3 ^ len : Nat)
      let vectors := allWindingVectors len
      let mut foundPairs : List (WindingVector × List FreeOp × List FreeOp × Int) := []
      for wv in vectors do
        let words := generateInternalWords wv
        -- Перебираем все пары (P, Q) с B_Q > B_P
        for p in words do
          let bP := (compileLWord p).coeffB
          for q in words do
            let bQ := (compileLWord q).coeffB
            if bQ > bP && (bQ - bP) % denom == 0 then
              let jump := (bQ - bP) / denom
              foundPairs := foundPairs ++ [(wv, p, q, jump)]
      IO.println s!"Длина блока L={len} (модуль 3^{len} = {denom}): найдено резонансных осей = {foundPairs.length}"
      for (wv, p, q, jump) in foundPairs.take 12 do
        IO.println s!"  • Состав {wv} | скачок ΔB / 3^{len} = +{jump}:"
        IO.println s!"      {p}  <==>  {q}"


/-- Проверка, является ли пара `(P, Q)` примитивной (не имеет общего префикса и общего суффикса) -/
def isBoundaryTrimmed : List FreeOp → List FreeOp → Bool
  | x :: xs, y :: ys =>
      if x == y then false
      else
        match (x :: xs).reverse, (y :: ys).reverse with
        | lx :: _, ly :: _ => lx != ly
        | _, _ => true
  | _, _ => false

/-- Поиск только НЕПРИВОДИМЫХ (базисных) осей симметрии на длинах `3 .. maxLen`:
    исключаем пары с общими краями и пары, разложимые в цепочку `P -> M -> Q`
    через промежуточное резонансное слово `M` той же длины. -/
def scanIrreducibleAxes (maxLen : Nat) : IO Unit := do
  for len in List.range (maxLen + 1) do
    if len >= 3 then
      let denom : Int := (3 ^ len : Nat)
      let vectors := allWindingVectors len
      let mut primitivePairs : List (WindingVector × List FreeOp × List FreeOp × Int) := []
      for wv in vectors do
        let words := generateInternalWords wv
        -- Все резонансные слова в данном составе сгруппируем по остатку B_w mod 3^len
        for p in words do
          let bP := (compileLWord p).coeffB
          for q in words do
            let bQ := (compileLWord q).coeffB
            if bQ > bP && (bQ - bP) % denom == 0 then
              -- Проверяем, что нет промежуточного слова M (bP < bM < bQ) с тем же остатком
              let hasIntermediate := words.any fun m =>
                let bM := (compileLWord m).coeffB
                bP < bM && bM < bQ && (bM - bP) % denom == 0
              if !hasIntermediate && isBoundaryTrimmed p q then
                let jump := (bQ - bP) / denom
                primitivePairs := primitivePairs ++ [(wv, p, q, jump)]
      IO.println s!"Длина L={len}: НЕПРИВОДИМЫХ базисных осей = {primitivePairs.length}"
      for (wv, p, q, jump) in primitivePairs do
        IO.println s!"  ★ Базис {wv} | скачок = +{jump} · 3^{len}:   {p}  <==>  {q}"



def run : IO Unit := do
  IO.println "=== 1. Матрица констант коммутатора C(x, y) при обмене [x, y] -> [y, x] ==="
  for x in [.blue, .red, .black0, .black1] do
    let row := [.blue, .red, .black0, .black1].map fun y =>
      s!"[{x},{y}]: {commutatorConst x y}"
    IO.println s!"  {String.intercalate "  |  " row}"

  IO.println "\n=== 2. Исследование слоёв пермутоэдра (целые числа из одной намотки) ==="
  inspectPermutohedronLayer "вектор числа 25" { cntB := 2, cntR := 2, cntK0 := 2, cntK1 := 1 }
  inspectPermutohedronLayer "усиленный K1"    { cntB := 2, cntR := 2, cntK0 := 1, cntK1 := 2 }
  inspectPermutohedronLayer "удлинённый B"    { cntB := 3, cntR := 2, cntK0 := 1, cntK1 := 1 }


  IO.println "\n=== 3. Прямая сверка теоремы о коммутаторе (wordSumS_swap_adj) на слове числа 25 ==="
  let u := [FreeOp.black1, FreeOp.black0] -- длина k = 2
  let x := FreeOp.red
  let y := FreeOp.blue
  let v := [FreeOp.black0, FreeOp.blue, FreeOp.red]
  let w1 := u ++ x :: y :: v
  let w2 := u ++ y :: x :: v
  let diffActual := wordSumS w2 - wordSumS w1
  let diffFormula := commutatorConst x y * ((3 ^ u.length : Nat) : Int) * (compileLWord v).coeffA
  IO.println s!"  Слово w1 (число 25): S(w1) = {wordSumS w1}"
  IO.println s!"  Слово w2 (после обмена [R, B] -> [B, R] на глубине 2): S(w2) = {wordSumS w2}"
  IO.println s!"  Реальная разность S(w2) - S(w1) = {diffActual}"
  IO.println s!"  Предсказание теоремы C(R, B) * 3^2 * A_v = {diffFormula} (совпадение: {diffActual == diffFormula})"

  IO.println "\n=== 4. Проверка «принципа запрета» по всем пермутоэдрам (глубины d = 1..4) ==="
  scanExclusionPrinciple 4

  IO.println "\n=== 5. Базис фундаментальных резонансных блоков (осей симметрии) для L = 2..5 ==="
  scanResonantBlocks 5

  IO.println "\n=== 6. Неприводимый базис осей симметрии кристалла (L = 3..5) ==="
  scanIrreducibleAxes 5
end CollatzRemake.p09__Graph6_Permutohedron.f029e__Examples
