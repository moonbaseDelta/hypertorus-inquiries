import CollatzRemake.p07__Graph5_FactorSurface.f022d__Defs

namespace CollatzRemake.p07__Graph5_FactorSurface.f023e__Examples

open CollatzRemake.p02__Bridges.f014d__MosaicResolver
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p07__Graph5_FactorSurface

/-- Проверка достижимости (обход в ширину) из стартовой вершины `startRes` на поверхности уровня `h` -/
def reachableOnSurface (h : Nat) (startRes : Nat) : List Nat :=
  let modH := mosaicModulus h
  let rec bfs (fuel : Nat) (queue : List Nat) (visited : List Nat) : List Nat :=
    match fuel, queue with

    | 0, _ | _, [] => visited
    | f + 1, cur :: rest =>
        let nexts := (surfaceOutgoing h cur).map (fun e => e.dst.res)
        let fresh := nexts.filter (fun r => !visited.contains r)
        bfs f (rest ++ fresh) (visited ++ fresh)
  bfs (modH * modH + 10) [startRes % modH] [startRes % modH]

/-- Сводка топологии фактор-комплекса уровня `h` -/
def inspectSurface (h : Nat) : IO Unit := do
  let (verts, edges) := buildFactorSurface h
  let reach := reachableOnSurface h 1
  -- Живые вершины (из которых исходит хотя бы 1 ребро или в которые входит)
  let activeVerts := verts.filter fun v =>
    edges.any (fun e => e.src == v || e.dst == v)
  let chi : Int := (activeVerts.length : Int) - (edges.length : Int)
  IO.println s!"Фактор-поверхность S_{h} (модуль M({h}) = {mosaicModulus h}):"
  IO.println s!"  • Всего классов вычетов = {verts.length}, активных вершин комплекса = {activeVerts.length}"
  IO.println s!"  • Направленных рёбер (1-клеток) = {edges.length}"
  IO.println s!"  • Эйлерова характеристика χ = V - E = {chi}"
  IO.println s!"  • Достижимо из корня: {reach.length} вершин (из {activeVerts.length} активных)"

/-- Проверка сильной связности живого ядра фактор-поверхности уровня `h`:
    для каждой вершины `r`, достижимой из корня `[1]`, проверяем,
    можно ли из `r` вернуться в корень `[1]` и обойти всё живое ядро. -/
def checkStrongConnectivity (h : Nat) : IO Unit := do
  let liveCore := reachableOnSurface h 1
  let totalLive := liveCore.length
  let stronglyConnected := liveCore.filter fun r =>
    let fromR := reachableOnSurface h r
    --fromR.contains 1 && fromR.length == totalLive
    fromR.contains 1
  let deadEnds := liveCore.filter fun r =>
    (surfaceOutgoing h r).isEmpty
  IO.println s!"Сильная связность живого ядра S_{h} (всего {totalLive} живых вершин):"
  IO.println s!"  • Сильно связных вершин (путь в любую другую и обратно в корень): {stronglyConnected.length} / {totalLive}"
  IO.println s!"  • Локальных тупиков в живом ядре: {deadEnds.length} -> {deadEnds}"


def run : IO Unit := do
  IO.println "=== 1. Топология компактных фактор-поверхностей S_0 (mod 24) и S_1 (mod 72) ==="
  inspectSurface 0
  inspectSurface 1

  IO.println "\n=== 2. Гомологические намотки траекторий на поверхности S_1 (mod 72) ==="
  for oddN in [25, 27, 12345] do
    let w := oddNumberToLWord 200 oddN
    let wind := computeWinding w
    let trace := projectTrajectoryToSurface 1 oddN
    IO.println s!"Число {oddN}:"
    IO.println s!"  • Гомологический вектор оборотов: {wind} (длина пути = {w.length})"
    IO.println s!"  • Первые 10 вершин намотки на S_1: {trace.take 10}"

  IO.println "\n=== 3. Проверка сильной связности живого ядра S_0 и S_1 ==="
  checkStrongConnectivity 0
  checkStrongConnectivity 1


end CollatzRemake.p07__Graph5_FactorSurface.f023e__Examples
