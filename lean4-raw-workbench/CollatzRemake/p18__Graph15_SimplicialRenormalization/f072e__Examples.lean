import CollatzRemake.p18__Graph15_SimplicialRenormalization.f071d__Defs

/-!
# Вычислительные зонды постредукторных графов $\mathcal{G}_K$ и отсечения над-плиток
-/

namespace CollatzRemake.p18__Graph15_SimplicialRenormalization.f072e__Examples

/-- Сводный отчёт по постредукторному графу $\mathcal{G}_K$ -/
def inspectPostGraph (K : Nat) (showNodes : Bool := false) : IO Unit := do
  let g := buildPostReductorGraph K
  let surviveNodes := g.nodes.length
  let totalEdges := g.edges.length
  let excisedEdges := (g.edges.filter (fun e => e.edgeExcised)).length
  let liveEdges := totalEdges - excisedEdges
  let pct1 := if g.totalOddTiles == 0 then 0 else (100 * g.excisedCount) / g.totalOddTiles
  let pct2 := if totalEdges == 0 then 0 else (100 * excisedEdges) / totalEdges
  IO.println s!"══════════════════════════════════════════════════════════"
  IO.println s!" ПОСТРЕДУКТОРНЫЙ ГРАФ G_{K} (окно K = {K} бит, всего нечётных плиток = {g.totalOddTiles})"
  IO.println s!"══════════════════════════════════════════════════════════"
  IO.println s!"  • Ярус 1 (отсечение 0-симплексов) : отсечено {g.excisedCount} / {g.totalOddTiles} ({pct1}%), выжило вершин M_{K} = {surviveNodes}"
  IO.println s!"  • Ярус 2 (отсечение 1-симплексов) : из {totalEdges} переходов u → v отсечено {excisedEdges} ({pct2}%), выжило рёбер = {liveEdges}"
  if showNodes then
    IO.println s!"  • Реестр перенумерованных вершин G_{K} (с трекингом исходного класса mod 2^{K}):"
    for nd in g.nodes do
      IO.println s!"      [Node #{nd.id}] ⟷ исходный класс y ≡ {nd.tile.res} (mod {2^K}) | c = {nd.tile.outBase}, s = {nd.tile.oddSteps} (3^{nd.tile.oddSteps} > 2^{K})"

/-- Пошаговый пример переходов в постредукторном графе G_6 с новой нумерацией вершин -/
def inspectG6Transitions : IO Unit := do
  let g := buildPostReductorGraph 6
  IO.println "\n=== ЖИВЫЕ РЁБРА (НЕОТСЕЧЁННЫЕ 1-СИМПЛЕКСЫ) В ПОСТРЕДУКТОРНОМ ГРАФЕ G_6 ==="
  for e in g.edges do
    if !e.edgeExcised then
      IO.println s!"  • Node #{e.srcId} ──(m = {e.gluingMult})──▶ Node #{e.dstId} | над-плитка Y ≡ {e.compositeTile.res} (mod 2^12 = 4096), s_total = {e.compositeTile.oddSteps}"

/-- Зонд смешанных над-плиток второго порядка (Упрямый u → Любой w на горизонте 2K):
    показывает, какая доля из всех 2^K продолжений упрямой вершины u
    мгновенно схлопывается в сжимающую над-плитку глубины 2K (2^{2K} > 3^{s_u + s_w}) -/
def inspectMixedSuperTiles (K : Nat) : IO Unit := do
  let g := buildPostReductorGraph K
  let totalOdd := 2 ^ (K - 1)
  let allTiles := (List.range totalOdd).map (fun i => buildSuperTile K (2 * i + 1))
  let mod2 := 2 ^ K
  let mut totalBranches : Nat := 0
  let mut excisedBranches : Nat := 0
  IO.println s!"\n=== СПЕКТР СМЕШАННЫХ НАД-ПЛИТОК ВТОРОГО ПОРЯДКА (ГОРИЗОНТ 2K = {2 * K} БИТ, ОКНО K = {K}) ==="
  for nd in g.nodes do
    let mut nodeExcised : Nat := 0
    for w in allTiles do
      let m := solveGluingMult K nd.tile.outBase nd.tile.oddSteps w.res
      let yComp := nd.tile.res + mod2 * m
      let compTile := buildSuperTile (2 * K) yComp
      if compTile.isContracting then
        nodeExcised := nodeExcised + 1
    -- Учитываем все 2^K значений m (включая чётные выходы, которые делятся на 2 ещё быстрее!)
    let mut allMExcised : Nat := 0
    for m in List.range mod2 do
      let yComp := nd.tile.res + mod2 * m
      let compTile := buildSuperTile (2 * K) yComp
      if compTile.isContracting then
        allMExcised := allMExcised + 1
    totalBranches := totalBranches + mod2
    excisedBranches := excisedBranches + allMExcised
    if nd.id < 6 || nd.id == g.nodes.length - 1 then
      let pct := (100 * allMExcised) / mod2
      IO.println s!"  • [Node #{nd.id}] (y ≡ {nd.tile.res} mod {mod2}, s_u = {nd.tile.oddSteps}): вырезано {allMExcised} / {mod2} продолжений ({pct}%)"
  let totalPct := if totalBranches == 0 then 0 else (100 * excisedBranches) / totalBranches
  IO.println s!"  => Итого по всем {g.nodes.length} упрямым вершинам G_{K}: на 2-м окне вырезается {excisedBranches} / {totalBranches} ветвей ({totalPct}%)!"


def run : IO Unit := do
  -- inspectPostGraph 4 true
  -- inspectPostGraph 6 true
  -- inspectPostGraph 8 false
  -- inspectPostGraph 10 false
  -- inspectG6Transitions

  inspectMixedSuperTiles 8

end CollatzRemake.p18__Graph15_SimplicialRenormalization.f072e__Examples
