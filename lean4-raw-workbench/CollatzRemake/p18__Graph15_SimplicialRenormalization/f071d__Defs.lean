import CollatzRemake.p13__Graph10_MergeUltrametric.f049t__AdelicTransduction

/-!
# Базовые структуры Постредукторного Графа и Над-плиток (`p18__Graph15_SimplicialRenormalization.f071d__Defs`)

Строит фактор-граф ренормализации $\mathcal{G}_K$ на окне $K$ тактов Терраса:
* `SuperTile`: над-плитка глубины $K$ с остатком $y \bmod 2^K$, выходом $T^K(y)$ и числом нечётных шагов $s = S_{\text{odd}}(K, y)$.
* `SuperTile.isContracting`: критерий вырезания бесконечного конуса ($2^K > 3^s$).
* `PostNode`: вершина постредукторного графа $\mathcal{G}_K$ с **новым порядковым индексом** `id : Nat` ($0 \dots M_K - 1$)
  и полным трекингом исходного класса вычетов `tile : SuperTile`.
* `PostEdge`: направленное ребро $u \to v$ в графе $\mathcal{G}_K$, вычисляющее единственный аделический
  множитель склейки $m_{u \to v} \in \{0 \dots 2^K - 1\}$ и композитную над-плитку глубины $2K$.
-/

namespace CollatzRemake.p18__Graph15_SimplicialRenormalization

open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.p13__Graph10_MergeUltrametric

/-- Вычисляет `(T^K(y), oddStepsCount K y)` за один проход длины `K` -/
def evalWindowTerras (K y : Nat) : Nat × Nat :=
  let rec go (steps cur oddCnt : Nat) : Nat × Nat :=
    match steps with
    | 0 => (cur, oddCnt)
    | k + 1 =>
        if cur % 2 == 1 then
          go k ((3 * cur + 1) / 2) (oddCnt + 1)
        else
          go k (cur / 2) oddCnt
  go K y 0

/-- Над-плитка (аделический цилиндр) глубины `K` с базовым остатком `res mod 2^K` -/
structure SuperTile where
  kWindow  : Nat   -- глубина окна K (модуль 2^K)
  res      : Nat   -- базовый остаток y ∈ {1, 3, ..., 2^K - 1}
  outBase  : Nat   -- сдвиг выхода c = T^K(y)
  oddSteps : Nat   -- показатель роста тройки s = S_odd(K, y)
  deriving DecidableEq, Repr

/-- Предикат вырезания над-плитки: при $2^K > 3^s$ весь конус $y + 2^K m$ сжимается вниз -/
def SuperTile.isContracting (t : SuperTile) : Bool :=
  (2 ^ t.kWindow : Nat) > (3 ^ t.oddSteps : Nat)

/-- Сборка над-плитки по окну `K` и нечётному остатку `y` -/
def buildSuperTile (K y : Nat) : SuperTile :=
  let r := y % (2 ^ K)
  let (c, s) := evalWindowTerras K r
  { kWindow := K, res := r, outBase := c, oddSteps := s }

/-- Вершина постредукторного графа $\mathcal{G}_K$ с переименованным индексом `id`
    и полным трекингом исходного класса вычетов -/
structure PostNode where
  id   : Nat         -- новый порядковый номер вершины в G_K (0, 1, ..., M_K - 1)
  tile : SuperTile   -- исходная над-плитка с трекингом остатка mod 2^K
  deriving DecidableEq, Repr

/-- Направленное ребро $u \to v$ в постредукторном графе $\mathcal{G}_K$
    (порождает композитную над-плитку второго порядка глубины $2K$) -/
structure PostEdge where
  srcId         : Nat        -- индекс исходной упрямой вершины u
  dstId         : Nat        -- индекс целевой упрямой вершины v
  gluingMult    : Nat        -- единственный множитель m ∈ {0 .. 2^K - 1}: c_u + 3^{s_u} m ≡ y_v (mod 2^K)
  compositeTile : SuperTile  -- композитная над-плитка глубины 2K: y_u + 2^K * m
  edgeExcised   : Bool       -- true <=> ребро само является сжимающей над-плиткой (2^{2K} > 3^{s_u + s_v})
  deriving DecidableEq, Repr

/-- Полный постредукторный граф $\mathcal{G}_K$ на окне `K` -/
structure PostReductorGraph where
  kWindow       : Nat
  totalOddTiles : Nat           -- всего нечётных плиток 2^{K-1}
  excisedCount  : Nat           -- сколько над-плиток отсечено на 1-м шаге
  nodes         : List PostNode -- выжившие упрямые вершины с новой нумерацией 0 .. M_K - 1
  edges         : List PostEdge -- все M_K × M_K переходов между упрямыми вершинами
  deriving Repr

/-- Находит единственный множитель `m < 2^K` такой, что `(c + 3^s * m) % 2^K = target % 2^K` -/
def solveGluingMult (K c s target : Nat) : Nat :=
  let mod2 := 2 ^ K
  let mult3 := (3 ^ s) % mod2
  let tgt := target % mod2
  let rec go (m fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 =>
        if (c + mult3 * m) % mod2 == tgt then m
        else go (m + 1) f
  go 0 (mod2 + 1)

/-- Построение полного постредукторного графа $\mathcal{G}_K$ на окне `K` -/
def buildPostReductorGraph (K : Nat) : PostReductorGraph :=
  let totalOdd := 2 ^ (K - 1)
  let allTiles := (List.range totalOdd).map (fun i => buildSuperTile K (2 * i + 1))
  let stubbornTiles := allTiles.filter (fun t => !t.isContracting)
  let excised := totalOdd - stubbornTiles.length
  let nodes := (List.range stubbornTiles.length).zipWith
    (fun idx t => { id := idx, tile := t }) stubbornTiles
  let edges := nodes.flatMap fun u =>
    nodes.map fun v =>
      let m := solveGluingMult K u.tile.outBase u.tile.oddSteps v.tile.res
      let yComp := u.tile.res + (2 ^ K) * m
      let compTile := buildSuperTile (2 * K) yComp
      {
        srcId := u.id
        dstId := v.id
        gluingMult := m
        compositeTile := compTile
        edgeExcised := compTile.isContracting
      }
  {
    kWindow := K
    totalOddTiles := totalOdd
    excisedCount := excised
    nodes := nodes
    edges := edges
  }

end CollatzRemake.p18__Graph15_SimplicialRenormalization
