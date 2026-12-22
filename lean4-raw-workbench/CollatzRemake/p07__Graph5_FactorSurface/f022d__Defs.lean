import CollatzRemake.p04__Graph3_Ternary.f010d__Defs
import CollatzRemake.p05__Graph3_Mosaic.f015d__Defs
import CollatzRemake.p02__Bridges.f014d__MosaicResolver
import CollatzRemake.p02__Bridges.f021t__LSystemToNat

/-!
# Компактная фактор-поверхность и клеточный комплекс (`p07__Graph5_FactorSurface.Defs`)

Второе крыло факторизации (базовое пространство накрытия):
Мы сворачиваем бесконечный тернарный граф по модулю $M(h) = 8 \cdot 3^{h+1}$
в **конечный ориентированный клеточный комплекс** $\mathcal{S}_h$:
* при $h = 0$: комплекс на $24$ вершинах;
* при $h = 1$: комплекс на $72$ вершинах.

На этой компактной поверхности каждая траектория натурального числа
превращается в конечную намотку с гомологическим вектором оборотов
по четырём образующим $(B, R, K_0, K_1)$.
-/

namespace CollatzRemake.p07__Graph5_FactorSurface

open CollatzRemake.p04__Graph3_Ternary
open CollatzRemake.p05__Graph3_Mosaic
open CollatzRemake.p02__Bridges.f014d__MosaicResolver
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p06__Graph4_Unrestricted

/-- Вершина фактор-поверхности уровня `h`: класс вычетов `res < 8 * 3^(h+1)` -/
structure SurfaceVertex where
  horizon : Nat
  res     : Nat
  deriving DecidableEq, Repr

instance : ToString SurfaceVertex where
  toString v := s!"[{v.res} mod {mosaicModulus v.horizon}]"

/-- Ребро фактор-комплекса: переход между классами вычетов по одному из 4 канонических операторов -/
structure SurfaceEdge where
  src : SurfaceVertex
  op  : FreeOp
  dst : SurfaceVertex
  deriving DecidableEq, Repr

/-- Вычисление исходящих рёбер из класса вычетов `r` на поверхности уровня `h`.
    Берём минимального представителя `m ≥ 2` с `m % M(h) = r` (или `m = 1` для `r = 1`),
    восстанавливаем его каноническое состояние `inferMosaicState` и проецируем детей по модулю `M(h)`. -/
def surfaceOutgoing (h : Nat) (r : Nat) : List SurfaceEdge :=
  let modH := mosaicModulus h
  let repM := if r == 1 then 1 else if r == 0 then modH else r
  match inferMosaicState repM with
  | none => []
  | some (st, _) =>
      let srcV : SurfaceVertex := { horizon := h, res := r % modH }
      (ternaryChildren st).map fun (edge, nxt) =>
        let op := match edge with
          | .leftBlack => FreeOp.black1
          | .rightBlue => FreeOp.blue
          | .centerRed => if st.m % 3 == 0 then FreeOp.black0 else FreeOp.red
        { src := srcV, op := op, dst := { horizon := h, res := nxt.m % modH } }

/-- Построение всего конечного клеточного комплекса $\mathcal{S}_h$ (все вершины и рёбра) -/
def buildFactorSurface (h : Nat) : List SurfaceVertex × List SurfaceEdge :=
  let modH := mosaicModulus h
  let verts := (List.range modH).map fun r => { horizon := h, res := r }
  let edges := (List.range modH).flatMap (surfaceOutgoing h)
  (verts, edges)

/-- Гомологический вектор намотки слова `w` по четырём образующим `(B, R, K0, K1)` -/
structure WindingVector where
  cntB  : Nat
  cntR  : Nat
  cntK0 : Nat
  cntK1 : Nat
  deriving DecidableEq, Repr

instance : ToString WindingVector where
  toString w := s!"(B={w.cntB}, R={w.cntR}, K0={w.cntK0}, K1={w.cntK1})"

/-- Вычисление вектора намотки для произвольного L-слова -/
def computeWinding (w : List FreeOp) : WindingVector :=
  w.foldl (fun acc op =>
    match op with
    | .blue   => { acc with cntB  := acc.cntB + 1 }
    | .red    => { acc with cntR  := acc.cntR + 1 }
    | .black0 => { acc with cntK0 := acc.cntK0 + 1 }
    | .black1 => { acc with cntK1 := acc.cntK1 + 1 }
  ) { cntB := 0, cntR := 0, cntK0 := 0, cntK1 := 0 }

/-- Проекция траектории числа `oddN` на компактную поверхность уровня `h`:
    возвращает последовательность посещённых вершин поверхности `SurfaceVertex` -/
def projectTrajectoryToSurface (h : Nat) (oddN : Nat) : List SurfaceVertex :=
  let modH := mosaicModulus h
  let m := (oddN + 1) / 2
  let rec climb (fuel : Nat) (curM : Nat) (acc : List SurfaceVertex) : List SurfaceVertex :=
    let v : SurfaceVertex := { horizon := h, res := curM % modH }
    match fuel with
    | 0 => v :: acc
    | f + 1 =>
        match ternaryParent curM with
        | none => v :: acc
        | some (_, parM) => climb f parM (v :: acc)
  climb (oddN * 2 + 100) m []

end CollatzRemake.p07__Graph5_FactorSurface
