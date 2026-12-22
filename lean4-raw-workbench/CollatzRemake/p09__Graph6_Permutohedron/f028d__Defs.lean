import CollatzRemake.p06__Graph4_Unrestricted.f018d__Defs
import CollatzRemake.p02__Bridges.f021t__LSystemToNat
import CollatzRemake.p08__Graph5_NormalWords.f025d__Defs
import CollatzRemake.p07__Graph5_FactorSurface.f022d__Defs

/-!
# Пермутоэдр намотки и дифференциальный коммутатор слов (`p09__Graph6_Permutohedron.Defs`)

В этом модуле исследуется пространство слов $w \in \mathcal{L}_{\text{norm}}$
с фиксированным гомологическим вектором намотки $(c_B, c_R, c_{K_0}, c_{K_1})$:
1. $S(w) = A_w + B_w$ — числитель результата применения слова $w$ к корню $n = 1$.
2. При обмене двух соседних букв $u \cdot [x, y] \cdot v \mapsto u \cdot [y, x] \cdot v$
   величина $S(w)$ изменяется строго на $C(x, y) \cdot 3^{u.\text{length}} \cdot A_v$.
3. Все канонические перестановки фиксированного вектора намотки образуют
   слой (пермутоэдр) постоянного масштаба $A_w$ и знаменателя $3^d$.
-/

namespace CollatzRemake.p09__Graph6_Permutohedron

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p08__Graph5_NormalWords
open CollatzRemake.p07__Graph5_FactorSurface

/-- Целевая функция слова $S(w) = A_w + B_w$ -/
def wordSumS (w : List FreeOp) : Int :=
  let f := compileLWord w
  f.coeffA + f.coeffB

/-- Константа коммутатора перестановки $C(x, y) = \delta(y)(m(x) - 3) - \delta(x)(m(y) - 3)$ -/
def commutatorConst (x y : FreeOp) : Int :=
  opDelta y * (opMul x - 3) - opDelta x * (opMul y - 3)

/-- Генератор всех канонических слов (от корня `1`), реализующих заданный
    гомологический вектор намотки `(cntB, cntR, cntK0, cntK1)`. -/
def generateCanonicalLayer (wv : WindingVector) : List (List FreeOp) :=
  let rec go (rem : Nat) (b r k0 k1 : Nat) (prev : Option FreeOp) : List (List FreeOp) :=
    match rem with
    | 0 => [[]]
    | rem' + 1 =>
        let lB := match b with
          | 0 => []
          | b' + 1 => (go rem' b' r k0 k1 (some .blue)).map (.blue :: ·)
        let lR := match r, prev with

          | 0, _ | _, none => []
          | r' + 1, some _ => (go rem' b r' k0 k1 (some .red)).map (.red :: ·)
        let lK0 := match k0 with
          | 0 => []
          | k0' + 1 => (go rem' b r k0' k1 (some .black0)).map (.black0 :: ·)
        let lK1 := match k1, prev with

          | 0, _ | _, some .blue => []
          | k1' + 1, _ => (go rem' b r k0 k1' (some .black1)).map (.black1 :: ·)
        lB ++ lR ++ lK0 ++ lK1
  let total := wv.cntB + wv.cntR + wv.cntK0 + wv.cntK1
  go total wv.cntB wv.cntR wv.cntK0 wv.cntK1 none


end CollatzRemake.p09__Graph6_Permutohedron
