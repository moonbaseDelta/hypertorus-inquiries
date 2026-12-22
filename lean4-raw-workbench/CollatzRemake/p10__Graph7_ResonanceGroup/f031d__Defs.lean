import CollatzRemake.p06__Graph4_Unrestricted.f018d__Defs
import CollatzRemake.p02__Bridges.f021t__LSystemToNat
import CollatzRemake.p08__Graph5_NormalWords.f025d__Defs
import CollatzRemake.p09__Graph6_Permutohedron.f028d__Defs

/-!
# Кристаллографическая группа резонансных операторов (`p10__Graph7_ResonanceGroup.Defs`)

На 7-м уровне мы переходим от отдельных слов к **алгебре резонансных движений**
внутри слоёв пермутоэдра:
* Элементарный оператор $g = (P \leftrightarrow Q)$ длины $L$ заменяет подслово $P$ на $Q$
  (или обратно) на позиции $k$, сохраняя состав слова, каноничность и 3-адическую фазу.
* Орбита слова $w_0$ под действием порождающего множества операторов $G$ задаёт
  **кристаллографическую ось (связную компоненту)** нечётных натуральных чисел
  внутри многомерного пермутоэдра.
-/

namespace CollatzRemake.p10__Graph7_ResonanceGroup

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p08__Graph5_NormalWords
open CollatzRemake.p09__Graph6_Permutohedron

/-- Элементарный резонансный оператор переписывания $P \leftrightarrow Q$ длины $L$ -/
structure ResonanceOp where
  name  : String
  lhs   : List FreeOp
  rhs   : List FreeOp
  len   : Nat
  jump  : Int -- значение (B_rhs - B_lhs) / 3^len
  deriving DecidableEq, Repr

instance : ToString ResonanceOp where
  toString g := s!"{g.name} ({g.lhs} <-> {g.rhs}, Δ=±{g.jump}·3^{g.len})"

/-- Проверка корректности резонансного оператора: одинаковый состав, одинаковая длина
    и точная делимость $B_{\text{rhs}} - B_{\text{lhs}} = \text{jump} \cdot 3^L$. -/
def ResonanceOp.isValid (g : ResonanceOp) : Bool :=
  g.lhs.length == g.len &&
  g.rhs.length == g.len &&
  (compileLWord g.lhs).coeffA == (compileLWord g.rhs).coeffA &&
  (compileLWord g.rhs).coeffB - (compileLWord g.lhs).coeffB == g.jump * ((3 ^ g.len : Nat) : Int)

/-- Попытка применить замену `pat -> repl` в слове `w` на позиции `pos`.
    Возвращает `some w'`, если на позиции `pos` действительно стоит `pat`
    и получившееся слово `w'` остаётся каноническим (`isNormalRootWord w' = true`). -/
def rewriteAt (w pat repl : List FreeOp) (pos : Nat) : Option (List FreeOp) :=
  let pref := w.take pos
  let rest := w.drop pos
  if rest.take pat.length == pat then
    let w' := pref ++ repl ++ rest.drop pat.length
    if isNormalRootWord w' then some w' else none
  else
    none

/-- Все канонические слова, достижимые из `w` за один шаг (вперёд или назад)
    под действием набора генераторов `gens`. -/
def resonanceNeighbors (gens : List ResonanceOp) (w : List FreeOp) : List (ResonanceOp × Bool × Nat × List FreeOp) :=
  (List.range (w.length + 1)).flatMap fun pos =>
    gens.flatMap fun g =>
      let fwd := match rewriteAt w g.lhs g.rhs pos with
        | some w' => [(g, true, pos, w')]
        | none    => []
      let bwd := match rewriteAt w g.rhs g.lhs pos with
        | some w' => [(g, false, pos, w')]
        | none    => []
      fwd ++ bwd

/-- Полный неприводимый базис резонансных генераторов длины $L \le 4$:
    1 атом длины 3 (`τ3_RK1K0`) + 9 базисных осей длины 4 (`τ4_*`). -/
def basisGeneratorsUpTo4 : List ResonanceOp := [
  -- Единственный атом длины L = 3
  { name := "τ3_RK1K0",  lhs := [.red, .black1, .black0],          rhs := [.black1, .black0, .red],          len := 3, jump := 4  },
  -- 9 неприводимых осей длины L = 4
  { name := "τ4_K0_3K1", lhs := [.black0, .black1, .black1, .black1], rhs := [.black1, .black1, .black1, .black0], len := 4, jump := 56 },
  { name := "τ4_R_3K1",  lhs := [.red, .black1, .black1, .black1],    rhs := [.black1, .black1, .black1, .red],    len := 4, jump := 28 },
  { name := "τ4_RK0_2K1",lhs := [.red, .black0, .black1, .black1],    rhs := [.black1, .black0, .black1, .red],    len := 4, jump := 28 },
  { name := "τ4_K0R_2K1",lhs := [.black0, .red, .black1, .black1],    rhs := [.black1, .black1, .red, .black0],    len := 4, jump := 24 },
  { name := "τ4_2RK0K1", lhs := [.red, .red, .black0, .black1],       rhs := [.black1, .black0, .red, .red],       len := 4, jump := 12 },
  { name := "τ4_BK0_2K1",lhs := [.blue, .black0, .black1, .black1],   rhs := [.black0, .black1, .black1, .blue],   len := 4, jump := 14 },
  { name := "τ4_R2K1B",  lhs := [.red, .black1, .black1, .blue],      rhs := [.black1, .blue, .red, .black1],      len := 4, jump := 2  },
  { name := "τ4_BK0RK1", lhs := [.blue, .black0, .red, .black1],      rhs := [.black0, .black1, .red, .blue],      len := 4, jump := 6  },
  { name := "τ4_BR2K0",  lhs := [.blue, .red, .black0, .black0],      rhs := [.black0, .blue, .black0, .red],      len := 4, jump := 4  }
]

end CollatzRemake.p10__Graph7_ResonanceGroup
