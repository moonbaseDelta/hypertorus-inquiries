import CollatzRemake.p04__Graph3_Ternary.f010d__Defs

/-!
# Мозаичный ракурс тернарного графа (`p05__Graph3_Mosaic`)

Здесь мы не меняем сам граф `p04__Graph3_Ternary`, а вводим над ним строгую
**символьную разметку тайлов** (`TileType`), композитные метки `(mod 3, mod 2^k)`
и изучаем свойства самоподобия и 3-адической инвариантности (отсутствия памяти глубины).
-/

namespace CollatzRemake.p05__Graph3_Mosaic

open CollatzRemake.p04__Graph3_Ternary

/-- Источник веера для чёрных рёбер:
    `src0` — веер от основания `m % 3 = 0`, `src1` — от `m % 3 = 1` -/
inductive FanSource where
  | src0
  | src1
  deriving DecidableEq, Repr

/-- Канонический тип тайла (сохраняет цвет, источник веера и остаток `mod 3`) -/
inductive TileType where
  | root
  | black (src : FanSource) (mod3 : Nat)
  | red   (src : FanSource) (mod3 : Nat)
  | blue  (src : FanSource) (mod3 : Nat)
  deriving DecidableEq, Repr

instance : ToString TileType where
  toString
    | .root          => "ROOT/1"
    | .black .src0 r => s!"Black0/{r}"
    | .black .src1 r => s!"Black1/{r}"
    | .red .src0 r   => s!"Red0/{r}"
    | .red .src1 r   => s!"Red1/{r}"
    | .blue .src0 r  => s!"Blue0/{r}"
    | .blue .src1 r  => s!"Blue1/{r}"

/-- Вычисление типа тайла для конкретного состояния графа -/
def tileOf (st : TernaryState) (src : FanSource) : TileType :=
  match st.createdBy with
  | none            => .root
  | some .leftBlack => .black src (st.m % 3)
  | some .centerRed => .red src (st.m % 3)
  | some .rightBlue => .blue src (st.m % 3)


/-- Композитная метка узла в нотации `Цвет/mod3/mod2k` (например, `Black1/1/3` для mod 4) -/
def compositeLabel (st : TernaryState) (src : FanSource) (mod2k : Nat) : String :=
  let base := toString (tileOf st src)
  if mod2k <= 1 then base else s!"{base}/{st.m % mod2k}"

/-- Обновление источника веера при шаге по ребру -/
def stepSource (parentM : Nat) (edge : TernaryEdge) (curSrc : FanSource) : FanSource :=
  match edge with
  | .leftBlack => curSrc
  | _          => if parentM % 3 == 0 then .src0 else .src1

/-- Символьное дерево (макро-тайл) глубины `h` без привязки к числам `m` -/
inductive MacroTile where
  | leaf (t : TileType)
  | node (t : TileType) (children : List MacroTile)
  deriving BEq, Repr

/-- Извлечение чисто символьного макро-тайла глубины `h` из числового узла `st` -/
def extractMacro (st : TernaryState) (src : FanSource) : Nat → MacroTile
  | 0 => .leaf (tileOf st src)
  | h + 1 =>
      let t := tileOf st src
      let kids := (ternaryChildren st).map fun (e, ch) =>
        extractMacro ch (stepSource st.m e src) h
      .node t kids


end CollatzRemake.p05__Graph3_Mosaic
