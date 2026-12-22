import CollatzRemake.p06__Graph4_Unrestricted.f018d__Defs
import CollatzRemake.p02__Bridges.f021t__LSystemToNat
import CollatzRemake.p08__Graph5_NormalWords.f025d__Defs

/-!
# Макро-дерево кристаллических фрагментов (`p11__Graph8_MacroTree.Defs`)

На 8-м уровне мы сворачиваем всё 4-арное дерево с дробными ветками и коллизиями
в **чистое макро-дерево живых нечётных чисел**, где:
* Каждое ребро — это **макро-фрагмент кристалла** (одиночный шаг `{B, R, K0, K1}`
  или составной блок `[X, K1]`, автоматически проглатывающий вынужденную трубку `3 ∣ n'`).
* Внутри дерева полностью отсутствуют несократимые дроби, коллизии и лишние переборы:
  ветвление определяется исключительно остатком `n % 3` и запретом `[B, K1]`.
-/

namespace CollatzRemake.p11__Graph8_MacroTree

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p08__Graph5_NormalWords

/-- Узел макро-дерева кристаллических фрагментов -/
structure MacroNode where
  val       : Nat
  lastOp    : Option FreeOp
  word      : List FreeOp
  isDeadEnd : Bool -- true, если val % 3 == 0 и lastOp == some .blue (доказанный абсолютный тупик)
  deriving DecidableEq, Repr

instance : ToString MacroNode where
  toString u :=
    let deadTag := if u.isDeadEnd then " [ТУПИК]" else ""
    s!"{u.val}{deadTag} (w={u.word})"

/-- Корневой узел кристалла (`val = 1`, пустое слово `[]`) -/
def rootMacroNode : MacroNode :=
  { val := 1, lastOp := none, word := [], isDeadEnd := false }

/-- Макро-ребро (фрагмент кристалла), соединяющее два живых нечётных числа -/
structure MacroStep where
  fragment : List FreeOp -- последовательность из 1 или 2 операций (например, `[K0]` или `[K0, K1]`)
  target   : MacroNode
  deriving DecidableEq, Repr

/-- Сырые целочисленные потомки узла `u` за 1 элементарный шаг (без сжатия трубок).
    Использует исключительно остаток `u.val % 3` и канонические запреты `isNormalRootWord`. -/
def rawIntegerChildren (u : MacroNode) : List (FreeOp × MacroNode) :=
  if u.isDeadEnd then []
  else
    let canK1 := u.lastOp != some .blue
    let stepK1 := if canK1 then
      let n' := 4 * u.val + 1
      let w' := u.word ++ [.black1]
      [(.black1, { val := n', lastOp := some .black1, word := w', isDeadEnd := false })]
    else []
    match u.val % 3 with
    | 0 => stepK1
    | 1 =>
        -- Для n ≡ 1 (mod 3) шаг R = (4n - 1)/3 даёт целое число (кроме корня u.word == [], где 1 -> 1)
        let stepR := if u.word.isEmpty then [] else
          let n' := (4 * u.val - 1) / 3
          let w' := u.word ++ [.red]
          [(.red, { val := n', lastOp := some .red, word := w', isDeadEnd := (n' % 3 == 0 && false) })]
        stepR ++ stepK1
    | _ => -- u.val % 3 == 2
        -- Для n ≡ 2 (mod 3) оба шага B = (2n - 1)/3 и K0 = (8n - 1)/3 дают целые числа!
        let nB := (2 * u.val - 1) / 3
        let wB := u.word ++ [.blue]
        let stepB := [(.blue, { val := nB, lastOp := some .blue, word := wB, isDeadEnd := (nB % 3 == 0) })]
        let nK0 := (8 * u.val - 1) / 3
        let wK0 := u.word ++ [.black0]
        let stepK0 := [(.black0, { val := nK0, lastOp := some .black0, word := wK0, isDeadEnd := false })]
        stepB ++ stepK0 ++ stepK1

/-- **Макро-шаги кристалла (`macroChildren`):**
    Если сырой потомок `v` попал в вынужденную трубку (`v.val % 3 == 0` и `!v.isDeadEnd`),
    он автоматически проглатывает вынужденный шаг `K1` ($v \mapsto 4v + 1$),
    образуя составной фрагмент кристалла `[op, K1]`.
    В результате каждый не-тупиковый узел имеет `val % 3 ≠ 0` и ветвится на 2 или 3 ветви! -/
def macroChildren (u : MacroNode) : List MacroStep :=
  (rawIntegerChildren u).map fun (op, v) =>
    if !v.isDeadEnd && v.val % 3 == 0 then
      let n'' := 4 * v.val + 1
      let w'' := v.word ++ [.black1]
      { fragment := [op, .black1],
        target   := { val := n'', lastOp := some .black1, word := w'', isDeadEnd := false } }
    else
      { fragment := [op], target := v }

end CollatzRemake.p11__Graph8_MacroTree
