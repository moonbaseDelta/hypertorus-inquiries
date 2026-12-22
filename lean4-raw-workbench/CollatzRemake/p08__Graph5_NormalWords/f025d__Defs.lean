import CollatzRemake.p06__Graph4_Unrestricted.f018d__Defs
import CollatzRemake.p02__Bridges.f021t__LSystemToNat

/-!
# Бесколлизионное дерево нормальных L-слов (`p08__Graph5_NormalWords.Defs`)

В `p06__Graph4_Unrestricted` свободное 4-арное дерево имело коллизии в $\mathbb{Q}$
из-за двух алгебраических синонимов:
1. $1 \cdot [R] \equiv 1 \cdot []$ (начальная петля в корне `1`);
2. $[B, K_1] \equiv [K_0]$ (универсальная телепортация в любой точке).

В этом модуле мы определяем **канонические (нормальные) слова**:
* внутри слова запрещено подслово `[.blue, .black1]`;
* для слов, стартующих от корня `1`, запрещена первая буква `.red`.

Ограничение на канонические слова превращает 4-арный граф в строгое
**бесклизионное дерево нормальных форм** (универсальное накрытие).
-/

namespace CollatzRemake.p08__Graph5_NormalWords

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat

/-- Проверка отсутствия подслова `[.blue, .black1]` внутри списка операций -/
def isNormalWord : List FreeOp → Bool
  | [] => true
  | [_] => true
  | .blue :: .black1 :: _ => false
  | _ :: rest => isNormalWord rest

/-- Проверка канонического слова от корня `1`:
    1. не начинается с `.red` (так как `1 --(R)--> 1`);
    2. не содержит подслова `[.blue, .black1]`. -/
def isNormalRootWord : List FreeOp → Bool
  | [] => true
  | .red :: _ => false
  | w => isNormalWord w

/-- Однопроходная свёртка пар `[.blue, .black1] -> [.black0]` (итеративно до неподвижной точки) -/
def reducePairsOnce : List FreeOp → List FreeOp
  | [] => []
  | [x] => [x]
  | .blue :: .black1 :: rest => .black0 :: reducePairsOnce rest
  | x :: rest => x :: reducePairsOnce rest

/-- Полная нормализация произвольного L-слова (свёртка всех `[B, K1]` в `K0`) -/
def normalizeWord (w : List FreeOp) : List FreeOp :=
  let rec loop (fuel : Nat) (cur : List FreeOp) : List FreeOp :=
    match fuel with
    | 0 => cur
    | f + 1 =>
        let nxt := reducePairsOnce cur
        if nxt == cur then cur else loop f nxt
  loop (w.length + 1) w

/-- Отбрасывание начальных петель `.red` в корне `1` -/
def stripLeadingReds : List FreeOp → List FreeOp
  | .red :: rest => stripLeadingReds rest
  | w => w

/-- Каноническая нормализация слова, стартующего от корня `1` -/
def normalizeRootWord (w : List FreeOp) : List FreeOp :=
  stripLeadingReds (normalizeWord (stripLeadingReds w))

/-- Следующие разрешённые операции при спуске по каноническому дереву от корня `1` -/
def nextNormalOps (prevOp : Option FreeOp) : List FreeOp :=
  match prevOp with
  | none       => [.blue, .black0, .black1] -- из корня запрещён R
  | some .blue => [.blue, .red, .black0]    -- после B запрещён K1
  | some _     => [.blue, .red, .black0, .black1]

end CollatzRemake.p08__Graph5_NormalWords
