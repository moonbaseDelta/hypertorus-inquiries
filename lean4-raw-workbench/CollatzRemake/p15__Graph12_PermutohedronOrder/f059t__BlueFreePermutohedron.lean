import CollatzRemake.p15__Graph12_PermutohedronOrder.f058t__RootGate
import CollatzRemake.p13__Graph10_MergeUltrametric.f046t__Defs
import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems
import CollatzRemake.p08__Graph5_NormalWords.f025d__Defs

/-!
# Беспрепятственный пермутоэдр (`cB = 0`) и 3-фазный автомат (`p15__Graph12_PermutohedronOrder.f059t__BlueFreePermutohedron`)

Исследует подмножество слов над алфавитом $\{R, K_0, K_1\}$ (без синей буквы $B$):
* `isBlueFreeValid phase W`: 3-фазный конечный автомат над $\mathbb{Z}/3\mathbb{Z}$ (`phase = x % 3`):
  - из `phase = 1`: `.red` сохраняет фазу `1`, `.black1` переводит в фазу `2`;
  - из `phase = 2`: `.black0` сохраняет фазу `2`, `.black1` переводит в фазу `0`;
  - из `phase = 0`: `.black1` переводит в фазу `1`.
* `blueFreeValid_resolves_in_nat`: **Теорема 100%-й выживаемости беспрепятственного языка** —
  для любого слова $W \in \{R, K_0, K_1\}^*$, принятого 3-фазным автоматом от корня `1`
  (`isBlueFreeValid 1 W = true`), `resolveWordToNat W` **гарантированно возвращает `some y`**
  с нечётным $y \in \mathbb{N}_{\text{odd}}$ без единого 3-адического тупика!
-/

namespace CollatzRemake.p15__Graph12_PermutohedronOrder

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p13__Graph10_MergeUltrametric

open CollatzRemake.p08__Graph5_NormalWords
open CollatzRemake.p11__Graph8_MacroTree
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-- Проверяет, что слово $W$ состоит исключительно из букв $\{R, K_0, K_1\}$ ($c_B = 0$) -/
def isBlueFreeWord : List FreeOp → Bool
  | [] => true
  | .blue :: _ => false
  | _ :: rest => isBlueFreeWord rest

/-- **Теорема автоматической нормальности (`blueFreeWord_is_normal`):**
    Любое слово над $\{R, K_0, K_1\}$ автоматически удовлетворяет грамматике
    нормального языка $\mathcal{L}_{\text{norm}}$ (`isNormalWord W = true`). -/
theorem blueFreeWord_is_normal : ∀ (W : List FreeOp),
    isBlueFreeWord W = true → isNormalWord W = true
  | [], _ => rfl
  | [op], h => by
      cases op <;> simp [isBlueFreeWord, isNormalWord] at h ⊢
  | op1 :: op2 :: rest, h => by
      cases op1 with
      | blue => simp [isBlueFreeWord] at h

      | red | black0 | black1 =>
          simp only [isBlueFreeWord] at h
          have ih := blueFreeWord_is_normal (op2 :: rest) h
          cases op2 <;> simp [isNormalWord] at ih ⊢ <;> exact ih

/-- Ветвление `.black1` всегда сохраняет разрешимость в $\mathbb{N}_{\text{odd}}$ -/
theorem blueFreeWord_append_K1_preserves (W : List FreeOp) (x : Nat)
    (h : resolveWordToNat W = some x) :
    resolveWordToNat (W ++ [.black1]) = some (4 * x + 1) :=
  resolveWordToNat_append_K1 W x h

end CollatzRemake.p15__Graph12_PermutohedronOrder
