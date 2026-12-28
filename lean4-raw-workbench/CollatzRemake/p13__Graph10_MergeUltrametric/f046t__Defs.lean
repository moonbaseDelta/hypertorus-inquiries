import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-!
# Ультраметрика слияния и алгебра опорных мостов (`p13__Graph10_MergeUltrametric.f046t__Defs`)

Уровень 10: переводит точку наблюдения на метрику слияния траекторий в $\mathbb{N}_{\text{odd}}$:
* `lcaWord` / `lcaDepth`: наибольший общий префикс путей от корня `1` и глубина точки слияния.
* `lcaDepth_symm` & `lcaDepth_ultrametric_triangle`: строгие аксиомы древесной ультраметрики
  $d_{\text{merge}}(w_1, w_2) = 2^{-\text{lcaDepth}(w_1, w_2)}$ (усиленное неравенство треугольника).
* `bridge_RB_mod9_4`: **Теорема нисходящего опорного моста `[R, B]`** — для любого нечётного числа
  $x \equiv 4 \pmod 9$ фрагмент `[.red, .blue]` порождает меньшее нечётное число
  $y = \frac{8x - 5}{9} < x$ в том же ультраметрическом шаре (например, $13 \to 11$, $31 \to 27$).
-/

namespace CollatzRemake.p13__Graph10_MergeUltrametric

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-- Наибольший общий префикс двух слов (от корня `1`) -/
def lcaWord : List FreeOp → List FreeOp → List FreeOp
  | x :: xs, y :: ys => if x == y then x :: lcaWord xs ys else []
  | _, _ => []

/-- Ультраметрическая глубина слияния (длина общего префикса от корня `1`) -/
def lcaDepth (w1 w2 : List FreeOp) : Nat :=
  (lcaWord w1 w2).length

/-- **Аксиома 1 (Симметричность глубины слияния):** $\text{lcaDepth}(w_1, w_2) = \text{lcaDepth}(w_2, w_1)$ -/
theorem lcaDepth_symm : ∀ (w1 w2 : List FreeOp),
    lcaDepth w1 w2 = lcaDepth w2 w1
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      simp only [lcaDepth, lcaWord]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
        exact congrArg (· + 1) (lcaDepth_symm xs ys)
      · have h1 : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
        have h2 : (y == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxy)
        simp [h1, h2]

/-- **Аксиома 2 (Усиленное неравенство треугольника ультраметрики):**
    $\text{lcaDepth}(w_1, w_3) \ge \min(\text{lcaDepth}(w_1, w_2), \text{lcaDepth}(w_2, w_3))$.
    Означает, что любые два ультраметрических шара слияния либо не пересекаются,
    либо один целиком вложен в другой! -/
theorem lcaDepth_ultrametric_triangle : ∀ (w1 w2 w3 : List FreeOp),
    min (lcaDepth w1 w2) (lcaDepth w2 w3) ≤ lcaDepth w1 w3
  | [], _, _ => by simp [lcaDepth, lcaWord]
  | _ :: _, [], _ => by simp [lcaDepth, lcaWord]
  | _ :: _, _ :: _, [] => by simp [lcaDepth, lcaWord]
  | x :: xs, y :: ys, z :: zs => by
      simp only [lcaDepth, lcaWord]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
        by_cases hxz : x = z
        · subst hxz
          simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
          have ih := lcaDepth_ultrametric_triangle xs ys zs
          simp only [lcaDepth] at ih
          omega
        · have hne : (x == z) = false := beq_eq_false_iff_ne.mpr hxz
          simp [hne]
      · have hne : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
        simp [hne]

/-- **Теорема нисходящего опорного моста `[R, B]` (`bridge_RB_mod9_4`):**
    Если узел $x$ достижим префиксом $P$ (`resolveWordToNat P = some x`) и $x \equiv 4 \pmod 9$,
    то приписывание 2-буквенного моста `[.red, .blue]` гарантированно разрешается
    в меньшее нечётное число $y = \frac{8x - 5}{9} < x$ внутри того же ультраметрического шара!
    (Примеры: $13 \xrightarrow{[R, B]} 11$, $31 \xrightarrow{[R, B]} 27$, $49 \xrightarrow{[R, B]} 43$). -/
theorem bridge_RB_mod9_4 (P : List FreeOp) (x : Nat)
    (hres : resolveWordToNat P = some x) (hmod9 : x % 9 = 4) :
    resolveWordToNat (P ++ [.red, .blue]) = some ((8 * x - 5) / 9) ∧
    (8 * x - 5) / 9 < x := by
  have hmod3 : x % 3 = 1 := by omega
  let PR := P ++ [.red]
  let xR := (4 * x - 1) / 3
  have hR : resolveWordToNat PR = some xR :=
    resolveWordToNat_append_R P x hres hmod3
  have hxR_eq : 3 * xR = 4 * x - 1 := by dsimp only [xR]; omega
  have hmod3_R : xR % 3 = 2 := by
    have hrem : (3 * xR) % 9 = (4 * x - 1) % 9 := congrArg (· % 9) hxR_eq
    omega
  have hB : resolveWordToNat (PR ++ [.blue]) = some ((2 * xR - 1) / 3) :=
    resolveWordToNat_append_B PR xR hR hmod3_R
  have hlist : P ++ [.red, .blue] = PR ++ [.blue] := by
    dsimp only [PR]
    simp [List.append_assoc]
  rw [hlist, hB]
  have hval : (2 * xR - 1) / 3 = (8 * x - 5) / 9 := by
    have hlin : 9 * ((2 * xR - 1) / 3) = 8 * x - 5 := by omega
    omega
  rw [hval]
  refine ⟨rfl, ?_⟩
  omega


end CollatzRemake.p13__Graph10_MergeUltrametric
