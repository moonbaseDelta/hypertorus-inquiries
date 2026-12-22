import CollatzRemake.p07__Graph5_FactorSurface.f022d__Defs

/-!
# Теоремы компактной фактор-поверхности и гомологий намоток (`p07__Graph5_FactorSurface.Theorems`)

В этом модуле мы доказываем точную связь между **топологической намоткой**
траектории на компактной поверхности $\mathcal{S}_h$ и **аффинной формой**
соответствующего L-слова:
1. **Закон сохранения длины (`winding_sum_eq_length`):** Сумма компонент вектора
   намотки $(c_B, c_R, c_{K_0}, c_{K_1})$ равна длине слова $d$.
2. **Точная факторизация коэффициента $A_w$ по гомологиям намотки (`compileLWord_coeffA_eq_windingMonomial`):**
   Старший коэффициент аффинного преобразования $L_w(n) = \frac{A_w n + B_w}{3^d}$
   выражается как чистый моном от компонент вектора намотки:
   $$A_w = 2^{c_B + 2 c_R + 3 c_{K_0} + 2 c_{K_1}} \cdot 3^{c_{K_1}}$$
-/

namespace CollatzRemake.p07__Graph5_FactorSurface.f024t___Theorems

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p07__Graph5_FactorSurface

/-- Моном по компонентам вектора намотки: $2^{B + 2R + 3K_0 + 2K_1} \cdot 3^{K_1}$ -/
def windingMonomial (wv : WindingVector) : Int :=
  ((2 ^ (wv.cntB + 2 * wv.cntR + 3 * wv.cntK0 + 2 * wv.cntK1) * (3 ^ wv.cntK1) : Nat) : Int)

/-- **Теорема 1 (Сумма компонент гомологического вектора намотки равна длине слова).** -/
theorem winding_sum_eq_length (w : List FreeOp) :
    let wv := computeWinding w
    wv.cntB + wv.cntR + wv.cntK0 + wv.cntK1 = w.length := by
  dsimp only
  unfold computeWinding
  suffices h : ∀ (ws : List FreeOp) (acc : WindingVector),
      (ws.foldl (fun a op =>
        match op with
        | .blue   => { a with cntB  := a.cntB + 1 }
        | .red    => { a with cntR  := a.cntR + 1 }
        | .black0 => { a with cntK0 := a.cntK0 + 1 }
        | .black1 => { a with cntK1 := a.cntK1 + 1 }
      ) acc).cntB +
      (ws.foldl (fun a op =>
        match op with
        | .blue   => { a with cntB  := a.cntB + 1 }
        | .red    => { a with cntR  := a.cntR + 1 }
        | .black0 => { a with cntK0 := a.cntK0 + 1 }
        | .black1 => { a with cntK1 := a.cntK1 + 1 }
      ) acc).cntR +
      (ws.foldl (fun a op =>
        match op with
        | .blue   => { a with cntB  := a.cntB + 1 }
        | .red    => { a with cntR  := a.cntR + 1 }
        | .black0 => { a with cntK0 := a.cntK0 + 1 }
        | .black1 => { a with cntK1 := a.cntK1 + 1 }
      ) acc).cntK0 +
      (ws.foldl (fun a op =>
        match op with
        | .blue   => { a with cntB  := a.cntB + 1 }
        | .red    => { a with cntR  := a.cntR + 1 }
        | .black0 => { a with cntK0 := a.cntK0 + 1 }
        | .black1 => { a with cntK1 := a.cntK1 + 1 }
      ) acc).cntK1 =
      acc.cntB + acc.cntR + acc.cntK0 + acc.cntK1 + ws.length by
    exact (h w { cntB := 0, cntR := 0, cntK0 := 0, cntK1 := 0 }).trans (by simp)
  intro ws
  induction ws with
  | nil => intro acc; simp
  | cons op rest ih =>
      intro acc
      dsimp only [List.foldl_cons, List.length_cons]
      rw [ih]
      cases op <;> dsimp only <;> omega

/-- **Теорема 2 (Глубина аффинной формы `compileLWord` равна длине слова).** -/
theorem compileLWord_depth_eq_length (w : List FreeOp) :
    (compileLWord w).depth = w.length := by
  unfold compileLWord
  suffices h : ∀ (ws : List FreeOp) (acc : LWordForm),
      (ws.foldl (fun a op =>
        let pow3 : Int := (3 ^ a.depth : Nat)
        match op with
        | .blue   => { coeffA := 2 * a.coeffA,  coeffB := 2 * a.coeffB - pow3,      depth := a.depth + 1 }
        | .red    => { coeffA := 4 * a.coeffA,  coeffB := 4 * a.coeffB - pow3,      depth := a.depth + 1 }
        | .black0 => { coeffA := 8 * a.coeffA,  coeffB := 8 * a.coeffB - pow3,      depth := a.depth + 1 }
        | .black1 => { coeffA := 12 * a.coeffA, coeffB := 12 * a.coeffB + 3 * pow3, depth := a.depth + 1 }
      ) acc).depth = acc.depth + ws.length by
    exact (h w { coeffA := 1, coeffB := 0, depth := 0 }).trans (by simp)
  intro ws
  induction ws with
  | nil => intro acc; simp
  | cons op rest ih =>
      intro acc
      dsimp only [List.foldl_cons, List.length_cons]
      rw [ih]
      cases op <;> dsimp only <;> omega

/-- Вспомогательная лемма обновления `windingMonomial` при добавлении одного ребра -/
theorem windingMonomial_step (wv : WindingVector) (op : FreeOp) :
    windingMonomial (match op with
      | .blue   => { wv with cntB  := wv.cntB + 1 }
      | .red    => { wv with cntR  := wv.cntR + 1 }
      | .black0 => { wv with cntK0 := wv.cntK0 + 1 }
      | .black1 => { wv with cntK1 := wv.cntK1 + 1 }) =
    (match op with
      | .blue   => 2 * windingMonomial wv
      | .red    => 4 * windingMonomial wv
      | .black0 => 8 * windingMonomial wv
      | .black1 => 12 * windingMonomial wv) := by
  unfold windingMonomial
  cases op <;> dsimp only
  · have he : wv.cntB + 1 + 2 * wv.cntR + 3 * wv.cntK0 + 2 * wv.cntK1 =
              (wv.cntB + 2 * wv.cntR + 3 * wv.cntK0 + 2 * wv.cntK1) + 1 := by omega
    rw [he, Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_assoc]
    push_cast; rfl
  · have he : wv.cntB + 2 * (wv.cntR + 1) + 3 * wv.cntK0 + 2 * wv.cntK1 =
              (wv.cntB + 2 * wv.cntR + 3 * wv.cntK0 + 2 * wv.cntK1) + 2 := by omega
    rw [he, Nat.pow_add, Nat.mul_comm (2 ^ _) (2 ^ 2), Nat.mul_assoc]
    push_cast; rfl
  · have he : wv.cntB + 2 * wv.cntR + 3 * (wv.cntK0 + 1) + 2 * wv.cntK1 =
              (wv.cntB + 2 * wv.cntR + 3 * wv.cntK0 + 2 * wv.cntK1) + 3 := by omega
    rw [he, Nat.pow_add, Nat.mul_comm (2 ^ _) (2 ^ 3), Nat.mul_assoc]
    push_cast; rfl
  · have he : wv.cntB + 2 * wv.cntR + 3 * wv.cntK0 + 2 * (wv.cntK1 + 1) =
              (wv.cntB + 2 * wv.cntR + 3 * wv.cntK0 + 2 * wv.cntK1) + 2 := by omega
    rw [he, Nat.pow_add, Nat.pow_succ (3 : Nat) wv.cntK1]
    generalize wv.cntB + 2 * wv.cntR + 3 * wv.cntK0 + 2 * wv.cntK1 = e
    have hnat : (2 ^ e * 2 ^ 2) * (3 ^ wv.cntK1 * 3) = 12 * (2 ^ e * 3 ^ wv.cntK1) := by
      calc (2 ^ e * 4) * (3 ^ wv.cntK1 * 3)
        _ = (4 * 3) * (2 ^ e * 3 ^ wv.cntK1) := by
          rw [Nat.mul_comm (2 ^ e) 4, Nat.mul_comm (3 ^ wv.cntK1) 3]
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = 12 * (2 ^ e * 3 ^ wv.cntK1) := rfl
    rw [hnat]
    push_cast; rfl


/-- **Теорема 3 (теорема гомологической факторизации коэффициента $A_w$).** -/
theorem compileLWord_coeffA_eq_windingMonomial (w : List FreeOp) :
    (compileLWord w).coeffA = windingMonomial (computeWinding w) := by
  unfold compileLWord computeWinding
  suffices h : ∀ (ws : List FreeOp) (accF : LWordForm) (accW : WindingVector),
      accF.coeffA = windingMonomial accW →
      (ws.foldl (fun a op =>
        let pow3 : Int := (3 ^ a.depth : Nat)
        match op with
        | .blue   => { coeffA := 2 * a.coeffA,  coeffB := 2 * a.coeffB - pow3,      depth := a.depth + 1 }
        | .red    => { coeffA := 4 * a.coeffA,  coeffB := 4 * a.coeffB - pow3,      depth := a.depth + 1 }
        | .black0 => { coeffA := 8 * a.coeffA,  coeffB := 8 * a.coeffB - pow3,      depth := a.depth + 1 }
        | .black1 => { coeffA := 12 * a.coeffA, coeffB := 12 * a.coeffB + 3 * pow3, depth := a.depth + 1 }
      ) accF).coeffA =
      windingMonomial (ws.foldl (fun a op =>
        match op with
        | .blue   => { a with cntB  := a.cntB + 1 }
        | .red    => { a with cntR  := a.cntR + 1 }
        | .black0 => { a with cntK0 := a.cntK0 + 1 }
        | .black1 => { a with cntK1 := a.cntK1 + 1 }
      ) accW) by
    exact h w { coeffA := 1, coeffB := 0, depth := 0 } { cntB := 0, cntR := 0, cntK0 := 0, cntK1 := 0 } (by decide)
  intro ws
  induction ws with
  | nil => intro accF accW hinv; exact hinv
  | cons op rest ih =>
      intro accF accW hinv
      dsimp only [List.foldl_cons]
      apply ih
      rw [windingMonomial_step, ← hinv]
      cases op <;> dsimp only <;> rfl

end CollatzRemake.p07__Graph5_FactorSurface.f024t___Theorems
