import CollatzRemake.p09__Graph6_Permutohedron.f028d__Defs
import CollatzRemake.p02__Bridges.f021t__LSystemToNat

/-!
# Теоремы пермутоэдра и дифференциального коммутатора (`p09__Graph6_Permutohedron.Theorems`)

Доказывает точный закон скачка целевой функции $S(w) = A_w + B_w$
при элементарной перестановке двух соседних букв в слове:
$$S(u \cdot [y, x] \cdot v) - S(u \cdot [x, y] \cdot v) = C(x, y) \cdot 3^{u.\text{length}} \cdot A_v$$
-/

namespace CollatzRemake.p09__Graph6_Permutohedron.f030t__Theorems

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p09__Graph6_Permutohedron

/-- Шаг `compileLWord` на одной букве `op` из произвольного состояния `acc` -/
def stepWordForm (acc : LWordForm) (op : FreeOp) : LWordForm :=
  let pow3 : Int := (3 ^ acc.depth : Nat)
  match op with
  | .blue   => { coeffA := 2 * acc.coeffA,  coeffB := 2 * acc.coeffB - pow3,      depth := acc.depth + 1 }
  | .red    => { coeffA := 4 * acc.coeffA,  coeffB := 4 * acc.coeffB - pow3,      depth := acc.depth + 1 }
  | .black0 => { coeffA := 8 * acc.coeffA,  coeffB := 8 * acc.coeffB - pow3,      depth := acc.depth + 1 }
  | .black1 => { coeffA := 12 * acc.coeffA, coeffB := 12 * acc.coeffB + 3 * pow3, depth := acc.depth + 1 }

/-- `compileLWord` через `stepWordForm` -/
theorem compileLWord_eq_foldl_step (w : List FreeOp) :
    compileLWord w = w.foldl stepWordForm { coeffA := 1, coeffB := 0, depth := 0 } := rfl

/-- Тождество разбиения `compileLWord (u ++ v)` -/
theorem compileLWord_append (u v : List FreeOp) :
    compileLWord (u ++ v) = v.foldl stepWordForm (compileLWord u) := by
  rw [compileLWord_eq_foldl_step, compileLWord_eq_foldl_step, List.foldl_append]

/-- Индуктивная лемма для `v.foldl stepWordForm acc` в терминах `compileLWord` -/
theorem foldl_stepWordForm_eq (v : List FreeOp) (acc : LWordForm) :
    (v.foldl stepWordForm acc).coeffA = acc.coeffA * (compileLWord v).coeffA ∧
    (v.foldl stepWordForm acc).coeffB = acc.coeffB * (compileLWord v).coeffA + explicitCoeffB v acc.depth := by
  have h := compileLWord_foldl_step v acc
  exact h

/-- Глубина `(compileLWord u).depth = u.length` -/
theorem compileLWord_depth_eq (u : List FreeOp) :
    (compileLWord u).depth = u.length := by
  rw [compileLWord_eq_foldl_step]
  suffices hd : ∀ (ws : List FreeOp) (a : LWordForm),
      (ws.foldl stepWordForm a).depth = a.depth + ws.length from (hd u _).trans (by simp)
  intro ws
  induction ws with
  | nil => intro a; simp
  | cons op rs ih =>
      intro a
      dsimp only [List.foldl_cons, List.length_cons]
      rw [ih]
      cases op <;> unfold stepWordForm <;> dsimp only <;> omega

/-- **Локальный коммутатор двух соседних букв `[x, y]` vs `[y, x]` на произвольной глубине.** -/
theorem stepWordForm_swap_two (acc : LWordForm) (x y : FreeOp) :
    let f_xy := stepWordForm (stepWordForm acc x) y
    let f_yx := stepWordForm (stepWordForm acc y) x
    f_yx.coeffA = f_xy.coeffA ∧
    f_yx.depth = f_xy.depth ∧
    f_yx.coeffB - f_xy.coeffB = commutatorConst x y * ((3 ^ acc.depth : Nat) : Int) := by
  dsimp only
  have hpow : ((3 ^ (acc.depth + 1) : Nat) : Int) = 3 * ((3 ^ acc.depth : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    push_cast
    rfl
  cases x <;> cases y <;>
    unfold stepWordForm commutatorConst opMul opDelta <;>
    dsimp only <;>
    rw [hpow] <;>
    refine ⟨by omega, by omega, by omega⟩

/-- **ТЕОРЕМА О КОММУТАТОРЕ ПЕРЕСТАНОВКИ (`wordSumS_swap_adj`).**
При обмене двух соседних букв `x` и `y` в произвольном слове `u ++ [x, y] ++ v`:
$$S(u \mathbin{++} [y, x] \mathbin{++} v) - S(u \mathbin{++} [x, y] \mathbin{++} v) = C(x, y) \cdot 3^{u.\text{length}} \cdot A_v$$ -/
theorem wordSumS_swap_adj (u : List FreeOp) (x y : FreeOp) (v : List FreeOp) :
    wordSumS (u ++ y :: x :: v) - wordSumS (u ++ x :: y :: v) =
    commutatorConst x y * ((3 ^ u.length : Nat) : Int) * (compileLWord v).coeffA := by
  unfold wordSumS
  dsimp only
  have h_eq1 : u ++ y :: x :: v = (u ++ [y, x]) ++ v := by simp
  have h_eq2 : u ++ x :: y :: v = (u ++ [x, y]) ++ v := by simp
  rw [h_eq1, h_eq2]
  rw [compileLWord_append (u ++ [y, x]) v]
  rw [compileLWord_append (u ++ [x, y]) v]
  have h_res1 := foldl_stepWordForm_eq v (compileLWord (u ++ [y, x]))
  have h_res2 := foldl_stepWordForm_eq v (compileLWord (u ++ [x, y]))
  rw [h_res1.1, h_res1.2, h_res2.1, h_res2.2]
  have h_u1 : compileLWord (u ++ [y, x]) = stepWordForm (stepWordForm (compileLWord u) y) x := by
    rw [compileLWord_append]; rfl
  have h_u2 : compileLWord (u ++ [x, y]) = stepWordForm (stepWordForm (compileLWord u) x) y := by
    rw [compileLWord_append]; rfl
  rw [h_u1, h_u2]
  obtain ⟨hA, hD, hB⟩ := stepWordForm_swap_two (compileLWord u) x y
  rw [compileLWord_depth_eq] at hB
  rw [hA, hD]
  generalize (stepWordForm (stepWordForm (compileLWord u) x) y).coeffA = A_pre at *
  generalize (stepWordForm (stepWordForm (compileLWord u) x) y).coeffB = B_xy at *
  generalize (stepWordForm (stepWordForm (compileLWord u) y) x).coeffB = B_yx at *
  generalize (compileLWord v).coeffA = A_v at *
  generalize commutatorConst x y * ((3 ^ u.length : Nat) : Int) = delta_pref at *
  have hB_eq : B_yx = B_xy + delta_pref := by omega
  rw [hB_eq]
  simp only [Int.add_mul]
  omega



/-! ### Блок 2: 3-адический резонансный прыжок `[K0, K1, K1, K1] ↔ [K1, K1, K1, K0]` -/

/-- **Лемма о резонансном блоке длины 4.**
Перенос буквы `K0` через три подряд идущие буквы `K1` на глубине `acc.depth`
сохраняет `coeffA` и `depth`, а свободный член `coeffB` сдвигает ровно на $56 \cdot 3^{\text{acc.depth} + 4}$. -/
theorem stepWordForm_resonance_K0_tripleK1 (acc : LWordForm) :
    let f1 := [.black0, .black1, .black1, .black1].foldl stepWordForm acc
    let f2 := [.black1, .black1, .black1, .black0].foldl stepWordForm acc
    f2.coeffA = f1.coeffA ∧
    f2.depth = f1.depth ∧
    f2.coeffB - f1.coeffB = 56 * ((3 ^ (acc.depth + 4) : Nat) : Int) := by
  dsimp only [List.foldl_cons, List.foldl_nil]
  have hp1 : ((3 ^ (acc.depth + 1) : Nat) : Int) = 3 * ((3 ^ acc.depth : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
  have hp2 : ((3 ^ (acc.depth + 2) : Nat) : Int) = 3 * ((3 ^ (acc.depth + 1) : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
  have hp3 : ((3 ^ (acc.depth + 3) : Nat) : Int) = 3 * ((3 ^ (acc.depth + 2) : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
  have hp4 : ((3 ^ (acc.depth + 4) : Nat) : Int) = 3 * ((3 ^ (acc.depth + 3) : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
  unfold stepWordForm
  dsimp only
  rw [hp4, hp3, hp2, hp1]
  refine ⟨by omega, by omega, by omega⟩


/-- **ТЕОРЕМА О 3-АДИЧЕСКОМ РЕЗОНАНСНОМ ПРЫЖКЕ (`wordSumS_resonance_jump`).**
Если в произвольном слове заменить подслово `[K0, K1, K1, K1]` на `[K1, K1, K1, K0]`
на глубине `k = u.length`, то числитель $S(w)$ сдвигается на величину,
кратную $3^{k + 4} \cdot A_v$:
$$S(u \mathbin{++} [K_1, K_1, K_1, K_0] \mathbin{++} v) - S(u \mathbin{++} [K_0, K_1, K_1, K_1] \mathbin{++} v) = 56 \cdot 3^{u.\text{length} + 4} \cdot A_v$$ -/
theorem wordSumS_resonance_jump (u v : List FreeOp) :
    wordSumS (u ++ [.black1, .black1, .black1, .black0] ++ v) -
    wordSumS (u ++ [.black0, .black1, .black1, .black1] ++ v) =
    56 * ((3 ^ (u.length + 4) : Nat) : Int) * (compileLWord v).coeffA := by
  unfold wordSumS
  simp only [compileLWord_append]
  have h_res1 := foldl_stepWordForm_eq v ([.black1, .black1, .black1, .black0].foldl stepWordForm (compileLWord u))
  have h_res2 := foldl_stepWordForm_eq v ([.black0, .black1, .black1, .black1].foldl stepWordForm (compileLWord u))
  rw [h_res1.1, h_res1.2, h_res2.1, h_res2.2]
  obtain ⟨hA, hD, hB⟩ := stepWordForm_resonance_K0_tripleK1 (compileLWord u)
  rw [compileLWord_depth_eq] at hB
  rw [hA, hD]
  generalize ([.black0, .black1, .black1, .black1].foldl stepWordForm (compileLWord u)).coeffA = A_pre at *
  generalize ([.black0, .black1, .black1, .black1].foldl stepWordForm (compileLWord u)).coeffB = B_1 at *
  generalize ([.black1, .black1, .black1, .black0].foldl stepWordForm (compileLWord u)).coeffB = B_2 at *
  generalize (compileLWord v).coeffA = A_v at *
  generalize 56 * ((3 ^ (u.length + 4) : Nat) : Int) = jump at *
  have hB_eq : B_2 = B_1 + jump := by omega
  rw [hB_eq]
  simp only [Int.add_mul]
  omega

/-! ### Блок 3: Уникальный 3-буквенный атом симметрии `[R, K1, K0] ↔ [K1, K0, R]` -/

/-- **Лемма об элементарном 3-буквенном атоме симметрии.**
Циклический сдвиг `[R, K1, K0] -> [K1, K0, R]` на глубине `acc.depth`
сохраняет `coeffA` и `depth`, а свободный член `coeffB` сдвигает ровно на $4 \cdot 3^{\text{acc.depth} + 3}$. -/
theorem stepWordForm_atom_RK1K0 (acc : LWordForm) :
    let f1 := [.red, .black1, .black0].foldl stepWordForm acc
    let f2 := [.black1, .black0, .red].foldl stepWordForm acc
    f2.coeffA = f1.coeffA ∧
    f2.depth = f1.depth ∧
    f2.coeffB - f1.coeffB = 4 * ((3 ^ (acc.depth + 3) : Nat) : Int) := by
  dsimp only [List.foldl_cons, List.foldl_nil]
  have hp1 : ((3 ^ (acc.depth + 1) : Nat) : Int) = 3 * ((3 ^ acc.depth : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
  have hp2 : ((3 ^ (acc.depth + 2) : Nat) : Int) = 3 * ((3 ^ (acc.depth + 1) : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
  have hp3 : ((3 ^ (acc.depth + 3) : Nat) : Int) = 3 * ((3 ^ (acc.depth + 2) : Nat) : Int) := by
    rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
  unfold stepWordForm
  dsimp only
  rw [hp3, hp2, hp1]
  refine ⟨by omega, by omega, by omega⟩

/-- **ТЕОРЕМА ОБ АТОМЕ СИММЕТРИИ ДЛИНЫ 3 (`wordSumS_atom_RK1K0`).**
Минимальная кристаллографическая симметрия решётки (перенос `R` через пару `[K1, K0]`)
в произвольном месте слова сдвигает числитель $S(w)$ на величину, кратную $3^{u.\text{length} + 3} \cdot A_v$:
$$S(u \mathbin{++} [K_1, K_0, R] \mathbin{++} v) - S(u \mathbin{++} [R, K_1, K_0] \mathbin{++} v) = 4 \cdot 3^{u.\text{length} + 3} \cdot A_v$$ -/
theorem wordSumS_atom_RK1K0 (u v : List FreeOp) :
    wordSumS (u ++ [.black1, .black0, .red] ++ v) -
    wordSumS (u ++ [.red, .black1, .black0] ++ v) =
    4 * ((3 ^ (u.length + 3) : Nat) : Int) * (compileLWord v).coeffA := by
  unfold wordSumS
  simp only [compileLWord_append]
  have h_res1 := foldl_stepWordForm_eq v ([.black1, .black0, .red].foldl stepWordForm (compileLWord u))
  have h_res2 := foldl_stepWordForm_eq v ([.red, .black1, .black0].foldl stepWordForm (compileLWord u))
  rw [h_res1.1, h_res1.2, h_res2.1, h_res2.2]
  obtain ⟨hA, hD, hB⟩ := stepWordForm_atom_RK1K0 (compileLWord u)
  rw [compileLWord_depth_eq] at hB
  rw [hA, hD]
  generalize ([.red, .black1, .black0].foldl stepWordForm (compileLWord u)).coeffA = A_pre at *
  generalize ([.red, .black1, .black0].foldl stepWordForm (compileLWord u)).coeffB = B_1 at *
  generalize ([.black1, .black0, .red].foldl stepWordForm (compileLWord u)).coeffB = B_2 at *
  generalize (compileLWord v).coeffA = A_v at *
  generalize 4 * ((3 ^ (u.length + 3) : Nat) : Int) = jump at *
  have hB_eq : B_2 = B_1 + jump := by omega
  rw [hB_eq]
  simp only [Int.add_mul]
  omega


end CollatzRemake.p09__Graph6_Permutohedron.f030t__Theorems
