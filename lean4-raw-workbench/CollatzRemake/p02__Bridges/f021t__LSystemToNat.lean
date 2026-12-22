import CollatzRemake.p06__Graph4_Unrestricted.f018d__Defs
import CollatzRemake.p06__Graph4_Unrestricted.f020t__Theorems
import CollatzRemake.p04__Graph3_Ternary.f010d__Defs

/-!
# Мост: Свободная 4-арная L-система → Натуральные числа (`p02__Bridges.LSystemToNat`)

В этом модуле любое конечное слово $w \in \{B, R, K_0, K_1\}^*$ длины $d$
сворачивается в пару линейных коэффициентов $(A_w, B_w)$ таких, что
результат применения слова $w$ к числу $n$ равен:
$$L_w(n) = \frac{A_w \cdot n + B_w}{3^d}$$
Это даёт прямой диофантов критерий попадания L-системы в нечётные натуральные числа
($3^d \mid A_w + B_w$) и обратное восстановление L-слова по нечётному числу.
-/

namespace CollatzRemake.p02__Bridges.f021t__LSystemToNat

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p04__Graph3_Ternary

/-- Линейная форма слова L-системы: `L_w(n) = (coeffA * n + coeffB) / 3^depth` -/
structure LWordForm where
  coeffA : Int
  coeffB : Int
  depth  : Nat
  deriving DecidableEq, Repr

instance : ToString LWordForm where
  toString f :=
    let denom := 3 ^ f.depth
    s!"({f.coeffA} * n + {f.coeffB}) / {denom}"

/-- Свёртка слова `w : List FreeOp` в единую линейную форму `(A_w, B_w, d)` -/
def compileLWord (w : List FreeOp) : LWordForm :=
  w.foldl (fun acc op =>
    let pow3 : Int := (3 ^ acc.depth : Nat)
    match op with
    | .blue   => { coeffA := 2 * acc.coeffA,  coeffB := 2 * acc.coeffB - pow3,      depth := acc.depth + 1 }
    | .red    => { coeffA := 4 * acc.coeffA,  coeffB := 4 * acc.coeffB - pow3,      depth := acc.depth + 1 }
    | .black0 => { coeffA := 8 * acc.coeffA,  coeffB := 8 * acc.coeffB - pow3,      depth := acc.depth + 1 }
    | .black1 => { coeffA := 12 * acc.coeffA, coeffB := 12 * acc.coeffB + 3 * pow3, depth := acc.depth + 1 }
  ) { coeffA := 1, coeffB := 0, depth := 0 }

/-- Вычисление результата слова `w` на корне `n = 1` в виде несокращённого `LNode` -/
def evalWordOnRoot (w : List FreeOp) : LNode :=
  let f := compileLWord w
  { rawNum := f.coeffA + f.coeffB, depth := f.depth }

/-- Проверка диофантова критерия: попадает ли слово `w` от корня `1` в целое нечётное число `N` -/
def resolveWordToNat (w : List FreeOp) : Option Nat :=
  let node := evalWordOnRoot w
  let denom : Int := (3 ^ node.depth : Nat)
  if node.rawNum > 0 && node.rawNum % denom == 0 then
    let val := (node.rawNum / denom).toNat
    if val % 2 == 1 then some val else none
  else
    none

/-- Восстановление L-слова $w \in \{B, R, K_0, K_1\}^*$ от корня `1` до произвольного нечётного числа `oddN`
    (через подъём в `p04__Graph3_Ternary` с трансляцией рёбер). -/
def oddNumberToLWord (fuel : Nat) (oddN : Nat) : List FreeOp :=
  let m := (oddN + 1) / 2
  let rec climb (f : Nat) (curM : Nat) (acc : List FreeOp) : List FreeOp :=
    match f with
    | 0 => acc
    | f' + 1 =>
        match ternaryParent curM with
        | none => acc
        | some (.leftBlack, parM) =>
            climb f' parM (.black1 :: acc)
        | some (.rightBlue, parM) =>
            climb f' parM (.blue :: acc)
        | some (.centerRed, parM) =>
            -- Определяем, было ли это red (из mod 3 = 1) или black0 (из mod 3 = 0)
            let op := if parM % 3 == 0 then FreeOp.black0 else FreeOp.red
            climb f' parM (op :: acc)
  climb fuel m []

/-- **Теорема (Тождественность свёртки `evalWordOnRoot` и пошаговой L-системы `foldl lSystemStepDown`).** -/
theorem evalWordOnRoot_eq_foldl (w : List FreeOp) :
    evalWordOnRoot w = w.foldl (fun node op => lSystemStepDown op node) { rawNum := 1, depth := 0 } := by
  unfold evalWordOnRoot compileLWord
  suffices h : ∀ (ws : List FreeOp) (acc : LWordForm),
      let res := ws.foldl (fun a op =>
        let pow3 : Int := (3 ^ a.depth : Nat)
        match op with
        | .blue   => { coeffA := 2 * a.coeffA,  coeffB := 2 * a.coeffB - pow3,      depth := a.depth + 1 }
        | .red    => { coeffA := 4 * a.coeffA,  coeffB := 4 * a.coeffB - pow3,      depth := a.depth + 1 }
        | .black0 => { coeffA := 8 * a.coeffA,  coeffB := 8 * a.coeffB - pow3,      depth := a.depth + 1 }
        | .black1 => { coeffA := 12 * a.coeffA, coeffB := 12 * a.coeffB + 3 * pow3, depth := a.depth + 1 }
      ) acc
      LNode.mk (res.coeffA + res.coeffB) res.depth =
        ws.foldl (fun node op => lSystemStepDown op node) { rawNum := acc.coeffA + acc.coeffB, depth := acc.depth } by
    simpa using h w { coeffA := 1, coeffB := 0, depth := 0 }
  intro ws
  induction ws with
  | nil => intro acc; rfl
  | cons op rest ih =>
      intro acc
      dsimp only [List.foldl_cons]
      have hstep :
          (let pow3 : Int := (3 ^ acc.depth : Nat)
           let nxt : LWordForm := match op with
             | .blue   => { coeffA := 2 * acc.coeffA,  coeffB := 2 * acc.coeffB - pow3,      depth := acc.depth + 1 }
             | .red    => { coeffA := 4 * acc.coeffA,  coeffB := 4 * acc.coeffB - pow3,      depth := acc.depth + 1 }
             | .black0 => { coeffA := 8 * acc.coeffA,  coeffB := 8 * acc.coeffB - pow3,      depth := acc.depth + 1 }
             | .black1 => { coeffA := 12 * acc.coeffA, coeffB := 12 * acc.coeffB + 3 * pow3, depth := acc.depth + 1 }
           LNode.mk (nxt.coeffA + nxt.coeffB) nxt.depth) =
          lSystemStepDown op { rawNum := acc.coeffA + acc.coeffB, depth := acc.depth } := by
        cases op <;> unfold lSystemStepDown <;> dsimp only <;> congr 1 <;> omega
      rw [← hstep]
      exact ih _

/-- Мультипликатор шага `m(op) ∈ {2, 4, 8, 12}` -/
def opMul (op : FreeOp) : Int :=
  match op with
  | .blue   => 2
  | .red    => 4
  | .black0 => 8
  | .black1 => 12

/-- Аддитивный сдвиг шага `δ(op) ∈ {-1, -1, -1, +3}` -/
def opDelta (op : FreeOp) : Int :=
  match op with
  | .blue   => -1
  | .red    => -1
  | .black0 => -1
  | .black1 => 3

/-- Явная аналитическая сумма для свободного члена `B_w` на глубине `startDepth`:
    $$B_w = \sum_{i=0}^{d-1} \delta(op_i) \cdot 3^{\text{startDepth} + i} \cdot A_{w[i+1 \dots d-1]}$$ -/
def explicitCoeffB (w : List FreeOp) (startDepth : Nat := 0) : Int :=
  match w with
  | [] => 0
  | op :: rest =>
      let pow3 : Int := (3 ^ startDepth : Nat)
      let suffixA := (compileLWord rest).coeffA
      opDelta op * pow3 * suffixA + explicitCoeffB rest (startDepth + 1)

/-- Вспомогательная лемма: `compileLWord` с произвольного начального состояния `acc` -/
theorem compileLWord_foldl_step (ws : List FreeOp) (acc : LWordForm) :
    let res := ws.foldl (fun a op =>
      let pow3 : Int := (3 ^ a.depth : Nat)
      match op with
      | .blue   => { coeffA := 2 * a.coeffA,  coeffB := 2 * a.coeffB - pow3,      depth := a.depth + 1 }
      | .red    => { coeffA := 4 * a.coeffA,  coeffB := 4 * a.coeffB - pow3,      depth := a.depth + 1 }
      | .black0 => { coeffA := 8 * a.coeffA,  coeffB := 8 * a.coeffB - pow3,      depth := a.depth + 1 }
      | .black1 => { coeffA := 12 * a.coeffA, coeffB := 12 * a.coeffB + 3 * pow3, depth := a.depth + 1 }
    ) acc
    res.coeffA = acc.coeffA * (compileLWord ws).coeffA ∧
    res.coeffB = acc.coeffB * (compileLWord ws).coeffA + explicitCoeffB ws acc.depth := by
  induction ws generalizing acc with
  | nil =>
      dsimp only [List.foldl_nil, compileLWord, explicitCoeffB]
      omega
  | cons op rest ih =>
      dsimp only [List.foldl_cons, explicitCoeffB]
      let pow3 : Int := (3 ^ acc.depth : Nat)
      let acc1 : LWordForm := match op with
        | .blue   => { coeffA := 2 * acc.coeffA,  coeffB := 2 * acc.coeffB - pow3,      depth := acc.depth + 1 }
        | .red    => { coeffA := 4 * acc.coeffA,  coeffB := 4 * acc.coeffB - pow3,      depth := acc.depth + 1 }
        | .black0 => { coeffA := 8 * acc.coeffA,  coeffB := 8 * acc.coeffB - pow3,      depth := acc.depth + 1 }
        | .black1 => { coeffA := 12 * acc.coeffA, coeffB := 12 * acc.coeffB + 3 * pow3, depth := acc.depth + 1 }
      have h_rest := ih acc1
      have h_headA : (compileLWord (op :: rest)).coeffA = opMul op * (compileLWord rest).coeffA := by
        unfold compileLWord
        dsimp only [List.foldl_cons]
        let base1 : LWordForm := match op with
          | .blue   => { coeffA := 2 * 1,  coeffB := 2 * 0 - (3 ^ 0 : Nat),      depth := 1 }
          | .red    => { coeffA := 4 * 1,  coeffB := 4 * 0 - (3 ^ 0 : Nat),      depth := 1 }
          | .black0 => { coeffA := 8 * 1,  coeffB := 8 * 0 - (3 ^ 0 : Nat),      depth := 1 }
          | .black1 => { coeffA := 12 * 1, coeffB := 12 * 0 + 3 * (3 ^ 0 : Nat), depth := 1 }
        have h_base := (ih base1).1
        rw [h_base]
        cases op <;> unfold opMul <;> dsimp only [base1] <;> rfl
      rw [h_rest.1, h_rest.2, h_headA]
      cases op <;> unfold opMul opDelta <;> dsimp only [acc1, pow3] <;> constructor
      all_goals
        generalize (compileLWord rest).coeffA = A
        generalize explicitCoeffB rest (acc.depth + 1) = B
        simp only [Int.add_mul, Int.sub_mul, Int.neg_mul, Int.one_mul, Int.mul_assoc]
        have hc2  : acc.coeffA * (2 * A) = 2 * (acc.coeffA * A) := Int.mul_left_comm _ _ _
        have hc4  : acc.coeffA * (4 * A) = 4 * (acc.coeffA * A) := Int.mul_left_comm _ _ _
        have hc8  : acc.coeffA * (8 * A) = 8 * (acc.coeffA * A) := Int.mul_left_comm _ _ _
        have hc12 : acc.coeffA * (12 * A) = 12 * (acc.coeffA * A) := Int.mul_left_comm _ _ _
        have hbc2  : acc.coeffB * (2 * A) = 2 * (acc.coeffB * A) := Int.mul_left_comm _ _ _
        have hbc4  : acc.coeffB * (4 * A) = 4 * (acc.coeffB * A) := Int.mul_left_comm _ _ _
        have hbc8  : acc.coeffB * (8 * A) = 8 * (acc.coeffB * A) := Int.mul_left_comm _ _ _
        have hbc12 : acc.coeffB * (12 * A) = 12 * (acc.coeffB * A) := Int.mul_left_comm _ _ _
        omega


/-- **ТЕОРЕМА ОБ АНАЛИТИЧЕСКОМ РАЗЛОЖЕНИИ $B_w$ (`compileLWord_coeffB_eq_explicitB`).**
Свободный член $B_w$ любого L-слова в точности равен явной полиномиальной сумме
по всем позициям слова:
$$B_w = \sum_{i=0}^{d-1} \delta(op_i) \cdot 3^i \cdot A_{w[i+1 \dots d-1]}$$ -/
theorem compileLWord_coeffB_eq_explicitB (w : List FreeOp) :
    (compileLWord w).coeffB = explicitCoeffB w 0 := by
  unfold compileLWord
  have h := (compileLWord_foldl_step w { coeffA := 1, coeffB := 0, depth := 0 }).2
  simpa using h




/-- Демонстрационный прогон моста `LSystem -> Nat` -/
def run : IO Unit := do
  IO.println "=== 1. Синтез L-слова для нечётных чисел и проверка диофантова уравнения ==="
  for oddN in [5, 13, 21, 25, 27, 12345] do
    let w := oddNumberToLWord 200 oddN
    let form := compileLWord w
    let hit := resolveWordToNat w
    IO.println s!"Число {oddN}:"
    IO.println s!"  • L-слово (длина {w.length}): {w}"
    IO.println s!"  • Аффинная форма: {form}"
    IO.println s!"  • Сверка (3^d | A_w + B_w): {hit}"

end CollatzRemake.p02__Bridges.f021t__LSystemToNat
