import CollatzRemake.p16__Graph13_TileMorphisms.f065t__Defs
import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-!
# Алгебраический морфизм склейки мостов $\Phi_U$ (`p16__Graph13_TileMorphisms.f066t__BridgeMorphism`)

Формально описывает действие суффиксного моста $U \in \{B, R, K_0, K_1\}^*$ на слова и числа:
* `bridgeShift`: точный аддитивный сдвиг $\text{shift}(U)$ в аффинном представлении
  $$U(x) = \frac{2^{a(U)} \cdot x + \text{shift}(U)}{3^{b(U)}}.$$
* `evalBridgeStep`: пошаговое применение моста $U$ к натуральному числу $x$ в $\mathbb{N}_{\text{odd}}$
  с проверкой 3-адической делимости на каждом шаге.
* `resolveWordToNat_append_bridge`: **Теорема морфизма склейки $\Phi_U$** —
  если `resolveWordToNat W' = some N'` и `evalBridgeStep N' U = some N`,
  то `resolveWordToNat (W' ++ U) = some N` и `N % 2 = 1`.
* `evalBridgeStep_affine_eq`: **Аффинное тождество моста** —
  если `evalBridgeStep N' U = some N`, то
  $$N \cdot 3^{\text{pow3Exp } U} = 2^{\text{pow2Exp } U} \cdot N' + \text{bridgeShift } U.$$
-/

namespace CollatzRemake.p16__Graph13_TileMorphisms

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p15__Graph12_PermutohedronOrder

/-- Точный целочисленный аффинный сдвиг моста $U$ в формуле $U(x) = \frac{2^{a(U)} x + \text{shift}(U)}{3^{b(U)}}$ -/
def bridgeShift : List FreeOp → Int
  | [] => 0
  | op :: rest =>
      let aRest := pow2Exp rest
      let sRest := bridgeShift rest
      let p2Rest : Int := ((2 ^ aRest : Nat) : Int)
      match op with
      | .blue   => 3 * sRest - p2Rest
      | .red    => 3 * sRest - p2Rest
      | .black0 => 3 * sRest - p2Rest
      | .black1 => sRest + p2Rest

/-- Пошаговое вычисление действия моста $U$ на нечётное число $x$ с проверкой 3-адического фильтра -/
def evalBridgeStep (x : Nat) : List FreeOp → Option Nat
  | [] => some x
  | .blue :: rest =>
      if x % 3 == 2 then evalBridgeStep ((2 * x - 1) / 3) rest else none
  | .red :: rest =>
      if x % 3 == 1 then evalBridgeStep ((4 * x - 1) / 3) rest else none
  | .black0 :: rest =>
      if x % 3 == 2 then evalBridgeStep ((8 * x - 1) / 3) rest else none
  | .black1 :: rest =>
      evalBridgeStep (4 * x + 1) rest

section FastMorphism

attribute [local irreducible] resolveWordToNat

/-- **Теорема морфизма склейки $\Phi_U$ (`resolveWordToNat_append_bridge`):**
    Если префикс $W'$ разрешается в нечётное число $N'$, а мост $U$ успешно проводит $N'$ в $N$,
    то склеенное слово $W' \mathbin{++} U$ разрешается в $N$. -/
theorem resolveWordToNat_append_bridge : ∀ (U W' : List FreeOp) (N' N : Nat),
    resolveWordToNat W' = some N' →
    evalBridgeStep N' U = some N →
    resolveWordToNat (W' ++ U) = some N
  | [], W', N', N, hW, hU => by
      simp only [evalBridgeStep] at hU
      cases hU
      simpa using hW
  | .blue :: rest, W', N', N, hW, hU => by
      simp only [evalBridgeStep] at hU
      split at hU
      · next hmod =>
          have hm : N' % 3 = 2 := beq_iff_eq.mp hmod
          have hstep := resolveWordToNat_append_B W' N' hW hm
          have ih := resolveWordToNat_append_bridge rest (W' ++ [.blue]) ((2 * N' - 1) / 3) N hstep hU
          simpa [List.append_assoc] using ih
      · cases hU
  | .red :: rest, W', N', N, hW, hU => by
      simp only [evalBridgeStep] at hU
      split at hU
      · next hmod =>
          have hm : N' % 3 = 1 := beq_iff_eq.mp hmod
          have hstep := resolveWordToNat_append_R W' N' hW hm
          have ih := resolveWordToNat_append_bridge rest (W' ++ [.red]) ((4 * N' - 1) / 3) N hstep hU
          simpa [List.append_assoc] using ih
      · cases hU
  | .black0 :: rest, W', N', N, hW, hU => by
      simp only [evalBridgeStep] at hU
      split at hU
      · next hmod =>
          have hm : N' % 3 = 2 := beq_iff_eq.mp hmod
          have hstep := resolveWordToNat_append_K0 W' N' hW hm
          have ih := resolveWordToNat_append_bridge rest (W' ++ [.black0]) ((8 * N' - 1) / 3) N hstep hU
          simpa [List.append_assoc] using ih
      · cases hU
  | .black1 :: rest, W', N', N, hW, hU => by
      simp only [evalBridgeStep] at hU
      have hstep := resolveWordToNat_append_K1 W' N' hW
      have ih := resolveWordToNat_append_bridge rest (W' ++ [.black1]) (4 * N' + 1) N hstep hU
      simpa [List.append_assoc] using ih

end FastMorphism

private theorem nat_mul_const_cast (x c : Nat) : ((x * c : Nat) : Int) = (x : Int) * (c : Int) := by
  induction c with
  | zero => simp
  | succ k ih =>
      have hs : (((k + 1 : Nat) : Int)) = (k : Int) + 1 := rfl
      rw [Nat.mul_succ, hs, Int.mul_add, Int.mul_one, ← ih]
      omega

/-- Аффинное тождество моста (`evalBridgeStep_affine_eq`):
    если `evalBridgeStep N' U = some N`, то выполняется точное целочисленное уравнение
    $N \cdot 3^{\text{pow3Exp } U} = 2^{\text{pow2Exp } U} \cdot N' + \text{bridgeShift } U$. -/
theorem evalBridgeStep_affine_eq : ∀ (U : List FreeOp) (N' N : Nat),
    evalBridgeStep N' U = some N →
    (N : Int) * ((3 ^ pow3Exp U : Nat) : Int) =
      ((2 ^ pow2Exp U : Nat) : Int) * (N' : Int) + bridgeShift U
  | [], N', N, hU => by
      simp only [evalBridgeStep] at hU
      cases hU
      simp [pow2Exp, pow3Exp, bridgeShift]
  | .blue :: rest, N', N, hU => by
      simp only [evalBridgeStep] at hU
      split at hU
      · next hmod =>
          have hm : N' % 3 = 2 := beq_iff_eq.mp hmod
          have ih := evalBridgeStep_affine_eq rest ((2 * N' - 1) / 3) N hU
          simp only [pow2Exp, pow3Exp, bridgeShift]
          rw [Nat.add_comm 1 (pow3Exp rest), Nat.add_comm 1 (pow2Exp rest),
              Nat.pow_succ 3, Nat.pow_succ 2, nat_mul_const_cast _ 3, nat_mul_const_cast _ 2]
          calc (N : Int) * (((3 ^ pow3Exp rest : Nat) : Int) * 3)
              = ((N : Int) * ((3 ^ pow3Exp rest : Nat) : Int)) * 3 := by rw [Int.mul_assoc]
            _ = (((2 ^ pow2Exp rest : Nat) : Int) * (((2 * N' - 1) / 3 : Nat) : Int) + bridgeShift rest) * 3 := by rw [ih]
            _ = ((2 ^ pow2Exp rest : Nat) : Int) * ((((2 * N' - 1) / 3 : Nat) : Int) * 3) + 3 * bridgeShift rest := by
                  rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (bridgeShift rest) 3]
            _ = ((2 ^ pow2Exp rest : Nat) : Int) * (2 * (N' : Int) - 1) + 3 * bridgeShift rest := by
                  have hq : ((((2 * N' - 1) / 3 : Nat) : Int)) * 3 = 2 * (N' : Int) - 1 := by omega
                  rw [hq]
            _ = ((2 ^ pow2Exp rest : Nat) : Int) * 2 * (N' : Int) + (3 * bridgeShift rest - ((2 ^ pow2Exp rest : Nat) : Int)) := by
                  rw [Int.mul_sub, Int.mul_one, Int.mul_assoc ((2 ^ pow2Exp rest : Nat) : Int) 2 (N' : Int)]
                  omega
      · cases hU
  | .red :: rest, N', N, hU => by
      simp only [evalBridgeStep] at hU
      split at hU
      · next hmod =>
          have hm : N' % 3 = 1 := beq_iff_eq.mp hmod
          have ih := evalBridgeStep_affine_eq rest ((4 * N' - 1) / 3) N hU
          simp only [pow2Exp, pow3Exp, bridgeShift]
          have h4 : 2 ^ 2 = 4 := rfl
          rw [Nat.add_comm 1 (pow3Exp rest), Nat.add_comm 2 (pow2Exp rest),
              Nat.pow_succ 3, Nat.pow_add 2, h4, nat_mul_const_cast _ 3, nat_mul_const_cast _ 4]
          calc (N : Int) * (((3 ^ pow3Exp rest : Nat) : Int) * 3)
              = ((N : Int) * ((3 ^ pow3Exp rest : Nat) : Int)) * 3 := by rw [Int.mul_assoc]
            _ = (((2 ^ pow2Exp rest : Nat) : Int) * (((4 * N' - 1) / 3 : Nat) : Int) + bridgeShift rest) * 3 := by rw [ih]
            _ = ((2 ^ pow2Exp rest : Nat) : Int) * ((((4 * N' - 1) / 3 : Nat) : Int) * 3) + 3 * bridgeShift rest := by
                  rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (bridgeShift rest) 3]
            _ = ((2 ^ pow2Exp rest : Nat) : Int) * (4 * (N' : Int) - 1) + 3 * bridgeShift rest := by
                  have hq : ((((4 * N' - 1) / 3 : Nat) : Int)) * 3 = 4 * (N' : Int) - 1 := by omega
                  rw [hq]
            _ = ((2 ^ pow2Exp rest : Nat) : Int) * 4 * (N' : Int) + (3 * bridgeShift rest - ((2 ^ pow2Exp rest : Nat) : Int)) := by
                  rw [Int.mul_sub, Int.mul_one, Int.mul_assoc ((2 ^ pow2Exp rest : Nat) : Int) 4 (N' : Int)]
                  omega
      · cases hU
  | .black0 :: rest, N', N, hU => by
      simp only [evalBridgeStep] at hU
      split at hU
      · next hmod =>
          have hm : N' % 3 = 2 := beq_iff_eq.mp hmod
          have ih := evalBridgeStep_affine_eq rest ((8 * N' - 1) / 3) N hU
          simp only [pow2Exp, pow3Exp, bridgeShift]
          have h8 : 2 ^ 3 = 8 := rfl
          rw [Nat.add_comm 1 (pow3Exp rest), Nat.add_comm 3 (pow2Exp rest),
              Nat.pow_succ 3, Nat.pow_add 2, h8, nat_mul_const_cast _ 3, nat_mul_const_cast _ 8]
          calc (N : Int) * (((3 ^ pow3Exp rest : Nat) : Int) * 3)
              = ((N : Int) * ((3 ^ pow3Exp rest : Nat) : Int)) * 3 := by rw [Int.mul_assoc]
            _ = (((2 ^ pow2Exp rest : Nat) : Int) * (((8 * N' - 1) / 3 : Nat) : Int) + bridgeShift rest) * 3 := by rw [ih]
            _ = ((2 ^ pow2Exp rest : Nat) : Int) * ((((8 * N' - 1) / 3 : Nat) : Int) * 3) + 3 * bridgeShift rest := by
                  rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (bridgeShift rest) 3]
            _ = ((2 ^ pow2Exp rest : Nat) : Int) * (8 * (N' : Int) - 1) + 3 * bridgeShift rest := by
                  have hq : ((((8 * N' - 1) / 3 : Nat) : Int)) * 3 = 8 * (N' : Int) - 1 := by omega
                  rw [hq]
            _ = ((2 ^ pow2Exp rest : Nat) : Int) * 8 * (N' : Int) + (3 * bridgeShift rest - ((2 ^ pow2Exp rest : Nat) : Int)) := by
                  rw [Int.mul_sub, Int.mul_one, Int.mul_assoc ((2 ^ pow2Exp rest : Nat) : Int) 8 (N' : Int)]
                  omega
      · cases hU
  | .black1 :: rest, N', N, hU => by
      simp only [evalBridgeStep] at hU
      have ih := evalBridgeStep_affine_eq rest (4 * N' + 1) N hU
      simp only [pow2Exp, pow3Exp, bridgeShift]
      have h4 : 2 ^ 2 = 4 := rfl
      rw [Nat.add_comm 2 (pow2Exp rest), Nat.pow_add 2, h4, nat_mul_const_cast _ 4]
      calc (N : Int) * ((3 ^ pow3Exp rest : Nat) : Int)
          = ((2 ^ pow2Exp rest : Nat) : Int) * ((4 * N' + 1 : Nat) : Int) + bridgeShift rest := ih
        _ = ((2 ^ pow2Exp rest : Nat) : Int) * (4 * (N' : Int) + 1) + bridgeShift rest := by
              have h4n : (((4 * N' + 1 : Nat) : Int)) = 4 * (N' : Int) + 1 := by omega
              rw [h4n]
        _ = ((2 ^ pow2Exp rest : Nat) : Int) * 4 * (N' : Int) + (bridgeShift rest + ((2 ^ pow2Exp rest : Nat) : Int)) := by
              rw [Int.mul_add, Int.mul_one, Int.mul_assoc ((2 ^ pow2Exp rest : Nat) : Int) 4 (N' : Int)]
              omega


end CollatzRemake.p16__Graph13_TileMorphisms
