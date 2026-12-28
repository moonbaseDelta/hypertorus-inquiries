import CollatzRemake.p15__Graph12_PermutohedronOrder.f060t__PermutohedronExtremal

/-!
# Закон Потолка Намотки и стерильность подпороговых пермутоэдров (`p15__Graph12_PermutohedronOrder.f061t__WindingCeiling`)

Связывает глобальную вариационную теорему `permutohedron_global_max` с разрешимостью
слов в $\mathbb{N}_{\text{odd}}$ (`resolveWordToNat`):
* `evalWordOnRoot_eq_evalRat`: точное совпадение числителя и знаменателя `evalWordOnRoot W`
  с рациональной проекцией `evalRat W (1, 1)`.
* `blue_preserves_below_one`: зона $\pi_{\mathbb{Q}} < 1$ (`num < den`) является
  абсолютным поглотителем для серии синих букв $B^k$.
* `permutohedron_ceiling_below_one_sterile`: **Теорема стерильности подпорогового пермутоэдра** —
  если для слова $W$ потолок его пермутоэдра `sortDesc W` строго меньше `1` (`num < den`),
  то $W$ **не может разрешиться ни в одно число $N \ge 1$** (`resolveWordToNat W = some N → N = 0`).
* `sterile_layer_A_cB6` & `sterile_layer_B_cB31`: формальные сертификаты стерильности
  для всех слов пермутоэдров `(6, 1, 1, 1)` и `(31, 12, 4, 4)` (из $\approx 10^{22}$ перестановок).
-/

namespace CollatzRemake.p15__Graph12_PermutohedronOrder

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat



theorem int_ofNat_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction b with
  | zero => simp
  | succ n ih =>
      have hs : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := rfl
      rw [Nat.mul_succ, hs, Int.mul_add, Int.mul_one, ← ih]
      omega


/-- Точное пропорциональное равенство между несокращённым узлом `evalWordOnRoot W`
    и рациональной парой `evalRat W (1, 1)`:
    `(evalWordOnRoot W).rawNum * r.2 = r.1 * 3 ^ (evalWordOnRoot W).depth` -/
theorem evalWordOnRoot_eq_evalRat (W : List FreeOp) :
    (evalWordOnRoot W).rawNum * ((evalRat W (1, 1)).2 : Int) =
    (evalRat W (1, 1)).1 * ((3 ^ (evalWordOnRoot W).depth : Nat) : Int) := by
  have hrev : ∀ rev : List FreeOp,
      (evalWordOnRoot rev.reverse).rawNum * ((evalRat rev.reverse (1, 1)).2 : Int) =
      (evalRat rev.reverse (1, 1)).1 * ((3 ^ (evalWordOnRoot rev.reverse).depth : Nat) : Int) := by
    intro rev
    induction rev with
    | nil => decide
    | cons op tail ih =>
        have hlist : (op :: tail).reverse = tail.reverse ++ [op] := by simp [List.reverse_cons]
        rw [hlist]
        have hrat : evalRat (tail.reverse ++ [op]) (1, 1) = stepRat (evalRat tail.reverse (1, 1)) op := by
          simp [evalRat, List.foldl_append]
        have hnode : evalWordOnRoot (tail.reverse ++ [op]) = lSystemStepDown op (evalWordOnRoot tail.reverse) := by
          cases op <;> simp [evalWordOnRoot, compileLWord, lSystemStepDown, List.foldl_append] <;> omega
        rw [hrat, hnode]
        let nd := evalWordOnRoot tail.reverse
        let r := evalRat tail.reverse (1, 1)
        change nd.rawNum * (r.2 : Int) = r.1 * ((3 ^ nd.depth : Nat) : Int) at ih
        cases op <;> simp only [lSystemStepDown, stepRat, Nat.pow_succ]
        · -- .blue
          have h3 : ((3 ^ nd.depth * 3 : Nat) : Int) = ((3 ^ nd.depth : Nat) : Int) * 3 := int_ofNat_mul _ _
          have hd : ((3 * r.2 : Nat) : Int) = 3 * (r.2 : Int) := int_ofNat_mul _ _
          rw [h3, hd, Int.sub_mul, Int.mul_assoc,
              Int.mul_left_comm (evalWordOnRoot tail.reverse).rawNum 3 (r.2 : Int),
              Int.mul_left_comm 2 3 _, ih,
              Int.sub_mul, Int.mul_comm ((3 ^ nd.depth : Nat) : Int) 3,
              Int.mul_assoc 2 r.1 _, Int.mul_left_comm r.1 3 _, Int.mul_left_comm 2 3 _,
              Int.mul_left_comm ((3 ^ nd.depth : Nat) : Int) 3 (r.2 : Int),
              Int.mul_comm (r.2 : Int) _, Int.mul_assoc]
        · -- .red
          have h3 : ((3 ^ nd.depth * 3 : Nat) : Int) = ((3 ^ nd.depth : Nat) : Int) * 3 := int_ofNat_mul _ _
          have hd : ((3 * r.2 : Nat) : Int) = 3 * (r.2 : Int) := int_ofNat_mul _ _
          rw [h3, hd, Int.sub_mul, Int.mul_assoc,
              Int.mul_left_comm (evalWordOnRoot tail.reverse).rawNum 3 (r.2 : Int),
              Int.mul_left_comm 4 3 _, ih,
              Int.sub_mul, Int.mul_comm ((3 ^ nd.depth : Nat) : Int) 3,
              Int.mul_assoc 4 r.1 _, Int.mul_left_comm r.1 3 _, Int.mul_left_comm 4 3 _,
              Int.mul_left_comm ((3 ^ nd.depth : Nat) : Int) 3 (r.2 : Int),
              Int.mul_comm (r.2 : Int) _, Int.mul_assoc]
        · -- .black0
          have h3 : ((3 ^ nd.depth * 3 : Nat) : Int) = ((3 ^ nd.depth : Nat) : Int) * 3 := int_ofNat_mul _ _
          have hd : ((3 * r.2 : Nat) : Int) = 3 * (r.2 : Int) := int_ofNat_mul _ _
          rw [h3, hd, Int.sub_mul, Int.mul_assoc,
              Int.mul_left_comm (evalWordOnRoot tail.reverse).rawNum 3 (r.2 : Int),
              Int.mul_left_comm 8 3 _, ih,
              Int.sub_mul, Int.mul_comm ((3 ^ nd.depth : Nat) : Int) 3,
              Int.mul_assoc 8 r.1 _, Int.mul_left_comm r.1 3 _, Int.mul_left_comm 8 3 _,
              Int.mul_left_comm ((3 ^ nd.depth : Nat) : Int) 3 (r.2 : Int),
              Int.mul_comm (r.2 : Int) _, Int.mul_assoc]


        · -- .black1
          have h3 : ((3 ^ nd.depth * 3 : Nat) : Int) = ((3 ^ nd.depth : Nat) : Int) * 3 := int_ofNat_mul _ _
          have h12 : (12 : Int) * (evalWordOnRoot tail.reverse).rawNum = 3 * (4 * (evalWordOnRoot tail.reverse).rawNum) := by omega
          rw [h3, h12, Int.add_mul,
              Int.mul_assoc 3 (4 * (evalWordOnRoot tail.reverse).rawNum) _,
              Int.mul_assoc 4 (evalWordOnRoot tail.reverse).rawNum _, ih,
              Int.add_mul, ← Int.mul_assoc 4 r.1 _,
              Int.mul_left_comm 3 (4 * r.1) _, Int.mul_comm ((3 ^ nd.depth : Nat) : Int) 3,
              Int.mul_assoc 3 ((3 ^ nd.depth : Nat) : Int) (r.2 : Int),
              Int.mul_comm ((3 ^ nd.depth : Nat) : Int) (r.2 : Int),
              Int.mul_left_comm 3 (r.2 : Int) ((3 ^ nd.depth : Nat) : Int)]
  simpa using hrev W.reverse


/-- **Закон поглощения синей ловушкой (`blue_preserves_below_one`):**
    Если рациональное состояние `(num, den)` строго меньше `1` (`num < den`),
    то серия из `k` синих букв `B` удерживает его строго ниже `1`. -/
theorem blue_preserves_below_one : ∀ (k : Nat) (num : Int) (den : Nat),
    den > 0 → num < (den : Int) →
    (evalRat (List.replicate k .blue) (num, den)).1 <
    ((evalRat (List.replicate k .blue) (num, den)).2 : Int)
  | 0, num, den, _, hlt => hlt
  | k + 1, num, den, hden, hlt => by
      simp only [List.replicate, evalRat, List.foldl, stepRat]
      apply blue_preserves_below_one k (2 * num - (den : Int)) (3 * den) (by omega)
      omega

/-- **Теорема стерильности подпорогового пермутоэдра (`permutohedron_ceiling_below_one_sterile`):**
    Если потолок пермутоэдра слова `W` (`sortDesc W`) строго меньше `1` (`num < den`),
    то слово `W` **не может разрешиться ни в одно натуральное число `N ≥ 1`**. -/
theorem permutohedron_ceiling_below_one_sterile (W : List FreeOp)
    (hceil : (evalRat (sortDesc W) (1, 1)).1 < ((evalRat (sortDesc W) (1, 1)).2 : Int))
    (N : Nat) (hres : resolveWordToNat W = some N) :
    False := by
  have hmax := permutohedron_global_max W 1 1 (by decide)
  have hlt_W : (evalRat W (1, 1)).1 < ((evalRat W (1, 1)).2 : Int) := by
    rw [hmax.2]
    exact Int.lt_of_le_of_lt hmax.1 hceil
  have hprop := evalWordOnRoot_eq_evalRat W
  have hden_pos : ((evalRat W (1, 1)).2 : Int) > 0 := by
    have hp := (evalRat_den_eq_and_pos W 1 1 1 (by decide)).2
    omega
  simp only [resolveWordToNat] at hres
  split at hres
  · next hcond =>
      have hpos : (evalWordOnRoot W).rawNum > 0 :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1
      have hdiv : (evalWordOnRoot W).rawNum % ((3 ^ (evalWordOnRoot W).depth : Nat) : Int) = 0 :=
        beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).2
      have hle : ((3 ^ (evalWordOnRoot W).depth : Nat) : Int) ≤ (evalWordOnRoot W).rawNum :=
        Int.le_of_dvd hpos (Int.dvd_of_emod_eq_zero hdiv)
      -- Из 3^d ≤ rawNum и den > 0 получаем 3^d * den ≤ rawNum * den
      have hmul1 : ((3 ^ (evalWordOnRoot W).depth : Nat) : Int) * ((evalRat W (1, 1)).2 : Int) ≤
                   (evalWordOnRoot W).rawNum * ((evalRat W (1, 1)).2 : Int) :=
        Int.mul_le_mul_of_nonneg_right hle (by omega)
      -- Из num < den и 3^d > 0 получаем num * 3^d < den * 3^d
      have h3_pos : ((3 ^ (evalWordOnRoot W).depth : Nat) : Int) > 0 := by
        have hp3 : (3 ^ (evalWordOnRoot W).depth : Nat) > 0 := Nat.pow_pos (by decide)
        omega
      have hmul2 : (evalRat W (1, 1)).1 * ((3 ^ (evalWordOnRoot W).depth : Nat) : Int) <
                   ((evalRat W (1, 1)).2 : Int) * ((3 ^ (evalWordOnRoot W).depth : Nat) : Int) :=
        Int.mul_lt_mul_of_pos_right hlt_W h3_pos
      rw [Int.mul_comm ((evalRat W (1, 1)).2 : Int) _] at hmul2
      omega
  · cases hres

/-- **Сертификат стерильности Серии А (`cB = 6, cR = 1, cK0 = 1, cK1 = 1`):**
    Ни одна из 504 перестановок этого пермутоэдра (в частности, любое слово `W` с `sortDesc W = [K1, K0, R, B, B, B, B, B, B]`)
    не может породить ни одного натурального числа! -/
theorem sterile_layer_A_cB6 (W : List FreeOp)
    (hsort : sortDesc W = [.black1, .black0, .red, .blue, .blue, .blue, .blue, .blue, .blue])
    (N : Nat) (hres : resolveWordToNat W = some N) : False := by
  apply permutohedron_ceiling_below_one_sterile W _ N hres
  rw [hsort]
  decide

/-- **Сертификат стерильности Серии Б (`cB = 31, cR = 12, cK0 = 4, cK1 = 4`):**
    Ни одна из $\approx 10^{22}$ перестановок этого 51-буквенного пермутоэдра
    не может породить ни одного натурального числа! -/
theorem sterile_layer_B_cB31 (W : List FreeOp)
    (hsort : sortDesc W = List.replicate 4 .black1 ++ List.replicate 4 .black0 ++
                          List.replicate 12 .red ++ List.replicate 31 .blue)
    (N : Nat) (hres : resolveWordToNat W = some N) : False := by
  apply permutohedron_ceiling_below_one_sterile W _ N hres
  rw [hsort]
  native_decide

end CollatzRemake.p15__Graph12_PermutohedronOrder
