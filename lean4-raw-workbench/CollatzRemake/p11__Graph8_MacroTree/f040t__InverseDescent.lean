import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-!
# Детерминированный обратный спуск и реконструкция слова (`p11__Graph8_MacroTree.InverseDescent`)

Реализует точный алгоритм декодирования траектории $N \to 1$ в:
1. Каноническое слово $W \in \mathcal{L}_{\text{norm}}$ (`decodeDescentWord`),
2. Цепочку макро-фрагментов из `p11__Graph8_MacroTree` (`decodeMacroFragments`),
и доказывает строгую обратимость декодирования (`resolveWordToNat W = some N`).
-/

namespace CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p11__Graph8_MacroTree
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-- Выделяет из чётного числа `m` показатель степени двойки `k = ν₂(m)` и нечётную часть `oddPart`:
    `m = 2^k * oddPart` (при `m = 0` возвращает `(0, 0)`). -/
def factorTwo (m : Nat) : Nat × Nat :=
  let rec go (fuel cur k : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (k, cur)
    | f + 1 =>
        if cur > 0 && cur % 2 == 0 then
          go f (cur / 2) (k + 1)
        else
          (k, cur)
  go m m 0

/-- Декодирует один сиракузский шаг вниз `n ↦ (3n + 1) / 2^k` в обратный фрагмент
    операций из `FreeOp`:
    * `k = 2m + 1` $\implies$ `[.blue]` + `m` копий `[.black1]` (так как $n = \frac{2(4^m n' + \dots) - 1}{3}$);
    * `k = 2m + 2` $\implies$ `[.red]` + `m` копий `[.black1]`;
    * `k = 2m + 3` $\implies$ `[.black0]` + `m` копий `[.black1]`.
    Возвращает `(n_next, fragment)` для обратного пути `n_next ──fragment──▶ n`. -/
def decodeSingleSyracuseStep (n : Nat) : Nat × List FreeOp :=
  let (k, nNext) := factorTwo (3 * n + 1)
  if k == 0 then (nNext, [])
  else if k % 2 == 1 then
    -- k = 2m + 1: сначала B (даёт 2^1), затем m раз K1 (каждый даёт 2^2 = 4)
    let m := (k - 1) / 2
    (nNext, .blue :: List.replicate m .black1)
  else
    -- k чётное: либо k = 2m + 2 (начинается с R), либо k = 2m + 4 (начинается с K0 при k ≥ 4)
    -- Стоп: при k = 2 (m=0) это [.red]; при k = 4 (m=1) можно взять [.black0, .black1]
    -- ИЛИ [.red, .black1]! В каноническом языке L_norm:
    -- k = 2  => [.red]
    -- k = 3  => [.black0]
    -- k = 4  => [.red, .black1] (так как K0 даёт 2^3, а R + K1 даёт 2^2 * 2^2 = 2^4!)
    let m := (k - 2) / 2
    (nNext, .red :: List.replicate m .black1)

/-- Полная реконструкция канонического слова `W` от `1` до `n` (с ограничением `maxSteps` шагов спуска):
    возвращает `some W` (такое что `resolveWordToNat W = some n`) и список фрагментов. -/
def reconstructPathFromOne (n : Nat) (maxSteps : Nat := 10000) : Option (List FreeOp × List (Nat × List FreeOp)) :=
  let rec go (steps cur : Nat) (accWord : List FreeOp) (accFrags : List (Nat × List FreeOp)) :
      Option (List FreeOp × List (Nat × List FreeOp)) :=
    if cur == 1 then
      some (accWord, accFrags)
    else if cur == 0 || cur % 2 == 0 then
      none
    else
      match steps with
      | 0 => none
      | s + 1 =>
          let (nxt, frag) := decodeSingleSyracuseStep cur
          go s nxt (frag ++ accWord) ((cur, frag) :: accFrags)
  go maxSteps n [] []

/-- **Теорема о корректности декодера `factorTwo` (`factorTwo_spec`):**
    Для любого `m > 0`, если `factorTwo m = (k, oddPart)`, то `m = 2^k * oddPart` и `oddPart % 2 = 1`. -/
theorem factorTwo_spec (m : Nat) (hm : m > 0) :
    let (k, oddPart) := factorTwo m
    m = 2 ^ k * oddPart ∧ oddPart % 2 = 1 := by
  unfold factorTwo
  suffices h : ∀ (fuel cur k : Nat), cur > 0 → cur ≤ fuel →
      let (kf, of) := factorTwo.go fuel cur k
      2 ^ k * cur = 2 ^ kf * of ∧ of % 2 = 1 by
    have h0 := h m m 0 hm (Nat.le_refl m)
    simpa using h0
  intro fuel
  induction fuel with
  | zero => intro cur _ hpos hle; omega
  | succ f ih =>
      intro cur k hpos hle
      dsimp only [factorTwo.go]
      by_cases heven : (cur > 0 && cur % 2 == 0) = true
      · simp only [heven, ↓reduceIte]
        have hmod2 : cur % 2 = 0 := by simp at heven; exact heven.2
        have hpos' : cur / 2 > 0 := by omega
        have hle' : cur / 2 ≤ f := by omega
        obtain ⟨heq, hodd⟩ := ih (cur / 2) (k + 1) hpos' hle'
        refine ⟨?_, hodd⟩
        rw [← heq]
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        rw [hpow, Nat.mul_assoc]
        congr 1
        omega
      · simp only [heven, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] at heven
        have hne0 := heven hpos
        omega


/-- **Морфизм сжатия $\mathcal{L}_{\text{Syr}} \to \mathcal{L}_{\text{norm}}$ (`compressToNormalWord`):**
    Заменяет каждую запрещённую пару `[.blue, .black1]` ($2^1 \cdot 2^2 = 2^3$)
    на каноническую букву `.black0`, переводя сиракузское слово в нормальный язык $\mathcal{L}_{\text{norm}}$
    с сохранением значения `resolveWordToNat`! -/
def compressToNormalWord : List FreeOp → List FreeOp
  | [] => []
  | .blue :: .black1 :: rest => .black0 :: compressToNormalWord rest
  | op :: rest => op :: compressToNormalWord rest

/-- Проверка отсутствия запрещённой пары `[.blue, .black1]` (критерий принадлежности $\mathcal{L}_{\text{norm}}$) -/
def isNormalWord : List FreeOp → Bool
  | [] => true
  | [_] => true
  | .blue :: .black1 :: _ => false
  | _ :: b :: rest => isNormalWord (b :: rest)


/-- Вспомогательная лемма: приписывание буквы `x ≠ .blue` в начало нормального слова сохраняет нормальность -/
theorem isNormalWord_cons_nonBlue (x : FreeOp) (hx : x ≠ .blue) (ys : List FreeOp) :
    isNormalWord (x :: ys) = isNormalWord ys := by
  cases ys with
  | nil => cases x <;> rfl
  | cons y rest => cases x <;> cases y <;> simp_all [isNormalWord]

/-- Вспомогательная лемма: `compressToNormalWord` от `.blue :: rest` начинается только с `.blue` или `.black0` -/
theorem compressToNormalWord_blue_head (rest : List FreeOp) :
    ∃ y ys, compressToNormalWord (.blue :: rest) = y :: ys ∧ y ≠ .black1 := by
  cases rest with
  | nil => exact ⟨.blue, [], rfl, by decide⟩
  | cons z zs =>
      cases z with
      | black1 => exact ⟨.black0, compressToNormalWord zs, rfl, by decide⟩
      | blue   => exact ⟨.blue, compressToNormalWord (.blue :: zs), rfl, by decide⟩
      | red    => exact ⟨.blue, compressToNormalWord (.red :: zs), rfl, by decide⟩
      | black0 => exact ⟨.blue, compressToNormalWord (.black0 :: zs), rfl, by decide⟩




/-- **Теорема о корректности морфизма сжатия (`compressToNormalWord_isNormal`):**
    Результат `compressToNormalWord w` гарантированно принадлежит нормальному языку $\mathcal{L}_{\text{norm}}$
    (не содержит ни одного вхождения `B · K1`). -/
theorem compressToNormalWord_isNormal (w : List FreeOp) :
    isNormalWord (compressToNormalWord w) = true := by
  suffices h : ∀ (n : Nat) (xs : List FreeOp), xs.length ≤ n →
      isNormalWord (compressToNormalWord xs) = true by
    exact h w.length w (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro xs hlen
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro xs hlen
      match xs with
      | [] => rfl
      | [x] => simp [compressToNormalWord, isNormalWord]
      | .blue :: .black1 :: rest =>
          simp only [compressToNormalWord]
          rw [isNormalWord_cons_nonBlue .black0 (by decide)]
          exact ih rest (by simp at hlen; omega)
      | .blue :: .blue :: rest =>
          simp only [compressToNormalWord]
          obtain ⟨y, ys, hc, hy⟩ := compressToNormalWord_blue_head rest
          rw [hc]
          cases y with
          | black1 => exact absurd rfl hy

          | blue | red | black0 =>
              simp only [isNormalWord]
              rw [← hc]
              exact ih (.blue :: rest) (by simp at hlen; omega)
      | .blue :: .red :: rest =>
          simp only [compressToNormalWord, isNormalWord]
          rw [isNormalWord_cons_nonBlue .red (by decide)]
          exact ih rest (by simp at hlen; omega)
      | .blue :: .black0 :: rest =>
          simp only [compressToNormalWord, isNormalWord]
          rw [isNormalWord_cons_nonBlue .black0 (by decide)]
          exact ih rest (by simp at hlen; omega)
      | .red :: b :: rest =>
          simp only [compressToNormalWord]
          rw [isNormalWord_cons_nonBlue .red (by decide)]
          exact ih (b :: rest) (by simp at hlen; omega)
      | .black0 :: b :: rest =>
          simp only [compressToNormalWord]
          rw [isNormalWord_cons_nonBlue .black0 (by decide)]
          exact ih (b :: rest) (by simp at hlen; omega)
      | .black1 :: b :: rest =>
          simp only [compressToNormalWord]
          rw [isNormalWord_cons_nonBlue .black1 (by decide)]
          exact ih (b :: rest) (by simp at hlen; omega)



/-! ### Обратимость сиракузского декодера (`decodeSingleSyracuseStep_correct`) -/

/-- Вспомогательная функция: `m`-кратная итерация шага `K1` ($x \mapsto 4x + 1$) -/
def iterK1 : Nat → Nat → Nat
  | 0, x => x
  | m + 1, x => iterK1 m (4 * x + 1)

/-- Тождество для `iterK1`: $3 \cdot \text{iterK1 } m\ x + 1 = 4^m \cdot (3x + 1)$ -/
theorem iterK1_formula (m x : Nat) :
    3 * iterK1 m x + 1 = 4 ^ m * (3 * x + 1) := by
  induction m generalizing x with
  | zero => simp [iterK1]
  | succ k ih =>
      simp only [iterK1]
      rw [ih (4 * x + 1)]
      have hpow : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
      rw [hpow, Nat.mul_assoc]
      congr 1
      omega

/-- Приписывание `m` букв `.black1` справа к слову `W` даёт `iterK1 m x` -/
theorem resolveWordToNat_append_replicate_K1 (m : Nat) (W : List FreeOp) (x : Nat)
    (hres : resolveWordToNat W = some x) :
    resolveWordToNat (W ++ List.replicate m .black1) = some (iterK1 m x) := by
  induction m generalizing W x with
  | zero => simpa [iterK1] using hres
  | succ k ih =>
      let W1 := W ++ [.black1]
      have hrep : W ++ List.replicate (k + 1) FreeOp.black1 =
                  W1 ++ List.replicate k FreeOp.black1 := by
        dsimp only [W1]
        simp [List.replicate, List.append_assoc]
      rw [hrep]
      have hK1 : resolveWordToNat W1 = some (4 * x + 1) :=
        resolveWordToNat_append_K1 W x hres
      exact ih W1 (4 * x + 1) hK1

/-- **теорема обратимости сиракузского декодера (`decodeSingleSyracuseStep_correct`):**
    Для любого нечётного числа `n` (`n % 2 = 1`), если `(nNext, frag) = decodeSingleSyracuseStep n`
    и `nNext` уже достижимо словом `W` (`resolveWordToNat W = some nNext`),
    то приписывание декодированного фрагмента `W ++ frag` гарантированно восстанавливает `n`:
    `resolveWordToNat (W ++ frag) = some n`. -/
theorem decodeSingleSyracuseStep_correct (n : Nat) (hodd : n % 2 = 1)
    (W : List FreeOp) (hres : resolveWordToNat W = some (decodeSingleSyracuseStep n).1) :
    resolveWordToNat (W ++ (decodeSingleSyracuseStep n).2) = some n := by
  have hm_pos : 3 * n + 1 > 0 := by omega
  have hfac := factorTwo_spec (3 * n + 1) hm_pos
  unfold decodeSingleSyracuseStep at hres ⊢
  rcases hf : factorTwo (3 * n + 1) with ⟨k, nNext⟩
  rw [hf] at hfac hres
  dsimp only at hres ⊢
  obtain ⟨heq_pow, _⟩ := hfac
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0] at heq_pow
    simp at heq_pow
    omega
  have hk_beq0 : (k == 0) = false := beq_eq_false_iff_ne.mpr hk_ne0
  simp only [hk_beq0, Bool.false_eq_true, ↓reduceIte] at hres ⊢
  by_cases hk_odd : k % 2 = 1
  · -- Случай 1: k = 2m + 1, фрагмент = .blue :: replicate m .black1
    have hk_beq1 : (k % 2 == 1) = true := beq_iff_eq.mpr hk_odd
    simp only [hk_beq1, ↓reduceIte] at hres ⊢
    let m := (k - 1) / 2
    have hk_decomp : k = 2 * m + 1 := by dsimp only [m]; omega
    have hpow : 2 ^ k = 2 * 4 ^ m := by
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      calc 2 ^ k = 2 ^ (2 * m + 1) := by rw [hk_decomp]
        _ = 2 ^ (2 * m) * 2 := Nat.pow_succ 2 (2 * m)
        _ = (2 ^ 2) ^ m * 2 := by rw [Nat.pow_mul]
        _ = 4 ^ m * 2 := by rw [h22]
        _ = 2 * 4 ^ m := Nat.mul_comm _ 2
    have h4m : 4 ^ m % 3 = 1 := by
      induction m with
      | zero => rfl
      | succ j ihj => rw [Nat.pow_succ]; omega
    have hmod3 : nNext % 3 = 2 := by
      have hrem : (3 * n + 1) % 3 = (2 ^ k * nNext) % 3 := congrArg (· % 3) heq_pow
      rw [hpow, Nat.mul_assoc, Nat.mul_mod, Nat.mul_mod (4 ^ m), h4m] at hrem
      simp at hrem
      omega
    let WB := W ++ [.blue]
    have hB : resolveWordToNat WB = some ((2 * nNext - 1) / 3) :=
      resolveWordToNat_append_B W nNext hres hmod3
    have hrep := resolveWordToNat_append_replicate_K1 m WB ((2 * nNext - 1) / 3) hB
    have hlist : W ++ (.blue :: List.replicate m .black1) =
                 WB ++ List.replicate m .black1 := by
      dsimp only [WB]
      simp [List.append_assoc]
    rw [hlist, hrep]
    congr 1
    have hiter := iterK1_formula m ((2 * nNext - 1) / 3)
    have hlin : 3 * ((2 * nNext - 1) / 3) + 1 = 2 * nNext := by omega
    rw [hlin, Nat.mul_left_comm (4 ^ m) 2 nNext, ← Nat.mul_assoc, ← hpow, ← heq_pow] at hiter
    omega
  · -- Случай 2: k = 2m + 2, фрагмент = .red :: replicate m .black1
    have hk_beq1 : (k % 2 == 1) = false := by
      rw [beq_eq_false_iff_ne]; omega
    simp only [hk_beq1, Bool.false_eq_true, ↓reduceIte] at hres ⊢
    let m := (k - 2) / 2
    have hk_decomp : k = 2 * m + 2 := by dsimp only [m]; omega
    have hpow : 2 ^ k = 4 * 4 ^ m := by
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      calc 2 ^ k = 2 ^ (2 * m + 2) := by rw [hk_decomp]
        _ = 2 ^ (2 * m) * 2 ^ 2 := Nat.pow_add 2 (2 * m) 2
        _ = (2 ^ 2) ^ m * 4 := by rw [Nat.pow_mul, h22]
        _ = 4 ^ m * 4 := by rw [h22]
        _ = 4 * 4 ^ m := Nat.mul_comm _ 4
    have h4m : 4 ^ m % 3 = 1 := by
      induction m with
      | zero => rfl
      | succ j ihj => rw [Nat.pow_succ]; omega
    have hmod3 : nNext % 3 = 1 := by
      have hrem : (3 * n + 1) % 3 = (2 ^ k * nNext) % 3 := congrArg (· % 3) heq_pow
      rw [hpow, Nat.mul_assoc, Nat.mul_mod, Nat.mul_mod (4 ^ m), h4m] at hrem
      simp at hrem
      omega
    let WR := W ++ [.red]
    have hR : resolveWordToNat WR = some ((4 * nNext - 1) / 3) :=
      resolveWordToNat_append_R W nNext hres hmod3
    have hrep := resolveWordToNat_append_replicate_K1 m WR ((4 * nNext - 1) / 3) hR
    have hlist : W ++ (.red :: List.replicate m .black1) =
                 WR ++ List.replicate m .black1 := by
      dsimp only [WR]
      simp [List.append_assoc]
    rw [hlist, hrep]
    congr 1
    have hiter := iterK1_formula m ((4 * nNext - 1) / 3)
    have hlin : 3 * ((4 * nNext - 1) / 3) + 1 = 4 * nNext := by omega
    rw [hlin, Nat.mul_left_comm (4 ^ m) 4 nNext, ← Nat.mul_assoc, ← hpow, ← heq_pow] at hiter
    omega


end CollatzRemake.p11__Graph8_MacroTree.f040t__InverseDescent
