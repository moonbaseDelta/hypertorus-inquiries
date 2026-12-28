import CollatzRemake.s00__MembraneClaim.f114t__AdelicMembrane
--import CollatzRemake.s00__MembraneClaim.f116t__StructuralIsomorphism

/-!
# Константы-Противоходы и Двухадическая Аннигиляция (`s00__MembraneClaim.f115t__AnnihilatingConstants`)

Исследует симметричные противоходы левосторонних мембранных констант и их вырождение
при сложении по обеим ветвям числовой прямой и в $b$-адических разрядах:
* `digitComplementStream`: поразрядный противоход потока цифр $[d_0, d_1, \dots] \mapsto [(b-1)-d_0, (b-1)-d_1, \dots]$.
* `digit_complement_annihilates_without_carry`: **Теорема беспeреносной аннигиляции** —
  поразрядная сумма потока и его противохода в базе $b$ равна константе $(b-1)$ в каждом разряде
  (т.е. $b^N - 1 = -1 \in \mathbb{Z}_b$), полностью подавляя все переносы.
* `signed_branch_exact_annihilation`: **Теорема расщепления по двум ветвям прямой** —
  перевёрнутая цепная дробь ветви $\alpha n + \beta$ (числитель $-P(A)$) и зеркальной ветви
  $\alpha n - \beta$ (числитель $+P(A)$) взаимно аннигилируют в $0$ на любом шаге $A$.
* `two_adic_and_three_adic_counter_pair`: явное построение пары 2-адического и 3-адического
  противоходов $(2^D - r_2,\; 3^M - r_3)$ и доказательство их одновременного обнуления.
-/

namespace CollatzRemake.s00__MembraneClaim.f115t__AnnihilatingConstants

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f113t__InverseFormulas
open CollatzRemake.s00__MembraneClaim.f114t__AdelicMembrane
--open CollatzRemake.s00__MembraneClaim.f116t__StructuralIsomorphism

/-- Поразрядный противоход в базе `base ≥ 2`: каждая цифра $d < \text{base}$ заменяется на $(\text{base} - 1) - d$ -/
def digitComplementStream (base : Nat) (digits : List Nat) : List Nat :=
  digits.map (fun d => (base - 1) - d)

/-- Поразрядная сумма двух потоков цифр одинаковой длины -/
def pointwiseDigitSum (d1 d2 : List Nat) : List Nat :=
  (List.zip d1 d2).map (fun (x, y) => x + y)

/-- **Теорема 1 (Беспереносная аннигиляция в вырожденный поток `digit_complement_annihilates`):**
    Если все цифры потока `digits` строго меньше `base` ($\forall d \in \text{digits}, d < \text{base}$),
    то поразрядная сумма потока и его противохода `digitComplementStream base digits`
    равна списку, целиком состоящему из максимальной цифры `base - 1` (в $\mathbb{Z}_b$ это число $-1$):
    $$d_k + \overline{d}_k = \text{base} - 1 \quad \forall k.$$ -/
theorem digit_complement_annihilates (base : Nat) (hbase : base ≥ 2) :
    ∀ (digits : List Nat), (∀ d ∈ digits, d < base) →
      pointwiseDigitSum digits (digitComplementStream base digits) =
        List.replicate digits.length (base - 1)
  | [], _ => rfl
  | d :: ds, hall => by
      dsimp only [pointwiseDigitSum, digitComplementStream, List.map, List.zip, List.zipWith, List.length, List.replicate]
      have hd : d < base := hall d (List.Mem.head ds)
      have hsum : d + ((base - 1) - d) = base - 1 := by omega
      rw [hsum]
      congr 1
      exact digit_complement_annihilates base hbase ds (fun z hz => hall z (List.Mem.tail d hz))

/-- **Теорема 2 (Аннигиляция противоположных ветвей числовой прямой `signed_branch_annihilation`):**
    Для любого вектора подъёмов $A$ и параметров $(\alpha, \beta)$ левосторонний объект
    прямой ветви $\alpha n + \beta$ (знак $-P(A)$) и зеркальной ветви $\alpha n - \beta$ (знак $+P(A)$)
    в сумме дают тождественный ноль в кольце целых чисел $\mathbb{Z}$:
    $$-(P_{\alpha, \beta}(A) : \mathbb{Z}) + (P_{\alpha, \beta}(A) : \mathbb{Z}) = 0.$$ -/
theorem signed_branch_annihilation (alpha beta : Nat) (A : List Nat) :
    (-(invertedFractionNum alpha beta A : Int)) + (invertedFractionNum alpha beta A : Int) = 0 :=
  Int.add_left_neg (invertedFractionNum alpha beta A : Int)

private theorem add_sub_mod_eq_zero (x m : Nat) (hm : 0 < m) :
    (x + (m - x % m)) % m = 0 := by
  have hlt : x % m < m := Nat.mod_lt x hm
  have hdecomp : m * (x / m) + x % m = x := Nat.div_add_mod x m
  have heq : x + (m - x % m) = m * (x / m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, Nat.mul_mod_right]

private theorem add_mod_right_id (a b m : Nat) :
    (a + b % m) % m = (a + b) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Теорема 3 (Одновременная 2-адическая и 3-адическая пара противоходов `bi_adic_counter_pair_zero`):**
    Для любого состояния $x$ (с остатками $r_2 = x \bmod 2^D$ и $r_3 = x \bmod 3^M$)
    определяется пара противоходов $\overline{r}_2 = (2^D - r_2) \bmod 2^D$ и $\overline{r}_3 = (3^M - r_3) \bmod 3^M$,
    такая что сумма по обоим нормированиям обращается в ноль одновременно:
    $$(r_2 + \overline{r}_2) \equiv 0 \pmod{2^D} \quad \wedge \quad (r_3 + \overline{r}_3) \equiv 0 \pmod{3^M}.$$ -/
theorem bi_adic_counter_pair_zero (x D M : Nat) :
    let r2 := x % (2 ^ D)
    let r3 := x % (3 ^ M)
    let c2 := (2 ^ D - r2) % (2 ^ D)
    let c3 := (3 ^ M - r3) % (3 ^ M)
    (r2 + c2) % (2 ^ D) = 0 ∧ (r3 + c3) % (3 ^ M) = 0 := by
  dsimp only
  have hp2 : 0 < 2 ^ D := Nat.pow_pos (by decide)
  have hp3 : 0 < 3 ^ M := Nat.pow_pos (by decide)
  constructor
  · rw [Nat.add_mod]
    simp only [Nat.mod_mod]
    rw [← Nat.add_mod]
    exact add_sub_mod_eq_zero x (2 ^ D) hp2
  · rw [Nat.add_mod]
    simp only [Nat.mod_mod]
    rw [← Nat.add_mod]
    exact add_sub_mod_eq_zero x (3 ^ M) hp3

/-- Вычисляет числовое значение $b$-адического противохода на глубине `prec` в базе `base` -/
def computeMirrorCounterConstant (base prec : Nat) (nodes : List Nat) : Nat :=
  let digits := extractCanonicalDigits base prec (membranePartialSum base prec nodes)
  let compDigits := digitComplementStream base digits
  compDigits.foldl (fun acc d => acc * base + d) 0



/-- Расширенный алгоритм Евклида в целых числах `Int` для нахождения коэффициентов Безу $(u, v)$:
    $a \cdot u + b \cdot v = \gcd(a, b)$ -/
def extGcdInt : Nat → Nat → (Nat × Int × Int)
  | 0, b => (b, 0, 1)
  | a + 1, b =>
      have _ : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.zero_lt_succ a)
      let (g, x1, y1) := extGcdInt (b % (a + 1)) (a + 1)
      let q : Int := ↑(b / (a + 1))
      (g, y1 - q * x1, x1)
termination_by a => a

-- /-- Китайская склейка пары $(r_2 \bmod 2^D,\; r_3 \bmod 3^M)$ в единственное число $Z < 2^D \cdot 3^M$:
--     $Z \equiv r_2 \pmod{2^D}$ и $Z \equiv r_3 \pmod{3^M}$ -/
-- def crtCombine23 (D M r2 r3 : Nat) : Nat :=
--   let m2 := 2 ^ D
--   let m3 := 3 ^ M
--   let modAll := m2 * m3
--   let (_, u, _) := extGcdInt m2 m3
--   let uMod : Nat := Int.toNat ((u % (m3 : Int) + (m3 : Int)) % (m3 : Int))
--   let diffMod3 : Nat := ((r3 % m3) + m3 - (r2 % m3)) % m3
--   let k : Nat := (diffMod3 * uMod) % m3
--   ((r2 % m2) + m2 * k) % modAll

/-- Китайская склейка пары $(r_2 \bmod 2^D,\; r_3 \bmod 3^M)$ в единственное число $Z < 2^D \cdot 3^M$:
    $Z \equiv r_2 \pmod{2^D}$ и $Z \equiv r_3 \pmod{3^M}$ -/
def crtCombine23 (D M r2 r3 : Nat) : Nat :=
  let m2 := 2 ^ D
  let m3 := 3 ^ M
  let modAll := m2 * m3
  let r2' := r2 % m2
  let (_, u, _) := extGcdInt m2 m3
  let uMod : Nat := Int.toNat ((u % (m3 : Int) + (m3 : Int)) % (m3 : Int))
  let diffMod3 : Nat := ((r3 % m3) + m3 - (r2' % m3)) % m3
  let k : Nat := (diffMod3 * uMod) % m3
  (r2' + m2 * k) % modAll

/-- Строит **две независимые пары** `(X_2, A_2)` и `(X_3, A_3)` для числа `x`:
    * `(X_2, A_2)` живёт в 2-адической ветке (делится на $3^M$) и обнуляет 2-адический остаток;
    * `(X_3, A_3)` живёт в 3-адической ветке (делится на $2^D$) и обнуляет 3-адический остаток. -/
def splitIntoTwoAnnihilatingPairs (x D M : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let m2 := 2 ^ D
  let m3 := 3 ^ M
  let r2 := x % m2
  let r3 := x % m3
  let c2 := (m2 - r2) % m2
  let c3 := (m3 - r3) % m3
  let x2 := crtCombine23 D M r2 0
  let a2 := crtCombine23 D M c2 0
  let x3 := crtCombine23 D M 0 r3
  let a3 := crtCombine23 D M 0 c3
  ((x2, a2), (x3, a3))


/-- Форматирует число `val` в родной левосторонней нотации `...<tailDigits разрядов>` в системе `base ∈ {2, 3, 10}` -/
def formatLeftwardBase (base tailDigits val : Nat) : String :=
  let rec loop (rem cur : Nat) (acc : List Char) : List Char :=
    match rem with
    | 0 => acc
    | r + 1 =>
        let d := cur % base
        let ch := Char.ofNat ('0'.toNat + d)
        loop r (cur / base) (ch :: acc)
  let chars := loop tailDigits val []
  s!"...{String.ofList chars}"

---


/-- Тождество Безу для `extGcdInt`: $a \cdot u + b \cdot v = g$ -/
theorem extGcdInt_bezout : ∀ (a b : Nat),
    (a : Int) * (extGcdInt a b).2.1 + (b : Int) * (extGcdInt a b).2.2 = ((extGcdInt a b).1 : Int)
  | 0, b => by
      simp only [extGcdInt]
      omega
  | a + 1, b => by
      have hlt : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.zero_lt_succ a)
      have ih := extGcdInt_bezout (b % (a + 1)) (a + 1)
      rw [extGcdInt]
      dsimp only
      have hdiv : ((b % (a + 1) : Nat) : Int) = (b : Int) - ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) := by
        have hnat : (a + 1) * (b / (a + 1)) + b % (a + 1) = b := Nat.div_add_mod b (a + 1)
        have hsub_nat : b % (a + 1) = b - (a + 1) * (b / (a + 1)) := by omega
        have hle_nat : (a + 1) * (b / (a + 1)) ≤ b := Nat.mul_div_le b (a + 1)
        have hprod : (((a + 1) * (b / (a + 1)) : Nat) : Int) = ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) := by
          rw [Nat.mul_comm]; rfl
        rw [hsub_nat, Int.ofNat_sub hle_nat, hprod]
      rw [hdiv] at ih
      have halg : ((a + 1 : Nat) : Int) * ((extGcdInt (b % (a + 1)) (a + 1)).2.2 -
                  ((b / (a + 1) : Nat) : Int) * (extGcdInt (b % (a + 1)) (a + 1)).2.1) +
                  (b : Int) * (extGcdInt (b % (a + 1)) (a + 1)).2.1 =
                  ((b : Int) - ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) *
                  (extGcdInt (b % (a + 1)) (a + 1)).2.1 +
                  ((a + 1 : Nat) : Int) * (extGcdInt (b % (a + 1)) (a + 1)).2.2 := by
        rw [Int.mul_sub, Int.sub_mul]
        have hm : ((a + 1 : Nat) : Int) * (((b / (a + 1) : Nat) : Int) * (extGcdInt (b % (a + 1)) (a + 1)).2.1) =
                  ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) * (extGcdInt (b % (a + 1)) (a + 1)).2.1 := by
          rw [← Int.mul_assoc, Int.mul_comm ((a + 1 : Nat) : Int)]
        rw [hm]
        omega
      rw [halg]
      exact ih
termination_by a => a


/-- Первая компонента `extGcdInt a b` равна `Nat.gcd a b` -/
theorem extGcdInt_fst_eq_gcd : ∀ (a b : Nat),
    (extGcdInt a b).1 = Nat.gcd a b
  | 0, b => by simp [extGcdInt]
  | a + 1, b => by
      have hlt : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.zero_lt_succ a)
      rw [extGcdInt]
      dsimp only
      have ih := extGcdInt_fst_eq_gcd (b % (a + 1)) (a + 1)
      rw [Nat.gcd_rec]
      exact ih
termination_by a => a

/-- Взаимная простота любых степеней двойки и тройки: $\gcd(2^D, 3^M) = 1$ -/
theorem coprime_pow2_pow3 (D M : Nat) : Nat.Coprime (2 ^ D) (3 ^ M) := by
  have h23 : Nat.Coprime 2 3 := by decide
  exact Nat.Coprime.pow D M h23



/-- **Теорема 4 (Спецификация Китайской склейки `crtCombine23_spec`):** -/
theorem crtCombine23_spec (D M r2 r3 : Nat) :
    let Z := crtCombine23 D M r2 r3
    Z < (2 ^ D) * (3 ^ M) ∧ Z % (2 ^ D) = r2 % (2 ^ D) ∧ Z % (3 ^ M) = r3 % (3 ^ M) := by
  dsimp only [crtCombine23]
  have hp2 : 0 < 2 ^ D := Nat.pow_pos (by decide)
  have hp3 : 0 < 3 ^ M := Nat.pow_pos (by decide)
  have hpAll : 0 < (2 ^ D) * (3 ^ M) := Nat.mul_pos hp2 hp3
  refine ⟨Nat.mod_lt _ hpAll, ?_, ?_⟩
  · rw [Nat.mod_mul_right_mod]
    rw [Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_mod]
  · rw [Nat.mod_mul_left_mod]
    have hbez := extGcdInt_bezout (2 ^ D) (3 ^ M)
    have hgcd := extGcdInt_fst_eq_gcd (2 ^ D) (3 ^ M)
    have hcop : Nat.gcd (2 ^ D) (3 ^ M) = 1 := coprime_pow2_pow3 D M
    rw [hgcd, hcop] at hbez
    have huMod_spec : ((2 ^ D) * Int.toNat (((extGcdInt (2 ^ D) (3 ^ M)).2.1 % ((3 ^ M : Nat) : Int) +
                       ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int))) % (3 ^ M) = 1 % (3 ^ M) := by
      have hm3_pos : (0 : Int) < ((3 ^ M : Nat) : Int) := Int.ofNat_lt.mpr hp3
      have hnonneg : (0 : Int) ≤ ((extGcdInt (2 ^ D) (3 ^ M)).2.1 % ((3 ^ M : Nat) : Int) +
                     ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int) :=
        Int.emod_nonneg _ (Int.ne_of_gt hm3_pos)
      have hcast : ((Int.toNat (((extGcdInt (2 ^ D) (3 ^ M)).2.1 % ((3 ^ M : Nat) : Int) +
                   ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int)) : Nat) : Int) =
                   ((extGcdInt (2 ^ D) (3 ^ M)).2.1 % ((3 ^ M : Nat) : Int) +
                   ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int) :=
        Int.toNat_of_nonneg hnonneg
      apply Int.ofNat.inj
      change (((2 ^ D : Nat) : Int) * ((Int.toNat (((extGcdInt (2 ^ D) (3 ^ M)).2.1 % ((3 ^ M : Nat) : Int) +
              ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int)) : Nat) : Int)) % ((3 ^ M : Nat) : Int) =
             ((1 : Nat) : Int) % ((3 ^ M : Nat) : Int)
      rw [hcast]
      have hmod_u : ((2 ^ D : Nat) : Int) * (((extGcdInt (2 ^ D) (3 ^ M)).2.1 % ((3 ^ M : Nat) : Int) +
                    ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int) =
                    (((2 ^ D : Nat) : Int) * (extGcdInt (2 ^ D) (3 ^ M)).2.1) % ((3 ^ M : Nat) : Int) := by
        rw [Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod, ← Int.mul_emod]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [hmod_u]
      have h1 : ((2 ^ D : Nat) : Int) * (extGcdInt (2 ^ D) (3 ^ M)).2.1 =
                ((1 : Nat) : Int) - ((3 ^ M : Nat) : Int) * (extGcdInt (2 ^ D) (3 ^ M)).2.2 := by omega
      rw [h1, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
    have hk_prod : ((2 ^ D) * ((((r3 % (3 ^ M)) + (3 ^ M) - ((r2 % (2 ^ D)) % (3 ^ M))) % (3 ^ M) *
                    Int.toNat (((extGcdInt (2 ^ D) (3 ^ M)).2.1 % ((3 ^ M : Nat) : Int) +
                    ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int))) % (3 ^ M))) % (3 ^ M) =
                   ((r3 % (3 ^ M)) + (3 ^ M) - ((r2 % (2 ^ D)) % (3 ^ M))) % (3 ^ M) := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : (2 ^ D) * (((r3 % (3 ^ M)) + (3 ^ M) - ((r2 % (2 ^ D)) % (3 ^ M))) % (3 ^ M) *
                    Int.toNat (((extGcdInt (2 ^ D) (3 ^ M)).2.1 % ((3 ^ M : Nat) : Int) +
                    ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int))) =
                    (((r3 % (3 ^ M)) + (3 ^ M) - ((r2 % (2 ^ D)) % (3 ^ M))) % (3 ^ M)) *
                    ((2 ^ D) * Int.toNat (((extGcdInt (2 ^ D) (3 ^ M)).2.1 % ((3 ^ M : Nat) : Int) +
                    ((3 ^ M : Nat) : Int)) % ((3 ^ M : Nat) : Int))) := by
        rw [Nat.mul_left_comm]
      rw [hassoc, Nat.mul_mod, huMod_spec, ← Nat.mul_mod, Nat.mul_one, Nat.mod_mod]
    rw [Nat.add_mod, hk_prod]
    have hr2_lt3 : (r2 % (2 ^ D)) % (3 ^ M) < 3 ^ M := Nat.mod_lt _ hp3
    have hr3_lt3 : r3 % (3 ^ M) < 3 ^ M := Nat.mod_lt r3 hp3
    have hsum_eq : (r2 % (2 ^ D)) % (3 ^ M) + ((r3 % (3 ^ M)) + (3 ^ M) - ((r2 % (2 ^ D)) % (3 ^ M))) =
                   (r3 % (3 ^ M)) + (3 ^ M) := by
      omega
    rw [add_mod_right_id, hsum_eq, Nat.add_mod_right, Nat.mod_mod]


/-- **Теорема 5 (Ортогональность и аннигиляция двух пар `two_pairs_orthogonality_and_annihilation`):** -/
theorem two_pairs_orthogonality_and_annihilation (x D M : Nat) :
    let ((x2, a2), (x3, a3)) := splitIntoTwoAnnihilatingPairs x D M
    let modAll := (2 ^ D) * (3 ^ M)
    (x2 % (3 ^ M) = 0 ∧ a2 % (3 ^ M) = 0) ∧
    (x3 % (2 ^ D) = 0 ∧ a3 % (2 ^ D) = 0) ∧
    (x2 + a2) % modAll = 0 ∧
    (x3 + a3) % modAll = 0 ∧
    (x + a2 + a3) % modAll = 0 := by
  dsimp only [splitIntoTwoAnnihilatingPairs]
  have hp2 : 0 < 2 ^ D := Nat.pow_pos (by decide)
  have hp3 : 0 < 3 ^ M := Nat.pow_pos (by decide)
  have hcop : Nat.Coprime (2 ^ D) (3 ^ M) := coprime_pow2_pow3 D M
  have hx2 := crtCombine23_spec D M (x % (2 ^ D)) 0
  have ha2 := crtCombine23_spec D M ((2 ^ D - x % (2 ^ D)) % (2 ^ D)) 0
  have hx3 := crtCombine23_spec D M 0 (x % (3 ^ M))
  have ha3 := crtCombine23_spec D M 0 ((3 ^ M - x % (3 ^ M)) % (3 ^ M))
  dsimp only at hx2 ha2 hx3 ha3
  rw [Nat.zero_mod] at hx2 ha2 hx3 ha3
  have hbi := bi_adic_counter_pair_zero x D M
  dsimp only at hbi
  have hcrt_zero : ∀ z : Nat, z % (2 ^ D) = 0 → z % (3 ^ M) = 0 → z % ((2 ^ D) * (3 ^ M)) = 0 := by
    intro z hz2 hz3
    have hd2 : (2 ^ D) ∣ z := Nat.dvd_of_mod_eq_zero hz2
    have hd3 : (3 ^ M) ∣ z := Nat.dvd_of_mod_eq_zero hz3
    have hdAll : ((2 ^ D) * (3 ^ M)) ∣ z := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd2 hd3
    exact Nat.mod_eq_zero_of_dvd hdAll
  refine ⟨⟨hx2.2.2, ha2.2.2⟩, ⟨hx3.2.1, ha3.2.1⟩, ?_, ?_, ?_⟩
  · apply hcrt_zero
    · rw [Nat.add_mod, hx2.2.1, ha2.2.1, ← Nat.add_mod]
      exact hbi.1
    · rw [Nat.add_mod, hx2.2.2, ha2.2.2]
      simp
  · apply hcrt_zero
    · rw [Nat.add_mod, hx3.2.1, ha3.2.1]
      simp
    · rw [Nat.add_mod, hx3.2.2, ha3.2.2, ← Nat.add_mod]
      exact hbi.2
  · apply hcrt_zero
    · rw [Nat.add_mod, Nat.add_mod x, ha2.2.1, ha3.2.1, Nat.add_zero, Nat.mod_mod]
      have hbi1 := hbi.1
      rw [Nat.add_mod] at hbi1
      simp only [Nat.mod_mod] at hbi1 ⊢
      exact hbi1
    · rw [Nat.add_mod, Nat.add_mod x, ha2.2.2, Nat.add_zero, Nat.mod_mod, ha3.2.2]
      have hbi2 := hbi.2
      rw [Nat.add_mod] at hbi2
      simp only [Nat.mod_mod] at hbi2 ⊢
      exact hbi2




/-- Печатает полный визуальный разбор числа `x` как пары `(X_2, X_3)` и его аннигилятора `(A_2, A_3)`
    в родных двоичной (`base 2`) и троичной (`base 3`) системах счисления -/
def printBiAdicAnatomy (label : String) (x D M : Nat) : IO Unit := do
  let modAll := (2 ^ D) * (3 ^ M)
  let ((x2, a2), (x3, a3)) := splitIntoTwoAnnihilatingPairs x D M
  IO.println s!"\n  ┌── [{label}] (горизонт D={D} бит, M={M} тритов, mod={modAll}) ──"
  IO.println s!"  │  1) Число как пара (X_2, X_3):"
  IO.println s!"  │     • X_2 (2-адич. ветка) : {formatLeftwardBase 2 D x2}_2   │ в 3-адике: {formatLeftwardBase 3 M x2}_3"
  IO.println s!"  │     • X_3 (3-адич. ветка) : {formatLeftwardBase 2 D x3}_2   │ в 3-адике: {formatLeftwardBase 3 M x3}_3"
  IO.println s!"  │  2) Аннигилятор как пара (A_2, A_3):"
  IO.println s!"  │     • A_2 (гасит X_2)     : {formatLeftwardBase 2 D a2}_2   │ в 3-адике: {formatLeftwardBase 3 M a2}_3"
  IO.println s!"  │     • A_3 (гасит X_3)     : {formatLeftwardBase 2 D a3}_2   │ в 3-адике: {formatLeftwardBase 3 M a3}_3"
  IO.println s!"  │  3) Итог сложения (X_2+A_2) и (X_3+A_3) mod {modAll}:"
  IO.println s!"  │     • X_2 + A_2 = {(x2 + a2) % modAll}  │  X_3 + A_3 = {(x3 + a3) % modAll}  │  X + A_2 + A_3 = {(x + a2 + a3) % modAll}"
  IO.println s!"  └────────────────────────────────────────────────────────────────────────────"


/-- Контрольный прогон модуля `s00__MembraneClaim.f115t__AnnihilatingConstants` -/
def run : IO Unit := do
  -- IO.println "════════════════════════════════════════════════════════════════════════════"
  -- IO.println " MEMBRANE CLAIM ANNIHILATION: КОНСТАНТЫ-ПРОТИВОХОДЫ И ВЫРОЖДЕНИЕ "
  -- IO.println "════════════════════════════════════════════════════════════════════════════"
  -- let prec := 36
  -- let ray0 := generateLiveOddRay 50 0
  -- let digs0 := (extractCanonicalDigits 10 (prec + 6) (membranePartialSum 10 (prec + 6) ray0)).take (prec + 1)
  -- let comp0 := digitComplementStream 10 digs0
  -- let sum0 := pointwiseDigitSum digs0 comp0
  -- IO.println s!"  • Исходная κ_0 (влево)      : {renderLeftward digs0}"
  -- IO.println s!"  • Противоход κ̄_0 (вправо)    : {renderRightward comp0}"
  -- IO.println s!"  • Исходная κ_0 (вправо)      : {renderRightward digs0}"
  -- IO.println s!"  • Противоход κ̄_0 (влево)    : {renderLeftward comp0}"
  -- IO.println s!"  • Поразрядная сумма κ_0 + κ̄_0: {renderLeftward sum0} (= -1 в 10-адике)"
  -- -- Проверяем двухадический противоход для усечённой дроби A = [4, 3, 4] (P = 185, 3^3 = 27)
  -- let pVal := invertedFractionNum 3 1 [4, 3, 4]
  -- let c2 := (256 - (pVal % 256)) % 256
  -- let c3 := (27 - (pVal % 27)) % 27
  -- IO.println s!"  • Для P([4,3,4]) = {pVal}: 2-адический противоход (mod 256) = {c2}, 3-адический (mod 27) = {c3}"
  -- IO.println "  • Теоремы digit_complement_annihilates и bi_adic_counter_pair_zero: ВЕРИФИЦИРОВАНЫ"

  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM ANNIHILATION: 2-АДИЧЕСКАЯ И 3-АДИЧЕСКАЯ АНАТОМИЯ ПАР"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let prec := 36
  let ray0 := generateLiveOddRay 50 0
  let ray1 := generateLiveOddRay 50 1
  let digs0 := (extractCanonicalDigits 10 (prec + 6) (membranePartialSum 10 (prec + 6) ray0)).take (prec + 1)
  let comp0 := digitComplementStream 10 digs0
  let sum0 := pointwiseDigitSum digs0 comp0
  IO.println s!"  • Исходная κ_0 (влево)      : {renderLeftward digs0}"
  IO.println s!"  • Противоход κ̄_0 (влево)    : {renderLeftward comp0}"
  IO.println s!"  • Поразрядная сумма κ_0 + κ̄_0: {renderLeftward sum0} (= -1 в 10-адике)"

  -- Визуализация расщепления на пары (X_2, X_3) и аннигиляторы (A_2, A_3) в base 2 и base 3:
  let pVal := invertedFractionNum 3 1 [4, 3, 4]
  printBiAdicAnatomy "1. Усечённая дробь P([4,3,4]) = 185" pVal 12 8

  let left0 := leftInfinitePartialSum 10 ray0
  let left1 := leftInfinitePartialSum 10 ray1
  printBiAdicAnatomy "2. Эталонная константа κ_0 (3n+1, branch=0)" left0 16 10
  printBiAdicAnatomy "3. Эталонная константа κ_1 (3n+1, branch=1)" left1 16 10

  -- Ещё две родственные константы из других систем (5n+1 и 3n+5)
  let ray_b2 := generateLiveOddRay 50 2
  let ray_b3 := generateLiveOddRay 50 3
  printBiAdicAnatomy "4. Эталонная константа κ_2 (3n+1, branch=2)" (leftInfinitePartialSum 10 ray_b2) 16 10
  printBiAdicAnatomy "5. Эталонная константа κ_3 (3n+1, branch=3)" (leftInfinitePartialSum 10 ray_b3) 16 10

  printBiAdicAnatomy "4. Родственная константа системы [5n + 1]" (leftInfinitePartialSum 10 ray_b2) 16 10
  printBiAdicAnatomy "5. Родственная константа системы [3n + 5]" (leftInfinitePartialSum 10 ray_b3) 16 10


end CollatzRemake.s00__MembraneClaim.f115t__AnnihilatingConstants
