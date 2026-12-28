import CollatzRemake.p16__Graph13_TileMorphisms.f066t__BridgeMorphism
import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems


/-!
# Индуктивное выметание классов вычетов сжимающими мостами (`p16__Graph13_TileMorphisms.f067t__ContractionInduction`)

Связывает алгебру морфизмов мостов $\Phi_U$ с сильной индукцией по $\mathbb{N}_{\text{odd}}$
для доказательства принадлежности образу нормального языка $\mathcal{L}_{\text{norm}}$:
* `InNormalImage N`: предикат существования нормального слова $W \in \mathcal{L}_{\text{norm}}$
  с `resolveWordToNat W = some N`.
* `isNormalWord_append_nonK1`: **Лемма безопасной склейки** — приписывание любой из трёх
  букв `{.blue, .red, .black0}` справа к произвольному нормальному слову $W'$
  всегда сохраняет нормальность `isNormalWord (W' ++ [op]) = true`.
* `tile_contraction_step`: **Теорема индуктивного перехода через мост** —
  если $N' \in \text{InNormalImage}$, $N' < N$ и мост $U$ без входного `.black1`
  переводит $N'$ в $N$, то $N \in \text{InNormalImage}$.
* `mod8_eq1_inductive_step`: **Конструктивное закрытие прогрессии $N \equiv 1 \pmod 8$** —
  для любого $m \ge 1$ число $N = 8m + 1$ сводится к меньшему нечётному $N' = 6m + 1$
  через 1-шаговый нормальный мост `[.red]`.
-/

namespace CollatzRemake.p16__Graph13_TileMorphisms

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p08__Graph5_NormalWords
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-- Число $N$ лежит в образе канонического языка $\mathcal{L}_{\text{norm}}$ -/
def InNormalImage (N : Nat) : Prop :=
  ∃ W : List FreeOp, isNormalWord W = true ∧ resolveWordToNat W = some N

/-- База индукции: корень $N = 1$ покрыт пустым словом `[]` -/
theorem inNormalImage_one : InNormalImage 1 :=
  ⟨[], rfl, by decide⟩

/-- **Лемма безопасной склейки (`isNormalWord_append_nonK1`):**
    Поскольку единственная запрещённая смежная пара в $\mathcal{L}_{\text{norm}}$ — это `[.blue, .black1]`,
    приписывание любой буквы `op ≠ .black1` в конец нормального слова всегда сохраняет его нормальность. -/
theorem isNormalWord_append_nonK1 : ∀ (W : List FreeOp) (op : FreeOp),
    op ≠ .black1 →
    isNormalWord W = true →
    isNormalWord (W ++ [op]) = true
  | [], op, hne, _ => by
      cases op <;> simp [isNormalWord] at hne ⊢
  | [x], op, hne, hW => by
      cases x <;> cases op <;> simp [isNormalWord] at hne hW ⊢
  | x :: y :: rest, op, hne, hW => by
      have ih_y := isNormalWord_append_nonK1 (y :: rest) op hne
      cases x <;> cases y <;> simp only [isNormalWord] at hW ⊢ <;> first | cases hW | exact ih_y hW




/-- **Теорема индуктивного перехода через однобуквенный безопасный мост (`single_nonK1_bridge_step`):**
    Если $N'$ уже лежит в образе $\mathcal{L}_{\text{norm}}$, а шаг по букве `op ≠ .black1`
    переводит $N'$ в $N$, то $N$ также лежит в образе $\mathcal{L}_{\text{norm}}$. -/
theorem single_nonK1_bridge_step (N' N : Nat) (op : FreeOp)
    (hne : op ≠ .black1)
    (hprev : InNormalImage N')
    (hstep : evalBridgeStep N' [op] = some N) :
    InNormalImage N := by
  obtain ⟨W', hnorm, hres⟩ := hprev
  refine ⟨W' ++ [op], isNormalWord_append_nonK1 W' op hne hnorm, ?_⟩
  exact resolveWordToNat_append_bridge [op] W' N' N hres hstep

/-- **Теорема закрытия прогрессии $N \equiv 1 \pmod 8$ (`mod8_eq1_inductive_step`):**
    Для любого $m \ge 1$, если все нечётные числа, меньшие $8m + 1$, уже лежат в $\mathcal{L}_{\text{norm}}$,
    то $N = 8m + 1$ также лежит в $\mathcal{L}_{\text{norm}}$ (через мост `[.red]` из $N' = 6m + 1$). -/
theorem mod8_eq1_inductive_step (m : Nat) (hm : m ≥ 1)
    (ih : ∀ k : Nat, k % 2 = 1 → k < 8 * m + 1 → InNormalImage k) :
    InNormalImage (8 * m + 1) := by
  have hodd : (6 * m + 1) % 2 = 1 := by omega
  have hlt : 6 * m + 1 < 8 * m + 1 := by omega
  have hprev : InNormalImage (6 * m + 1) := ih (6 * m + 1) hodd hlt
  apply single_nonK1_bridge_step (6 * m + 1) (8 * m + 1) .red (by decide) hprev
  simp only [evalBridgeStep]
  have hmod3 : ((6 * m + 1) % 3 == 1) = true := by
    apply beq_iff_eq.mpr
    omega
  rw [hmod3]
  simp only [↓reduceIte]
  congr 1
  omega

/-- **Теорема закрытия прогрессии $N \equiv 13 \pmod{16}$ (`mod16_eq13_inductive_step`):**
  Для любого $m \ge 0$, если все нечётные числа, меньшие $16m + 13$, уже лежат в $\mathcal{L}_{\text{norm}}$,
  то $N = 16m + 13$ также лежит в $\mathcal{L}_{\text{norm}}$ (через мост `[.black0]` из $N' = 6m + 5$). -/
theorem mod16_eq13_inductive_step (m : Nat)
    (ih : ∀ k : Nat, k % 2 = 1 → k < 16 * m + 13 → InNormalImage k) :
    InNormalImage (16 * m + 13) := by
  have hodd : (6 * m + 5) % 2 = 1 := by omega
  have hlt : 6 * m + 5 < 16 * m + 13 := by omega
  have hprev : InNormalImage (6 * m + 5) := ih (6 * m + 5) hodd hlt
  apply single_nonK1_bridge_step (6 * m + 5) (16 * m + 13) .black0 (by decide) hprev
  simp only [evalBridgeStep]
  have hmod3 : ((6 * m + 5) % 3 == 2) = true := by
    apply beq_iff_eq.mpr
    omega
  rw [hmod3]
  simp only [↓reduceIte]
  congr 1
  omega


  /-- **Обобщённая теорема многошагового безопасного моста (`safe_bridge_inductive_step`):**
    Если каждая буква моста $U$ отлична от `.black1`, число $N'$ уже лежит в образе $\mathcal{L}_{\text{norm}}$,
    и `evalBridgeStep N' U = some N`, то $N$ также лежит в образе $\mathcal{L}_{\text{norm}}$. -/
theorem safe_bridge_inductive_step : ∀ (U : List FreeOp) (N' N : Nat),
    (∀ op ∈ U, op ≠ .black1) →
    InNormalImage N' →
    evalBridgeStep N' U = some N →
    InNormalImage N
  | [], N', N, _, hprev, hstep => by
      simp only [evalBridgeStep] at hstep
      cases hstep
      exact hprev
  | op :: rest, N', N, hsafe, hprev, hstep => by
      have hop : op ≠ .black1 := hsafe op (List.mem_cons_self)
      have hrest : ∀ x ∈ rest, x ≠ .black1 := fun x hx => hsafe x (List.mem_cons_of_mem _ hx)
      cases op with
      | black1 => exact absurd rfl hop
      | blue =>
          simp only [evalBridgeStep] at hstep
          split at hstep
          · next hmod =>
              have hm : N' % 3 = 2 := beq_iff_eq.mp hmod
              have h1 : InNormalImage ((2 * N' - 1) / 3) := by
                apply single_nonK1_bridge_step N' _ .blue hop hprev
                simp [evalBridgeStep, hmod]
              exact safe_bridge_inductive_step rest ((2 * N' - 1) / 3) N hrest h1 hstep
          · cases hstep
      | red =>
          simp only [evalBridgeStep] at hstep
          split at hstep
          · next hmod =>
              have hm : N' % 3 = 1 := beq_iff_eq.mp hmod
              have h1 : InNormalImage ((4 * N' - 1) / 3) := by
                apply single_nonK1_bridge_step N' _ .red hop hprev
                simp [evalBridgeStep, hmod]
              exact safe_bridge_inductive_step rest ((4 * N' - 1) / 3) N hrest h1 hstep
          · cases hstep
      | black0 =>
          simp only [evalBridgeStep] at hstep
          split at hstep
          · next hmod =>
              have hm : N' % 3 = 2 := beq_iff_eq.mp hmod
              have h1 : InNormalImage ((8 * N' - 1) / 3) := by
                apply single_nonK1_bridge_step N' _ .black0 hop hprev
                simp [evalBridgeStep, hmod]
              exact safe_bridge_inductive_step rest ((8 * N' - 1) / 3) N hrest h1 hstep
          · cases hstep

/-- **Теорема закрытия прогрессии $N \equiv 19 \pmod{32}$ (`mod32_eq19_inductive_step`):**
    Для любого $k \ge 0$, если все нечётные числа, меньшие $32k + 19$, уже лежат в $\mathcal{L}_{\text{norm}}$,
    то $N = 32k + 19$ также лежит в $\mathcal{L}_{\text{norm}}$ (через 2-шаговый безопасный мост `[.black0, .blue]`
    из $N' = 18k + 11$). -/
theorem mod32_eq19_inductive_step (k : Nat)
    (ih : ∀ m : Nat, m % 2 = 1 → m < 32 * k + 19 → InNormalImage m) :
    InNormalImage (32 * k + 19) := by
  have hodd : (18 * k + 11) % 2 = 1 := by omega
  have hlt : 18 * k + 11 < 32 * k + 19 := by omega
  have hprev : InNormalImage (18 * k + 11) := ih (18 * k + 11) hodd hlt
  apply safe_bridge_inductive_step [.black0, .blue] (18 * k + 11) (32 * k + 19)
  · intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;> decide
  · exact hprev
  · simp only [evalBridgeStep]
    have hm1 : ((18 * k + 11) % 3 == 2) = true := beq_iff_eq.mpr (by omega)
    rw [hm1]
    simp only [↓reduceIte]
    have hmid : (8 * (18 * k + 11) - 1) / 3 = 48 * k + 29 := by omega
    rw [hmid]
    have hm2 : ((48 * k + 29) % 3 == 2) = true := beq_iff_eq.mpr (by omega)
    rw [hm2]
    simp only [↓reduceIte]
    congr 1
    omega


/-- Вспомогательная лемма о расщеплении непустого слова по последнему элементу -/
private theorem exists_snoc (W : List FreeOp) (hne : W ≠ []) :
    ∃ (P : List FreeOp) (last : FreeOp), W = P ++ [last] := by
  induction W with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil => exact ⟨[], x, rfl⟩
      | cons y ys =>
          obtain ⟨P, last, hP⟩ := ih (by simp)
          exact ⟨x :: P, last, by simp [hP]⟩

/-- Вспомогательная лемма: префикс нормального слова нормален -/
private theorem isNormalWord_prefix : ∀ (P : List FreeOp) (last : FreeOp),
    isNormalWord (P ++ [last]) = true →
    isNormalWord P = true
  | [], _, _ => rfl
  | [x], last, h => by
      cases x <;> cases last <;> simp [isNormalWord] at h ⊢
  | x :: y :: rest, last, h => by
      have ih := isNormalWord_prefix (y :: rest) last
      cases x <;> cases y <;> simp only [isNormalWord] at h ⊢ <;> first | cases h | exact ih h


private theorem isNormalWord_append_K1_of_ne_blue : ∀ (P : List FreeOp) (last : FreeOp),
    last ≠ .blue →
    isNormalWord (P ++ [last]) = true →
    isNormalWord ((P ++ [last]) ++ [.black1]) = true
  | [], last, hne, h => by
      cases last <;> simp [isNormalWord] at hne h ⊢
  | [x], last, hne, h => by
      cases x <;> cases last <;> simp [isNormalWord] at hne h ⊢
  | x :: y :: rest, last, hne, h => by
      have ih := isNormalWord_append_K1_of_ne_blue (y :: rest) last hne
      cases x <;> cases y <;> simp only [List.cons_append, isNormalWord] at h ⊢ <;> first | cases h | exact ih h

private theorem resolveWordToNat_blue_to_black0 (P : List FreeOp) (N' : Nat)
    (hB : resolveWordToNat (P ++ [.blue]) = some N') :
    resolveWordToNat (P ++ [.black0]) = some (4 * N' + 1) := by
  simp only [resolveWordToNat] at hB ⊢
  split at hB
  · next cB =>
      split at hB
      · next hoddB =>
          cases hB
          have hposB : (evalWordOnRoot (P ++ [.blue])).rawNum > 0 :=
            of_decide_eq_true ((Bool.and_eq_true _ _).mp cB).1
          have hdivB : (evalWordOnRoot (P ++ [.blue])).rawNum %
              ((3 ^ (evalWordOnRoot (P ++ [.blue])).depth : Nat) : Int) = 0 :=
            beq_iff_eq.mp ((Bool.and_eq_true _ _).mp cB).2
          have hrel :
              (evalWordOnRoot (P ++ [.black0])).rawNum =
                4 * (evalWordOnRoot (P ++ [.blue])).rawNum +
                ((3 ^ (evalWordOnRoot (P ++ [.blue])).depth : Nat) : Int) ∧
              (evalWordOnRoot (P ++ [.black0])).depth =
                (evalWordOnRoot (P ++ [.blue])).depth := by
            simp [evalWordOnRoot, compileLWord, List.foldl_append]; omega
          have hposK : (evalWordOnRoot (P ++ [.black0])).rawNum > 0 := by
            have hp3 : ((3 ^ (evalWordOnRoot (P ++ [.blue])).depth : Nat) : Int) > 0 := by
              have : (3 ^ (evalWordOnRoot (P ++ [.blue])).depth : Nat) > 0 := Nat.pow_pos (by decide)
              omega
            omega
          have hdivK : (evalWordOnRoot (P ++ [.black0])).rawNum %
              ((3 ^ (evalWordOnRoot (P ++ [.black0])).depth : Nat) : Int) = 0 := by
            rw [hrel.1, hrel.2]
            obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdivB
            apply Int.emod_eq_zero_of_dvd
            refine ⟨4 * q + 1, ?_⟩
            rw [hq, Int.mul_add, Int.mul_one, Int.mul_left_comm  4 _ q]
          have hcK : (decide ((evalWordOnRoot (P ++ [.black0])).rawNum > 0) &&
              (evalWordOnRoot (P ++ [.black0])).rawNum %
              ((3 ^ (evalWordOnRoot (P ++ [.black0])).depth : Nat) : Int) == 0) = true := by
            simp only [hposK, hdivK, decide_true, beq_self_eq_true, Bool.and_self]
          have hqK : ((evalWordOnRoot (P ++ [.black0])).rawNum /
              ((3 ^ (evalWordOnRoot (P ++ [.black0])).depth : Nat) : Int)).toNat =
              4 * ((evalWordOnRoot (P ++ [.blue])).rawNum /
              ((3 ^ (evalWordOnRoot (P ++ [.blue])).depth : Nat) : Int)).toNat + 1 := by
            obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdivB
            have hp3 : ((3 ^ (evalWordOnRoot (P ++ [.blue])).depth : Nat) : Int) > 0 := by
              have : (3 ^ (evalWordOnRoot (P ++ [.blue])).depth : Nat) > 0 := Nat.pow_pos (by decide)
              omega
            have hq_nn : q ≥ 0 := by
              rw [hq] at hposB; exact Int.nonneg_of_mul_nonneg_right (by omega) hp3
            have hrawK : (evalWordOnRoot (P ++ [.black0])).rawNum =
                ((3 ^ (evalWordOnRoot (P ++ [.blue])).depth : Nat) : Int) * (4 * q + 1) := by
              rw [hrel.1, hq, Int.mul_add, Int.mul_one, Int.mul_left_comm  4 _ q]
            rw [hrel.2, hrawK, hq, Int.mul_ediv_cancel_left _ (by omega),
                Int.mul_ediv_cancel_left _ (by omega)]
            omega
          have hoddK : (((evalWordOnRoot (P ++ [.black0])).rawNum /
              ((3 ^ (evalWordOnRoot (P ++ [.black0])).depth : Nat) : Int)).toNat % 2 == 1) = true := by
            rw [hqK]; apply beq_iff_eq.mpr; omega
          simp only [hcK, ↓reduceIte]
          rw [hoddK]
          simp only [↓reduceIte, hqK]
      · cases hB
  · cases hB

section NormalClosure

attribute [local irreducible] resolveWordToNat

/-- **Теорема замкнутости образа относительно шага $K_1$ (`inNormalImage_four_mul_add_one`):**
    Для любого $N' \in \text{InNormalImage}$ число $4N' + 1$ также лежит в $\text{InNormalImage}$:
    * если слово $W'$ не оканчивается на `.blue`, приписываем `.black1` напрямую;
    * если $W' = P \mathbin{++} [.blue]$, заменяем хвост `[.blue, .black1]` на эквивалентный нормальный шаг `[.black0]`. -/
theorem inNormalImage_four_mul_add_one (N' : Nat) (hprev : InNormalImage N') :
    InNormalImage (4 * N' + 1) := by
  obtain ⟨W', hnorm, hres⟩ := hprev
  cases W' with
  | nil =>
      have h1 : N' = 1 := by
        have : resolveWordToNat [] = some 1 := by unfold resolveWordToNat; decide
        rw [this] at hres; cases hres; rfl
      subst h1
      exact ⟨[.black1], rfl, by unfold resolveWordToNat; decide⟩
  | cons a as =>
      obtain ⟨P, last, hW⟩ := exists_snoc (a :: as) (by simp)
      rw [hW] at hnorm hres
      cases last with
      | blue =>
          have hP_norm : isNormalWord P = true := isNormalWord_prefix P .blue hnorm
          have hP_k0_norm : isNormalWord (P ++ [.black0]) = true :=
            isNormalWord_append_nonK1 P .black0 (by decide) hP_norm
          exact ⟨P ++ [.black0], hP_k0_norm, resolveWordToNat_blue_to_black0 P N' hres⟩
      | red =>
          refine ⟨(P ++ [.red]) ++ [.black1],
            isNormalWord_append_K1_of_ne_blue P .red (by decide) hnorm, ?_⟩
          exact resolveWordToNat_append_K1 (P ++ [.red]) N' hres
      | black0 =>
          refine ⟨(P ++ [.black0]) ++ [.black1],
            isNormalWord_append_K1_of_ne_blue P .black0 (by decide) hnorm, ?_⟩
          exact resolveWordToNat_append_K1 (P ++ [.black0]) N' hres
      | black1 =>
          refine ⟨(P ++ [.black1]) ++ [.black1],
            isNormalWord_append_K1_of_ne_blue P .black1 (by decide) hnorm, ?_⟩
          exact resolveWordToNat_append_K1 (P ++ [.black1]) N' hres

end NormalClosure



/-- **Теорема закрытия прогрессии $N \equiv 17 \pmod{32}$ (`mod32_eq17_inductive_step`):**
    Для любого $k \ge 0$, если все нечётные числа, меньшие $32k + 17$, уже лежат в $\mathcal{L}_{\text{norm}}$,
    то $N = 32k + 17$ также лежит в $\mathcal{L}_{\text{norm}}$ (через нормализованный мост `K1 · R`
    из $N' = 6k + 3$). -/
theorem mod32_eq17_inductive_step (k : Nat)
    (ih : ∀ m : Nat, m % 2 = 1 → m < 32 * k + 17 → InNormalImage m) :
    InNormalImage (32 * k + 17) := by
  have hodd : (6 * k + 3) % 2 = 1 := by omega
  have hlt : 6 * k + 3 < 32 * k + 17 := by omega
  have hprev : InNormalImage (6 * k + 3) := ih (6 * k + 3) hodd hlt
  have hmid : InNormalImage (24 * k + 13) := by
    have h4 := inNormalImage_four_mul_add_one (6 * k + 3) hprev
    have heq : 4 * (6 * k + 3) + 1 = 24 * k + 13 := by omega
    rwa [heq] at h4
  apply single_nonK1_bridge_step (24 * k + 13) (32 * k + 17) .red (by decide) hmid
  simp only [evalBridgeStep]
  have hm : ((24 * k + 13) % 3 == 1) = true := beq_iff_eq.mpr (by omega)
  rw [hm]
  simp only [↓reduceIte]
  congr 1
  omega

/-- **Теорема закрытия прогрессии $N \equiv 13 \pmod{64}$ (`mod64_eq13_inductive_step`):**
    Для любого $j \ge 0$, если все нечётные числа, меньшие $64j + 13$, уже лежат в $\mathcal{L}_{\text{norm}}$,
    то $N = 64j + 13$ также лежит в $\mathcal{L}_{\text{norm}}$ (через нормализованный мост `K1 · K0`
    из $N' = 6j + 1$). -/
theorem mod64_eq13_inductive_step (j : Nat)
    (ih : ∀ m : Nat, m % 2 = 1 → m < 64 * j + 13 → InNormalImage m) :
    InNormalImage (64 * j + 13) := by
  have hodd : (6 * j + 1) % 2 = 1 := by omega
  have hlt : 6 * j + 1 < 64 * j + 13 := by omega
  have hprev : InNormalImage (6 * j + 1) := ih (6 * j + 1) hodd hlt
  have hmid : InNormalImage (24 * j + 5) := by
    have h4 := inNormalImage_four_mul_add_one (6 * j + 1) hprev
    have heq : 4 * (6 * j + 1) + 1 = 24 * j + 5 := by omega
    rwa [heq] at h4
  apply single_nonK1_bridge_step (24 * j + 5) (64 * j + 13) .black0 (by decide) hmid
  simp only [evalBridgeStep]
  have hm : ((24 * j + 5) % 3 == 2) = true := beq_iff_eq.mpr (by omega)
  rw [hm]
  simp only [↓reduceIte]
  congr 1
  omega


/-- Классификатор индуктивного ядра по модулю 32:
    остатки {1, 9, 17, 25} (N ≡ 1 mod 8), {13, 29} (N ≡ 13 mod 16) и {19} (N ≡ 19 mod 32) -/
def isCoveredMod32 (r : Nat) : Bool :=
  r == 1 || r == 9 || r == 13 || r == 17 || r == 19 || r == 25 || r == 29

/-- Машинно-верифицированный сертификат: в ядро `isCoveredMod32` входит ровно 7 из 16
    нечётных классов вычетов по модулю 32 (43.75% всех нечётных натуральных чисел) -/
theorem coveredMod32_exact_count :
    List.length (((List.range 16).map (fun k => 2 * k + 1)).filter isCoveredMod32) = 7 := by
  decide

/-- **Единая сводная теорема индуктивного ядра (`inductive_step_of_coveredMod32`):**
    Любое нечётное число $N$, чей остаток $N \bmod 32$ попадает в ядро `isCoveredMod32`,
    гарантированно наследует принадлежность образу $\mathcal{L}_{\text{norm}}$ от меньших нечётных чисел. -/
theorem inductive_step_of_coveredMod32 (N : Nat) (hodd : N % 2 = 1)
    (hcov : isCoveredMod32 (N % 32) = true)
    (ih : ∀ m : Nat, m % 2 = 1 → m < N → InNormalImage m) :
    InNormalImage N := by
  have hlt32 : N % 32 < 32 := Nat.mod_lt N (by decide)
  have hdiv : 32 * (N / 32) + N % 32 = N := Nat.div_add_mod N 32
  dsimp only [isCoveredMod32] at hcov
  simp only [Bool.or_eq_true, beq_iff_eq] at hcov
  rcases hcov with (((((h1 | h9) | h13) | h17) | h19) | h25) | h29
  · -- r = 1: N = 32q + 1 = 8(4q) + 1
    rcases (by omega : N / 32 = 0 ∨ N / 32 ≥ 1) with hq0 | hq1
    · have hN1 : N = 1 := by omega
      subst hN1; exact inNormalImage_one
    · have hN : N = 8 * (4 * (N / 32)) + 1 := by omega
      rw [hN]
      exact mod8_eq1_inductive_step (4 * (N / 32)) (by omega) (by rw [← hN]; exact ih)
  · -- r = 9: N = 32q + 9 = 8(4q + 1) + 1
    have hN : N = 8 * (4 * (N / 32) + 1) + 1 := by omega
    rw [hN]
    exact mod8_eq1_inductive_step (4 * (N / 32) + 1) (by omega) (by rw [← hN]; exact ih)
  · -- r = 13: N = 32q + 13 = 16(2q) + 13
    have hN : N = 16 * (2 * (N / 32)) + 13 := by omega
    rw [hN]
    exact mod16_eq13_inductive_step (2 * (N / 32)) (by rw [← hN]; exact ih)
  · -- r = 17: N = 32q + 17 = 8(4q + 2) + 1
    have hN : N = 8 * (4 * (N / 32) + 2) + 1 := by omega
    rw [hN]
    exact mod8_eq1_inductive_step (4 * (N / 32) + 2) (by omega) (by rw [← hN]; exact ih)
  · -- r = 19: N = 32q + 19
    have hN : N = 32 * (N / 32) + 19 := by omega
    rw [hN]
    exact mod32_eq19_inductive_step (N / 32) (by rw [← hN]; exact ih)
  · -- r = 25: N = 32q + 25 = 8(4q + 3) + 1
    have hN : N = 8 * (4 * (N / 32) + 3) + 1 := by omega
    rw [hN]
    exact mod8_eq1_inductive_step (4 * (N / 32) + 3) (by omega) (by rw [← hN]; exact ih)
  · -- r = 29: N = 32q + 29 = 16(2q + 1) + 13
    have hN : N = 16 * (2 * (N / 32) + 1) + 13 := by omega
    rw [hN]
    exact mod16_eq13_inductive_step (2 * (N / 32) + 1) (by rw [← hN]; exact ih)


end CollatzRemake.p16__Graph13_TileMorphisms
