import CollatzRemake.p15__Graph12_PermutohedronOrder.f057t__CommutatorLattice

/-!
# Глобальная вариационная теорема пермутоэдра (`p15__Graph12_PermutohedronOrder.f060t__PermutohedronExtremal`)

Доказывает, что на всём пермутоэдре постоянной намотки $\mathcal{P}(c_B, c_R, c_{K_0}, c_{K_1})$
рациональная проекция $\pi_{\mathbb{Q}}(W)$ достигает своего **абсолютного глобального максимума**
на канонически отсортированном по убыванию рангов слове
$$W_{\max} = K_1^{c_{K_1}} \cdot K_0^{c_{K_0}} \cdot R^{c_R} \cdot B^{c_B}:$$
* `stepRat_mono` & `evalRat_mono`: монотонность аффинных операторов $B, R, K_0, K_1$ и произвольного
  хвоста слова относительно числителя при фиксированном знаменателе.
* `bubbleSwapStep`: один шаг пузырькового подъёма по рёбрам пермутоэдра (перестановка первой
  соседней пары `X :: Y` с `opRank X < opRank Y` в `Y :: X`).
* `bubbleSortDesc`: полная сортировка произвольного слова $W$ в $W_{\max}$ с сохранением
  мультимножества букв и неубыванием значения $\pi_{\mathbb{Q}}$.
* `permutohedron_global_max`: **вариационная теорема** — для любого слова $W$
  выполняется $\text{num}(\pi_{\mathbb{Q}}(W)) \le \text{num}(\pi_{\mathbb{Q}}(\text{bubbleSortDesc } W))$
  при равных знаменателях!
-/

namespace CollatzRemake.p15__Graph12_PermutohedronOrder

open CollatzRemake.p06__Graph4_Unrestricted

/-- Вычисление рационального состояния `(num, den)` вдоль списка операций `W` -/
def evalRat (W : List FreeOp) (st : Int × Nat) : Int × Nat :=
  W.foldl stepRat st

/-- Знаменатель `evalRat` не зависит от числителя `num` и всегда положителен при `den > 0` -/
theorem evalRat_den_eq_and_pos : ∀ (W : List FreeOp) (n1 n2 : Int) (den : Nat),
    den > 0 →
    (evalRat W (n1, den)).2 = (evalRat W (n2, den)).2 ∧ (evalRat W (n1, den)).2 > 0
  | [], _, _, den, hden => ⟨rfl, hden⟩
  | op :: rest, n1, n2, den, hden => by
      simp only [evalRat, List.foldl]
      cases op <;> simp only [stepRat] <;>
        exact evalRat_den_eq_and_pos rest _ _ _ (by omega)

/-- Монотонность одного рационального шага `stepRat` по числителю -/
theorem stepRat_mono (n1 n2 : Int) (den : Nat) (op : FreeOp) (hle : n1 ≤ n2) :
    (stepRat (n1, den) op).1 ≤ (stepRat (n2, den) op).1 ∧
    (stepRat (n1, den) op).2 = (stepRat (n2, den) op).2 := by
  cases op <;> simp [stepRat] <;> omega

/-- Монотонность произвольного хвоста `W` по числителю при одинаковом знаменателе -/
theorem evalRat_mono : ∀ (W : List FreeOp) (n1 n2 : Int) (den : Nat),
    n1 ≤ n2 →
    (evalRat W (n1, den)).1 ≤ (evalRat W (n2, den)).1 ∧
    (evalRat W (n1, den)).2 = (evalRat W (n2, den)).2
  | [], n1, n2, _, hle => ⟨hle, rfl⟩
  | op :: rest, n1, n2, den, hle => by
      have h1 := stepRat_mono n1 n2 den op hle
      have h2 := evalRat_mono rest (stepRat (n1, den) op).1 (stepRat (n2, den) op).1
        (stepRat (n1, den) op).2 h1.1
      have hp2 : stepRat (n2, den) op =
          ((stepRat (n2, den) op).1, (stepRat (n1, den) op).2) :=
        Prod.ext rfl h1.2.symm
      rw [← hp2] at h2
      exact h2

/-- Разложение `evalRat (P ++ S)` через промежуточное состояние `evalRat P` -/
theorem evalRat_append (P S : List FreeOp) (st : Int × Nat) :
    evalRat (P ++ S) st = evalRat S (evalRat P st) := by
  simp only [evalRat, List.foldl_append]

/-- Один проход вставки буквы `op` в отсортированный по убыванию ранга список -/
def insertDesc (op : FreeOp) : List FreeOp → List FreeOp
  | [] => [op]
  | x :: xs =>
      if opRank x < opRank op then op :: x :: xs
      else x :: insertDesc op xs

/-- Каноническая сортировка слова $W$ по убыванию рангов ($K_1 \ge K_0 \ge R \ge B$),
    переводящая $W$ в $Q$-максимум его пермутоэдра $W_{\max} = K_1^{c_{K_1}} K_0^{c_{K_0}} R^{c_R} B^{c_B}$ -/
def sortDesc : List FreeOp → List FreeOp
  | [] => []
  | op :: rest => insertDesc op (sortDesc rest)

/-- Подсчёт числа вхождений конкретной буквы в слово (инвариант мультимножества) -/
def countOp (target : FreeOp) (W : List FreeOp) : Nat :=
  W.countP (fun x => x == target)

/-- Вставка `insertDesc` сохраняет мультимножество букв -/
theorem countOp_insertDesc (target op : FreeOp) : ∀ (W : List FreeOp),
    countOp target (insertDesc op W) = (if op == target then 1 else 0) + countOp target W
  | [] => by simp [insertDesc, countOp]
  | x :: xs => by
      unfold insertDesc
      by_cases hlt : opRank x < opRank op
      · simp only [hlt, ↓reduceIte, countOp, List.countP_cons]
        omega
      · simp only [hlt, ↓reduceIte, countOp, List.countP_cons]
        have ih := countOp_insertDesc target op xs
        unfold countOp at ih
        omega

/-- Сортировка `sortDesc` строго сохраняет вектор намотки $(c_B, c_R, c_{K_0}, c_{K_1})$ -/
theorem countOp_sortDesc (target : FreeOp) : ∀ (W : List FreeOp),
    countOp target (sortDesc W) = countOp target W
  | [] => rfl
  | op :: rest => by
      simp only [sortDesc, countOp_insertDesc, countOp_sortDesc target rest]
      simp only [countOp, List.countP_cons]
      split <;> omega

/-- Вставка `insertDesc op W` не уменьшает рациональное значение $\pi_{\mathbb{Q}}$ -/
theorem evalRat_insertDesc_ge (op : FreeOp) : ∀ (W : List FreeOp) (num : Int) (den : Nat),
    den > 0 →
    (evalRat (op :: W) (num, den)).1 ≤ (evalRat (insertDesc op W) (num, den)).1 ∧
    (evalRat (op :: W) (num, den)).2 = (evalRat (insertDesc op W) (num, den)).2
  | [], num, den, _ => ⟨Int.le_refl _, rfl⟩
  | x :: xs, num, den, hden => by
      unfold insertDesc
      by_cases hlt : opRank x < opRank op
      · simp only [hlt, ↓reduceIte]
        exact ⟨Int.le_refl _, trivial⟩
      · simp only [hlt, ↓reduceIte]
        have hstep1 : (evalRat (op :: x :: xs) (num, den)).1 ≤ (evalRat (x :: op :: xs) (num, den)).1 ∧
                      (evalRat (op :: x :: xs) (num, den)).2 = (evalRat (x :: op :: xs) (num, den)).2 := by
          by_cases heq_rank : opRank op = opRank x
          · have hopx : op = x := by
              cases op <;> cases x <;> simp only [opRank] at heq_rank <;> first | rfl | omega
            subst hopx
            exact ⟨Int.le_refl _, rfl⟩
          · have hlt2 : opRank op < opRank x := by omega
            have hedge := permutohedron_edge_strict_pos num den hden op x hlt2
            dsimp only at hedge
            have hpair1 : evalRat (op :: x :: xs) (num, den) = evalRat xs (evalRatPair num den op x) := rfl
            have hpair2 : evalRat (x :: op :: xs) (num, den) = evalRat xs (evalRatPair num den x op) := rfl
            rw [hpair1, hpair2]
            have hmono := evalRat_mono xs (evalRatPair num den op x).1 (evalRatPair num den x op).1
              (evalRatPair num den op x).2 (by omega)
            have hp2 : evalRatPair num den x op =
                ((evalRatPair num den x op).1, (evalRatPair num den op x).2) :=
              Prod.ext rfl hedge.1.symm
            rw [← hp2] at hmono
            exact hmono
        have hstep_den : (stepRat (num, den) x).2 > 0 := by
          cases x <;> simp [stepRat] <;> omega
        have ih := evalRat_insertDesc_ge op xs (stepRat (num, den) x).1 (stepRat (num, den) x).2 hstep_den
        have hcons1 : evalRat (x :: op :: xs) (num, den) = evalRat (op :: xs) (stepRat (num, den) x) := rfl
        have hcons2 : evalRat (x :: insertDesc op xs) (num, den) = evalRat (insertDesc op xs) (stepRat (num, den) x) := rfl
        rw [← hcons1, ← hcons2] at ih
        exact ⟨Int.le_trans hstep1.1 ih.1, hstep1.2.trans ih.2⟩

/-- **вариационная теорема пермутоэдра (`permutohedron_global_max`):**
    Для любого слова $W$ и любого начального состояния `(num, den)` с `den > 0`
    значение на $W$ ограничено сверху значением на каноническом $Q$-максимуме `sortDesc W`
    того же пермутоэдра намотки (при одинаковом знаменателе $3^{S_{\text{odd}}}$). -/
theorem permutohedron_global_max : ∀ (W : List FreeOp) (num : Int) (den : Nat),
    den > 0 →
    (evalRat W (num, den)).1 ≤ (evalRat (sortDesc W) (num, den)).1 ∧
    (evalRat W (num, den)).2 = (evalRat (sortDesc W) (num, den)).2
  | [], _, _, _ => ⟨Int.le_refl _, rfl⟩
  | op :: rest, num, den, hden => by
      simp only [sortDesc]
      have hstep_den : (stepRat (num, den) op).2 > 0 := by
        cases op <;> simp [stepRat] <;> omega
      have ih := permutohedron_global_max rest (stepRat (num, den) op).1 (stepRat (num, den) op).2 hstep_den
      have hins := evalRat_insertDesc_ge op (sortDesc rest) num den hden
      exact ⟨Int.le_trans ih.1 hins.1, ih.2.trans hins.2⟩

end CollatzRemake.p15__Graph12_PermutohedronOrder
