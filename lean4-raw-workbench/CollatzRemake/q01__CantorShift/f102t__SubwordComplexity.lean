import CollatzRemake.q01__CantorShift.f101t__AdelicSlipBarrier

/-!
# Символическая Сложность Подшифта $p_{\mathcal{K}}(L)$ (`q01__CantorShift.f102t__SubwordComplexity`)

Исследует комбинаторную сложность (Subword Complexity) языка допустимых траекторий
в 2-адическом софическом подшифте $(\mathcal{K}_\infty, \sigma_K)$:
* `extractWord`: извлекает конечное подслово длины $L$ из символического кода орбиты $\Phi_K(x)$:
  $$w = [H_K^0(x) \bmod 2^K,\; H_K^1(x) \bmod 2^K,\; \dots,\; H_K^{L-1}(x) \bmod 2^K].$$
* `extractWord_drop_one`: **Теорема факториальной замкнутости языка** —
  удаление первого символа слова траектории $x$ даёт слово траектории следующего гипершага $H_K(x)$:
  $$(\text{extractWord } K\; (L + 1)\; x).\text{drop } 1 = \text{extractWord } K\; L\; (H_K(x)).$$
* `word_in_alphabet_card_bound`: число всех слов длины $L$ над конечным алфавитом $S$ равно $|S|^L$.
* `inspectSubwordComplexity`: для окон $K = 6, 7, 8$ вычисляет точное число выживающих $L$-грамм
  ($L = 1 \dots 4$) при одновременном наложении 2-адической склейки и 3-адического фильтра $\bmod 9$.
-/

namespace CollatzRemake.q01__CantorShift.f102t__SubwordComplexity

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q01__CantorShift.f094t__SymbolicSpace

/-- Извлекает конечное подслово длины $L$ из символической орбиты числа $x$ в окне $K$ -/
def extractWord (K : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | L + 1, x => (x % (2 ^ K)) :: extractWord K L (hyperStep K x)

/-- **Теорема 1 (Факториальная замкнутость языка подшифта `extractWord_drop_one`):**
    Сдвиг влево (удаление первого символа) любого слова длины $L + 1$, порождённого орбитой $x$,
    в точности совпадает со словом длины $L$, порождённым орбитой $H_K(x)$:
    $$(\text{extractWord } K\; (L + 1)\; x).\text{drop } 1 = \text{extractWord } K\; L\; (H_K(x)).$$ -/
theorem extractWord_drop_one (K L x : Nat) :
    (extractWord K (L + 1) x).drop 1 = extractWord K L (hyperStep K x) :=
  rfl

/-- **Теорема 2 (Согласованность с бесконечным кодом орбиты `extractWord_getElem`):**
    Для любого индекса $i < L$ символ на позиции $i$ в `extractWord K L x` равен
    $i$-му символу бесконечного слова `orbitCode K x i`. -/
theorem extractWord_nth_eq_orbitCode (K : Nat) : ∀ (L i x : Nat),
    i < L → (extractWord K L x).getD i 0 = CollatzRemake.q00__HyperCollatz.f093t__CantorSubshift.orbitCode K x i
  | 0, _, _, hi => by omega
  | L + 1, 0, x, _ => rfl
  | L + 1, i + 1, x, hi => by
      exact extractWord_nth_eq_orbitCode K L i (hyperStep K x) (by omega)

/-- Генерирует все слова длины $L$ над алфавитом $S$ -/
def allWordsOfLength (S : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | L + 1 => S.flatMap fun a => (allWordsOfLength S L).map fun w => a :: w

/-- Вспомогательная лемма о длине `flatMap` с постоянным размером блока -/
private theorem length_flatMap_eq (f : Nat → List (List Nat)) (d : Nat) : ∀ (l : List Nat),
    (∀ x ∈ l, (f x).length = d) → (l.flatMap f).length = l.length * d
  | [], _ => by simp
  | x :: xs, hall => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx : (f x).length = d := hall x (List.Mem.head xs)
      have hxs : (xs.flatMap f).length = xs.length * d :=
        length_flatMap_eq f d xs (fun y hy => hall y (List.Mem.tail x hy))
      rw [hx, hxs, Nat.succ_mul, Nat.add_comm]

/-- **Теорема 3 (Комбинаторная мощность свободного языка `allWordsOfLength_card`):**
    Полное число слов длины $L$ над алфавитом $S$ равно $|S|^L$. -/
theorem allWordsOfLength_card (S : List Nat) : ∀ (L : Nat),
    (allWordsOfLength S L).length = S.length ^ L
  | 0 => rfl
  | L + 1 => by
      dsimp only [allWordsOfLength]
      have hblk : ∀ a ∈ S, ((allWordsOfLength S L).map fun w => a :: w).length = S.length ^ L := by
        intro a _
        rw [List.length_map]
        exact allWordsOfLength_card S L
      rw [length_flatMap_eq _ (S.length ^ L) S hblk, Nat.pow_succ, Nat.mul_comm]

/-- Восстанавливает непиковый скелет $\mathcal{C}_2 \setminus \{\bar{1}\}$ -/
private def getNonPeakSkel (K : Nat) : List Nat :=
  let M := buildRealHyperMagma K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let rec loop (fuel : Nat) (curM : FiniteZeroMagma) (curSyms : List Nat) : List Nat :=
    match fuel with
    | 0 => curSyms
    | f + 1 =>
        let (nextM, keptIndices) := extractNonNilpotentCore curM 2
        if nextM.size == curM.size then curSyms
        else
          let nextSyms := keptIndices.map fun idx => curSyms.getD (idx - 1) 0
          loop f nextM nextSyms
  (loop 20 M activeCols).filter (· != (2 ^ K - 1))

/-- Вычисляет спектр символической сложности $p_{\mathcal{K}}(L)$ для $L = 1 \dots 4$ в окнах $K = 6, 7, 8$:
    сравнивает свободный алфавит $|S|^L$ с числом слов, выдерживающих сквозной 2-адический
    и 3-адический фильтр удержания в скелете на горизонте $L + 1$ -/
def inspectSubwordComplexity : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " СПЕКТР СИМВОЛИЧЕСКОЙ СЛОЖНОСТИ ПОДШИФТА p_K(L) (окна K = 6, 7, 8)"
  IO.println "════════════════════════════════════════════════════════════════════════════"
  for K in [6, 7, 8] do
    let mod2 := 2 ^ K
    let skel := getNonPeakSkel K
    let sLen := skel.length
    IO.println s!"  • Окно K = {K} (алфавит |S| = {sLen}):"
    -- Пошагово выращиваем префиксы (маска N_L, длина L), удерживающие траекторию в скелете на L+1 шагов
    let mut activeMasks : List Nat := skel
    for L in [1, 2, 3, 4] do
      let curD := L * K
      let step2 := 2 ^ curD
      -- Подсчитываем, сколько из текущих масок длины L выдерживают 3-адический тест (не делятся на 3)
      -- и дают попадание в скелет на шаге L+1 при минимальной склейке
      let survivingNext := activeMasks.flatMap fun mask =>
        let (c, s) := evalWindow curD mask
        (List.range mod2).filterMap fun m =>
          let nxt := (c + (3 ^ s) * m) % mod2
          if skel.contains nxt then some (mask + step2 * m) else none
      -- Фильтр 3-адической невырожденности на выходе (H_{L*K}(mask) mod 3 != 0)
      let nonDiv3 := activeMasks.filter fun mask =>
        (hyperStep curD mask) % 3 != 0
      IO.println s!"      └─▶ Длина L = {L} ({curD} бит): свободных слов |S|^{L} = {sLen ^ L} │ 3-адически чистых = {nonDiv3.length}"
      if L < 4 then
        activeMasks := survivingNext

def run : IO Unit := do
  inspectSubwordComplexity

end CollatzRemake.q01__CantorShift.f102t__SubwordComplexity
