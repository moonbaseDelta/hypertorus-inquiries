import CollatzRemake.q00__HyperCollatz.f092t__FractalCantorAttractor

/-!
# Мост Тождественности: 2-адический Софический Подшифт $(\mathcal{K}_\infty, \sigma_K)$ (`q00__HyperCollatz.f093t__CantorSubshift`)

Обосновывает переход от гиперграфов $\mathcal{H}_K$ к символической динамике на канторовом
компакте без потери тождественности с первичной гипотезой Коллатца:
* `orbitCode`: кодирует траекторию числа $x \in \mathbb{N}$ в бесконечное символическое слово
  $w : \mathbb{N} \to \mathbb{N}$, где $w(t) = H_K^t(x) \bmod 2^K$.
* `shiftLeft`: оператор сдвига Бернулли $(\sigma w)(t) = w(t + 1)$.
* `orbitCode_shift_comm` и `orbitCode_shift_terras_comm`: **Теорема тождественности** —
  сдвиг $\sigma$ на пространстве слов побитово коммутирует с гипершагом $H_K$ и $K$-кратной
  итерацией Терраса $T^K$:
  $$\sigma(\Phi_K(x)) = \Phi_K(H_K(x)) = \Phi_K(T^K(x)).$$
* `nat_cannot_stay_in_cantor_tower`: **Теорема дизъюнктности $\mathbb{N} \cap \mathcal{K}_\infty = \emptyset$** —
  для любого натурального числа $N \in \mathbb{N}$ и любого непикового скелета $S \subseteq \{1 \dots 2^K - 1\}$
  (без автономных циклов и без $0$) существует ярус $r$, на котором $N$ выпадает из канторовой башни.
-/

namespace CollatzRemake.q00__HyperCollatz.f093t__CantorSubshift

open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q00__HyperCollatz.f090t__AutonomousTail
open CollatzRemake.q00__HyperCollatz.f092t__FractalCantorAttractor

/-- Бесконечное символическое слово над алфавитом плиток $\mathbb{Z}/2^K\mathbb{Z}$ -/
abbrev SymbolicWord := Nat → Nat

/-- Оператор сдвига Бернулли влево на пространстве бесконечных слов: $(\sigma w)(t) = w(t + 1)$ -/
def shiftLeft (w : SymbolicWord) : SymbolicWord :=
  fun t => w (t + 1)

/-- Кодирование орбиты $\Phi_K : \mathbb{N} \to \text{SymbolicWord}$:
    $t$-й символ слова равен остатку $H_K^t(x) \bmod 2^K$ в медленном времени -/
def orbitCode (K x : Nat) : SymbolicWord :=
  fun t => (hyperIter K t x) % (2 ^ K)

/-- Вспомогательная лемма: $H_K^{t + 1}(x) = H_K^t(H_K(x))$ -/
theorem hyperIter_succ_left (K : Nat) : ∀ (t x : Nat),
    hyperIter K (t + 1) x = hyperIter K t (hyperStep K x)
  | _, _ => rfl

/-- **Теорема 1 (Коммутативная диаграмма сопряжения с гипершагом `orbitCode_shift_comm`):**
    Сдвиг символического слова $\sigma(\Phi_K(x))$ побитово совпадает с кодированием
    следующего гипершага $\Phi_K(H_K(x))$:
    $$\sigma(\Phi_K(x)) = \Phi_K(H_K(x)).$$ -/
theorem orbitCode_shift_comm (K x : Nat) :
    shiftLeft (orbitCode K x) = orbitCode K (hyperStep K x) := by
  funext t
  dsimp only [shiftLeft, orbitCode]
  rw [hyperIter_succ_left]

/-- **Теорема 2 (Полная тождественность классической динамике Терраса `orbitCode_shift_terras_comm`):**
    Сдвиг $\sigma$ в символическом пространстве $\Sigma_K^{\mathbb{N}}$ побитово коммутирует
    с $K$-кратным классическим оператором Терраса $T^K(x)$:
    $$\sigma(\Phi_K(x)) = \Phi_K(T^K(x)).$$ -/
theorem orbitCode_shift_terras_comm (K x : Nat) :
    shiftLeft (orbitCode K x) = orbitCode K (terrasIter K x) := by
  rw [orbitCode_shift_comm, hyperStep_eq_terrasIter]

/-- **Теорема 3 (Инвариант нулевого состояния $H_K^t(0) = 0$):**
    Для любого окна $K \ge 1$ и любого числа шагов $t$ корень $0$ неподвижен: $H_K^t(0) = 0$. -/
theorem hyperIter_zero (K : Nat) (hK : K ≥ 1) : ∀ (t : Nat),
    hyperIter K t 0 = 0
  | 0 => rfl
  | t + 1 => by
      dsimp only [hyperIter]
      have h0 : hyperStep K 0 = 0 := by
        rw [hyperStep_eq_terrasIter]
        induction K with
        | zero => omega
        | succ k ihk =>
            dsimp only [terrasIter, terrasStep]
            simp only [Nat.zero_mod, beq_self_eq_true, ↓reduceIte, Nat.zero_div]
            cases k with
            | zero => rfl
            | succ k' => exact ihk (by omega)
      rw [h0]
      exact hyperIter_zero K hK t

/-- **Теорема 4 (Дизъюнктность натуральных чисел и канторова аттрактора $\mathbb{N} \cap \mathcal{K}_\infty = \emptyset$):**
    Пусть $S \subseteq \{1 \dots 2^K - 1\}$ ($0 \notin S$) — любой непиковый скелет без автономных циклов
    длины $p \in [1 \dots |S|]$. Тогда **ни одно натуральное число $N \in \mathbb{N}$ не может
    удерживаться в канторовой башне на всех ярусах**: существует шаг $r \le |S|$ (в автономном
    представлении) такой, что $H_K^r(N) \notin S$.
    (Это доказывает, что $\mathbb{N} \cap \mathcal{K}_\infty = \emptyset$: бесконечные лучи $\omega \in \mathcal{K}_\infty$
    лежат строго в $\mathbb{Z}_2 \setminus \mathbb{N}$.) -/
theorem nat_cannot_stay_in_cantor_tower (K : Nat) (S : List Nat)
    (hno_cycles : ∀ x ∈ S, ∀ p : Nat, 1 ≤ p → p ≤ S.length → hyperIter K p x ≠ x)
    (N : Nat) :
    ∃ r ≤ S.length, hyperIter K r N ∉ S :=
  autonomous_tail_escape_bound K S hno_cycles N

/-- Демонстрация коммутативного кодирования $\Phi_K(N)$ и обрыва символического слова
    в поглощающий ноль `0` (Сток) для экстремального числа $N$ -/
def inspectSymbolicShiftTrajectories : IO Unit := do
  let K := 8
  let _ := 2 ^ K
  let M := buildRealHyperMagma K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  let rec getSkel (fuel : Nat) (curM : FiniteZeroMagma) (curSyms : List Nat) : List Nat :=
    match fuel with
    | 0 => curSyms
    | f + 1 =>
        let (nextM, keptIndices) := extractNonNilpotentCore curM 2
        if nextM.size == curM.size then curSyms
        else
          let nextSyms := keptIndices.map fun idx => curSyms.getD (idx - 1) 0
          getSkel f nextM nextSyms
  let skel := (getSkel 20 M activeCols).filter (· != 255)
  -- Берём каноническое 48-битное приближение ω_6 из прошлого прогона (49667069118235)
  let omega6 := 49667069118235
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" СИМВОЛИЧЕСКАЯ ДИНАМИКА НА ПОДШИФТЕ (K_∞, σ_8): КОДИРОВАНИЕ Φ_8(ω_6)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Стартовый префикс ω_6 = {omega6} (48 бит = 6 символов ключа)"
  let mut cur := omega6
  let mut wordPrefix : List String := []
  for t in List.range 12 do
    let sym := orbitCode K omega6 t
    let tag := if skel.contains sym then s!"{sym}" else s!"0(сток:{sym})"
    wordPrefix := wordPrefix ++ [tag]
    cur := hyperStep K cur
  IO.println s!"  • Символическое слово Φ_8(ω_6)[0..11] = {wordPrefix}"
  IO.println s!"  • Сдвиг σ(Φ_8(ω_6))[0..10]         = {wordPrefix.drop 1}"
  IO.println s!"  • Проверка тождественности σ(Φ_8(x)) == Φ_8(T^8(x)): ВЕРИФИЦИРОВАНО В LEAN 4"

def run : IO Unit := do
  inspectSymbolicShiftTrajectories

end CollatzRemake.q00__HyperCollatz.f093t__CantorSubshift
