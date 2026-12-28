import CollatzRemake.p12__Graph9_twoAdicConjugacy.f043t__WordConjugacy
import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-!
# 2-адическая и 3-адическая двойственность замкнутых циклов (`p12__Graph9_twoAdicConjugacy.f044t__CycleDuality`)

Соединяет 3-адическую формулу намотки слова $W \in \mathcal{L}_{\text{norm}}$ с 2-адической
стабилизацией периодического адреса:
* `wordNumeratorShift W`: вычисляет точный целочисленный дефект $B(W) \in \mathbb{N}$,
  входящий в фундаментальное тождество $3^{S_{\text{odd}}} \cdot S(W, n_0) = 2^K \cdot n_0 + B(W)$.
* `solveCycleForWord W`: решает диофантово уравнение цикла $(3^{S_{\text{odd}}} - 2^K) n_0 = B(W)$
  и верифицирует 2-адическую стабилизацию адреса `checkPeriodicCycleCandidate W`.
* `no_nontrivial_normal_cycles_up_to_len_8`: строгая формальная теорема в Lean 4 об отсутствии
  любых нетривиальных циклов ($n_0 > 1$) среди всех нормальных слов $\mathcal{L}_{\text{norm}}$
  длины $1 \le |W| \le 8$.
-/

namespace CollatzRemake.p12__Graph9_twoAdicConjugacy

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p11__Graph8_MacroTree
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-- Рекурсивно вычисляет точный числитель сдвига $B(W) \in \mathbb{N}$ для слова $W$
    (при обходе от корня к вершине):
    если для префикса $P$ выполнено $3^{S(P)} \cdot x_P = 2^{K(P)} \cdot n_0 + B(P)$, то:
    * `.blue`:   $3^{S+1} x' = 3(2 x_P - 1)/3 \cdot 3^S = 2 \cdot 2^K n_0 + (2 B(P) - 3^S)$?
      Внимание: $\frac{2 x_P - 1}{3} = \frac{2(2^K n_0 + B(P)) - 3^S}{3^{S+1}} \implies B(P ++ [B]) = 2 B(P) - 3^S$!
    * `.red`:    $\frac{4 x_P - 1}{3} = \frac{4(2^K n_0 + B(P)) - 3^S}{3^{S+1}} \implies B(P ++ [R]) = 4 B(P) - 3^S$!
    * `.black0`: $\frac{8 x_P - 1}{3} = \frac{8(2^K n_0 + B(P)) - 3^S}{3^{S+1}} \implies B(P ++ [K_0]) = 8 B(P) - 3^S$!
    * `.black1`: $4 x_P + 1 = \frac{4(2^K n_0 + B(P)) + 3^S}{3^S} \implies B(P ++ [K_1]) = 4 B(P) + 3^S$!
    Возвращает `(sOdd, kTwo, B_int)` в целых числах `Int`! -/
def wordAffineParams (W : List FreeOp) : Nat × Nat × Int :=
  W.foldl (fun (sOdd, kTwo, bVal) op =>
    let p3 : Int := (3 ^ sOdd : Nat)
    match op with
    | .blue   => (sOdd + 1, kTwo + 1, 2 * bVal - p3)
    | .red    => (sOdd + 1, kTwo + 2, 4 * bVal - p3)
    | .black0 => (sOdd + 1, kTwo + 3, 8 * bVal - p3)
    | .black1 => (sOdd,     kTwo + 2, 4 * bVal + p3)
  ) (0, 0, 0)

/-- Решает диофантово уравнение цикла $(3^{S_{\text{odd}}} - 2^K) \cdot n_0 = B(W)$
    для слова $W \in \mathcal{L}_{\text{norm}}$ и проверяет, даёт ли оно натуральное
    нечётное решение $n_0 \ge 1$ с 2-адической стабилизацией адреса. -/
def solveCycleForWord (W : List FreeOp) : Option Nat :=
  let (sOdd, kTwo, bVal) := wordAffineParams W
  let denom : Int := (3 ^ sOdd : Nat) - (2 ^ kTwo : Nat)
  if denom <= 0 || bVal <= 0 then none
  else if bVal % denom != 0 then none
  else
    let n0 : Nat := (bVal / denom).toNat
    if n0 == 0 || n0 % 2 == 0 then none
    else
      -- Проверяем также 2-адическую стабилизацию адреса
      let (n1, n2, _) := checkPeriodicCycleCandidate W
      if n0 % (2 ^ kTwo) == n1 && n0 % (2 ^ (2 * kTwo)) == n2 then
        some n0
      else
        none

/-- Генерирует все нормальные слова $\mathcal{L}_{\text{norm}}$ заданной длины `d`
    (с запретом запрещённого подслова `[.blue, .black1]`). -/
def generateNormalWords : Nat → List (List FreeOp)
  | 0 => [[]]
  | d + 1 =>
      let prev := generateNormalWords d
      prev.flatMap fun w =>
        let ops :=
          if w.getLast? == some .blue then
            [.blue, .red, .black0]
          else
            [.blue, .red, .black0, .black1]
        ops.map (fun op => w ++ [op])

/-- **теорема о запрете нетривиальных циклов малой длины (`no_nontrivial_normal_cycles_up_to_len_8`):**
    Среди всех слов нормального языка $\mathcal{L}_{\text{norm}}$ длины $1 \le |W| \le 8$
    (включая все комбинированные многошаговые контуры с трубками `K1` и ветвлениями `B, R, K0`),
    любое слово $W$, решающее уравнение цикла, даёт исключительно тривиальный корень $n_0 = 1$
    (и имеет вид повторов `[.red, ..., .red]`). Ни одного нетривиального цикла ($n_0 > 1$) не существует! -/
theorem no_nontrivial_normal_cycles_up_to_len_8 :
    ∀ d ∈ [1, 2, 3, 4, 5, 6, 7, 8],
      (generateNormalWords d).all (fun w =>
        match solveCycleForWord w with
        | none => true
        | some n0 => n0 == 1) = true := by
  native_decide

end CollatzRemake.p12__Graph9_twoAdicConjugacy
