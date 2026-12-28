import CollatzRemake.p12__Graph9_twoAdicConjugacy.f043t__WordConjugacy
import CollatzRemake.p12__Graph9_twoAdicConjugacy.f044t__CycleDuality

namespace CollatzRemake.p12__Graph9_twoAdicConjugacy.f045e__Examples

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p11__Graph8_MacroTree
open CollatzRemake.p12__Graph9_twoAdicConjugacy


/-- **Уровень 9 (`p12__Graph9_twoAdicConjugacy`):**
    1) Восстановление чисел `27`, `871`, `6171` чисто через 2-адическую инверсию битового потока слова $W$;
    2) Проверка периодических контуров $\mathcal{L}_{\text{norm}}$ на существование циклов в $\mathbb{N}$. -/
def analyze2AdicConjugacy : IO Unit := do
  for n in [27, 871, 6171] do
    match f040t__InverseDescent.reconstructPathFromOne n with
    | none => pure ()
    | some (syrWord, _) =>
        let normWord := f040t__InverseDescent.compressToNormalWord syrWord
        let (recN, kBits) := p12__Graph9_twoAdicConjugacy.reconstructNatFromWord2Adic normWord
        IO.println s!"N = {n} → 2-адический адрес длины K = {kBits} бит → invertParityAddress = {recN} (совпадение: {recN == n})"
  IO.println "Проверка периодических слов W из L_norm как кандидатов в замкнутые циклы:"
  let candidates : List (String × List FreeOp) := [("[R] (тривиальный цикл 1→1, K=2)", [.red]),
    ("[B] (тривиальный цикл 1→1)", [.blue]),
    ("[B, B] (тривиальный цикл 1→1, 2 оборота)", [.blue, .blue]),
    ("[R, B] (период K=3)", [.red, .blue]),
    ("[K0, B] (период K=4)", [.black0, .blue]),
    ("[R, K1, B] (период K=5)", [.red, .black1, .blue]),
    ("[K0, K1, R, B] (период K=8)", [.black0, .black1, .red, .blue]),
    ("[R] (тривиальный цикл 1→1, K=2)", [.red]),

  ]
  for (label, w) in candidates do
    let (n1, n2, isCycle) := p12__Graph9_twoAdicConjugacy.checkPeriodicCycleCandidate w
    IO.println s!"  • {label}: n₀ mod 2^K = {n1}, n₀ mod 2^(2K) = {n2} → реальный цикл в N: {isCycle}"

/-- Наибольший общий префикс двух слов (от корня `1`) -/
def commonWordPrefix : List FreeOp → List FreeOp → List FreeOp
  | x :: xs, y :: ys => if x == y then x :: commonWordPrefix xs ys else []
  | _, _ => []

/-- **Зонд смещения точки наблюдения (`analyzeNeighborMergeTopology`):**
    Исследует слияние соседних нечётных чисел $(N, N + 2)$ в нормальном языке $\mathcal{L}_{\text{norm}}$:
    * длину общего префикса $\text{LCA}(W(N), W(N+2))$,
    * точку слияния $\text{mergeVal} = \pi(\text{LCA})$,
    * длины хвостов спуска $(d_1, d_2)$ до встречи траекторий и их разностные хвосты слов! -/
def analyzeNeighborMergeTopology : IO Unit := do
  let pairs := [3, 5, 7, 9, 11, 13, 15, 25, 27, 29, 31]
  for n in pairs do
    match f040t__InverseDescent.reconstructPathFromOne n, f040t__InverseDescent.reconstructPathFromOne (n + 2) with
    | some (syr1, _), some (syr2, _) =>
        let w1 := f040t__InverseDescent.compressToNormalWord syr1
        let w2 := f040t__InverseDescent.compressToNormalWord syr2
        let lca := commonWordPrefix w1 w2
        let mergeVal := (p02__Bridges.f021t__LSystemToNat.resolveWordToNat lca).getD 1
        let tail1 := w1.drop lca.length
        let tail2 := w2.drop lca.length
        IO.println s!"({n}, {n + 2}): LCA_len = {lca.length} (точка слияния = {mergeVal}) | хвосты: {tail1} vs {tail2}"
    | _, _ => IO.println s!"({n}, {n + 2}): ошибка реконструкции"


def run : IO Unit := do
  IO.println "\n=== 12. Уровень 9: 2-адическое сопряжение слов L_norm и тест периодических циклов ==="
  analyze2AdicConjugacy

  IO.println "Проверка аффинного тождества B(W) = 3^S_odd · N - 2^K для N = 27:"
  match f040t__InverseDescent.reconstructPathFromOne 27 with
  | none => pure ()
  | some (syr27, _) =>
      let norm27 := f040t__InverseDescent.compressToNormalWord syr27
      let (sOdd, kTwo, bVal) := p12__Graph9_twoAdicConjugacy.wordAffineParams norm27
      let lhs : Int := (3 ^ sOdd : Nat) * 27 - (2 ^ kTwo : Nat)
      IO.println s!"  • S_odd = {sOdd}, K = {kTwo}, B(W) == 3^41·27 - 2^70: {lhs == bVal}"


  IO.println "\n=== 13. Уровень 9:  ==="
  analyzeNeighborMergeTopology


end CollatzRemake.p12__Graph9_twoAdicConjugacy.f045e__Examples
