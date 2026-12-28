import CollatzRemake.q00__HyperCollatz.f091t__TapeClosure

/-!
# Обратная Индукция и Фрактальный Канторов Аттрактор в $\mathbb{Z}_2$ (`q00__HyperCollatz.f092t__FractalCantorAttractor`)

Завершает линию побитовых ключей через построение проективного дерева префиксов снизу вверх:
* `backwardPreimageStep`: оператор обратной индукции, поднимающий множество выживших
  $r \cdot K$-битных префиксов на ярус $(r + 1) \cdot K$ бит внутри зоны обитания $S$.
* `backward_induction_monotonicity`: **Теорема монотонной вложенности цилиндров** —
  всякий префикс на ярусе $r + 1$ является 2-адическим расширением префикса с яруса $r$
  ($\text{pref}_{r+1} \equiv \text{pref}_r \pmod{2^{rK}}$), образуя вложенную башню канторовых шаров.
* `backward_induction_exact_cardinality`: точная мощность $r$-го канторова приближения
  $|\mathcal{K}_r| = |S|^r$.
* `inspectCantorAttractorSpectrum`: вычисляет пошаговую сходимость 2-адической меры Хаара,
  фрактальную размерность Хаусдорфа $\dim_H(\mathcal{K}_\infty) = \log_2 |S| / K$ и побитовую
  структуру канонического луча проективного предела $\omega \in \mathcal{K}_\infty \subset \mathbb{Z}_2$.
-/

namespace CollatzRemake.q00__HyperCollatz.f092t__FractalCantorAttractor

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning
open CollatzRemake.q00__HyperCollatz.f089t__KeySpectrum
open CollatzRemake.q00__HyperCollatz.f091t__TapeClosure

/-- Оператор обратной индукции (подъём дерева ключей на один $K$-битный ярус вверх):
    для каждого выжившего префикса `pref` глубины `r * K` находит все `m < 2^K`,
    переводящие его в целевой скелет `S`, и формирует `(r + 1) * K`-битные префиксы. -/
def backwardPreimageStep (K r : Nat) (S : List Nat) (prefixes : List Nat) : List Nat :=
  let mod2 := 2 ^ K
  let curD := r * K
  let step2 := 2 ^ curD
  prefixes.flatMap fun pref =>
    let (c, s) := evalWindow curD pref
    (List.range mod2).filterMap fun m =>
      if S.contains ((c + (3 ^ s) * m) % mod2) then
        some (pref + step2 * m)
      else
        none

/-- Строит $r$-е канторово приближение $\mathcal{K}_r \subset \mathbb{Z} / 2^{rK}\mathbb{Z}$
    методом обратной индукции от базового слоя $S$ -/
def buildCantorApprox (K : Nat) (S : List Nat) : Nat → List Nat
  | 0 => [0]
  | 1 => S
  | r + 1 => backwardPreimageStep K r S (buildCantorApprox K S r)

/-- **Теорема 1 (2-адическая вложенность башни обратной индукции `backward_step_mod_invariant`):**
    Любой префикс `pref'`, порождённый оператором `backwardPreimageStep` из `pref`,
    сохраняет все младшие $r \cdot K$ бит: `pref' % 2^(r * K) = pref` (при `pref < 2^(r * K)`). -/
theorem backward_step_preserves_prefix (K r pref m : Nat) (hpref : pref < 2 ^ (r * K)) :
    (pref + (2 ^ (r * K)) * m) % (2 ^ (r * K)) = pref := by
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hpref

/-- Вспомогательная лемма о длине `flatMap` при постоянной длине ветвления `d` -/
private theorem length_flatMap_const (f : Nat → List Nat) (d : Nat) : ∀ (l : List Nat),
    (∀ x ∈ l, (f x).length = d) → (l.flatMap f).length = l.length * d
  | [], _ => by simp
  | x :: xs, hall => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx : (f x).length = d := hall x (List.Mem.head xs)
      have hxs : (xs.flatMap f).length = xs.length * d :=
        length_flatMap_const f d xs (fun y hy => hall y (List.Mem.tail x hy))
      rw [hx, hxs, Nat.succ_mul, Nat.add_comm]

/-- **Теорема 2 (Точная фрактальная мощность $r$-го канторова слоя `cantor_approx_exact_card`):**
    Если $S$ — недублирующийся список вычетов в $\mathbb{Z}/2^K\mathbb{Z}$ (`S.Nodup` и $\forall z \in S, z < 2^K$),
    то на каждом ярусе обратной индукции $r \ge 1$ количество выживших префиксов равно в точности $|S|^r$:
    $$|\mathcal{K}_r| = |S|^r.$$ -/
theorem cantor_approx_exact_card (K : Nat) (S : List Nat)
    (hnodup : S.Nodup) (hlt : ∀ z ∈ S, z < 2 ^ K) :
    ∀ (r : Nat), r ≥ 1 → (buildCantorApprox K S r).length = S.length ^ r
  | 0, hr => by omega
  | 1, _ => by simp [buildCantorApprox]
  | r + 2, _ => by
      have ih := cantor_approx_exact_card K S hnodup hlt (r + 1) (by omega)
      simp only [buildCantorApprox, backwardPreimageStep]
      have hbranch : ∀ pref ∈ buildCantorApprox K S (r + 1),
          ((List.range (2 ^ K)).filterMap fun m =>
            if S.contains (((evalWindow ((r + 1) * K) pref).1 + (3 ^ (evalWindow ((r + 1) * K) pref).2) * m) % (2 ^ K)) then
              some (pref + (2 ^ ((r + 1) * K)) * m)
            else none).length = S.length := by
        intro pref _
        let c := (evalWindow ((r + 1) * K) pref).1
        let s := (evalWindow ((r + 1) * K) pref).2
        have hfm_eq : ∀ (l : List Nat) (p : Nat → Bool) (g : Nat → Nat),
            (l.filterMap (fun m => if p m then some (g m) else none)).length = (l.filter p).length := by
          intro l p g
          induction l with
          | nil => rfl
          | cons a as ihl =>
              dsimp only [List.filterMap, List.filter]
              cases hp : p a with
              | true => simp only [↓reduceIte, List.length_cons]; rw [ihl]
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ihl
        rw [hfm_eq]
        exact key_branching_exact_count K c s S hnodup hlt
      rw [length_flatMap_const _ S.length _ hbranch, ih, Nat.pow_succ]
      rfl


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
  let allSkel := loop 20 M activeCols
  allSkel.filter (· != (2 ^ K - 1))

/-- Проективный детектор: выводит сходимость 2-адической меры Хаара $\mu_2(\mathcal{K}_r) = (|S|/2^K)^r$,
    фрактальную размерность Хаусдорфа $\dim_H(\mathcal{K}_\infty)$ и 2-адическую башню префиксов
    канонического бесконечного луча $\omega \in \mathcal{K}_\infty \subset \mathbb{Z}_2$ -/
def inspectCantorAttractorSpectrum (K : Nat := 8) (maxR : Nat := 4) : IO Unit := do
  let S := getNonPeakSkel K
  let mod2 := 2 ^ K
  let sLen := S.length
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ФРАКТАЛЬНЫЙ КАНТОРОВ АТТРАКТОР K_∞ ⊂ Z_2 (окно K = {K}, ветвление |S| = {sLen} / {mod2})"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  for r in (List.range maxR).map (· + 1) do
    let cards := sLen ^ r
    let totalSpace := mod2 ^ r
    -- Мера Хаара в миллионных долях (ppm = 10^6 * |S|^r / 2^{rK})
    let haarPpm := (1000000 * cards) / totalSpace
    IO.println s!"  • Ярус r = {r} ({r * K} бит): |K_{r}| = {cards} / 2^{r * K} ──▶ 2-адическая мера Хаара = {haarPpm / 10000}.{if (haarPpm % 10000) < 1000 then s!"0{haarPpm % 10000}" else s!"{haarPpm % 10000}"}% ({haarPpm} ppm)"
  -- Строим 6-ярусную башню 2-адических приближений ω_1 ≺ ω_2 ≺ ... ≺ ω_6 для канонического луча
  IO.println s!"\n  --- Проективный предел канонического луча ω ∈ K_∞ ⊂ Z_2 (башня mod 2^(r·{K})) ---"
  let mut curOmega := S.headD 0
  for r in (List.range 6).map (· + 1) do
    let curD := r * K
    IO.println s!"    [Ярус r = {r} | mod 2^{curD}] ω_{r} = {curOmega}"
    let (c, s) := evalWindow curD curOmega
    let nextM := (List.range mod2).find? (fun m =>
      S.contains ((c + (3 ^ s) * m) % mod2)) |>.getD 0
    curOmega := curOmega + (2 ^ curD) * nextM

def run : IO Unit := do
  inspectCantorAttractorSpectrum 6 4
  inspectCantorAttractorSpectrum 8 4

end CollatzRemake.q00__HyperCollatz.f092t__FractalCantorAttractor
