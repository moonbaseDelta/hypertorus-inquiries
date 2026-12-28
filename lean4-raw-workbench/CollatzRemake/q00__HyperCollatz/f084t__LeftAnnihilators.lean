import CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals

/-!
# Арифметический Критерий Левых Аннуляторов в Магме $\Sigma_K^0$ (`q00__HyperCollatz.f084t__LeftAnnihilators`)

Формально связывает наличие нулевых строк в абстрактной таблице $(\Sigma_K^0, \circ)$
с геометрией аффинных сдвигов $y \mapsto (c(x) + 3^{s(x)} \cdot y) \bmod 2^K$:
* `hyperStep_composite_mod`: точная формула выхода $H_K(x + 2^K \cdot y) \bmod 2^K = (c(x) + 3^{s(x)} \cdot y) \bmod 2^K$.
* `sink_zone_trap_implies_left_annihilator`: **Арифметический критерий левого аннулятора** —
  если для плитки $x$ при каждом упрямом $y \in \Sigma_K$ выполняется $2^K > 3^{s((c(x) + 3^{s(x)} y) \bmod 2^K)}$,
  то $x$ гарантированно обнуляет любое упрямое продолжение в Сток (`0`).
* `inspectAnnihilatorSpectrumByEnergy`: показывает точное распределение левых аннуляторов
  по энергетическим уровням $E_s$ для $K = 4 \dots 10$ (объясняя, почему почти весь нижний этаж
  $E_{s_{\min}}$ выгорает в нулевые строки).
-/

namespace CollatzRemake.q00__HyperCollatz.f084t__LeftAnnihilators

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals

/-- **Теорема 1 (Точная арифметика составного $2K$-битного перехода):**
    Для любой плитки $x < 2^K$ и любого множителя $y$ выполняется
    $$H_K(x + 2^K \cdot y) \bmod 2^K = \big(c(x) + 3^{s(x)} \cdot y\big) \bmod 2^K.$$ -/
theorem hyperStep_composite_mod (K x y : Nat) (hx : x < 2 ^ K) :
    (hyperStep K (x + (2 ^ K) * y)) % (2 ^ K) =
      ((evalWindow K x).1 + (3 ^ (evalWindow K x).2) * y) % (2 ^ K) := by
  dsimp only [hyperStep]
  have hmod : (x + (2 ^ K) * y) % (2 ^ K) = x := by
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hx
  have hdiv : (x + (2 ^ K) * y) / (2 ^ K) = y := by
    have hp : 2 ^ K > 0 := Nat.pow_pos (by decide)
    rw [Nat.add_mul_div_left x y hp, Nat.div_eq_of_lt hx]
    omega
  rw [hmod, hdiv]

/-- Предикат попадания остатка `z` в зону Стока $\mathcal{S}_K$ ($2^K > 3^{s(z)}$) -/
def IsInSinkZone (K z : Nat) : Prop :=
  (2 ^ K : Nat) > (3 ^ (evalWindow K (z % (2 ^ K))).2 : Nat)

/-- **Теорема 2 (Арифметический критерий левого аннулятора `sink_zone_trap_implies_left_annihilator`):**
    Пусть $x < 2^K$. Если для любой упрямой плитки $y < 2^K$ ($\neg \text{IsInSinkZone } K\; y$)
    аффинный образ $c(x) + 3^{s(x)} \cdot y$ попадает в зону Стока $\mathcal{S}_K$,
    то выход $H_K(x + 2^K \cdot y)$ **гарантированно попадает в Сток** (обнуляется в `0` в магме $\Sigma_K^0$)! -/
theorem sink_zone_trap_implies_left_annihilator (K x : Nat) (hx : x < 2 ^ K)
    (htrap : ∀ y : Nat, y < 2 ^ K → ¬ IsInSinkZone K y →
      IsInSinkZone K ((evalWindow K x).1 + (3 ^ (evalWindow K x).2) * y)) :
    ∀ y : Nat, y < 2 ^ K → ¬ IsInSinkZone K y →
      tileEnergy K (hyperStep K (x + (2 ^ K) * y)) = .sink := by
  intro y hy hstub
  have hs := htrap y hy hstub
  dsimp only [IsInSinkZone] at hs
  rw [← hyperStep_composite_mod K x y hx] at hs
  dsimp only [tileEnergy]
  simp [hs]

/-- Энергетический паспорт левых аннуляторов: разбивает все упрямые плитки $\Sigma_K$
    по уровням роста $s$ и показывает, какая доля каждого уровня $E_s$ является левыми аннуляторами! -/
def inspectAnnihilatorSpectrumByEnergy (K : Nat) : IO Unit := do
  let mod2 := 2 ^ K
  let totalOdd := 2 ^ (K - 1)
  let activeCols := ((List.range totalOdd).map (fun i => 2 * i + 1)).filter
    (fun y => !((2 ^ K : Nat) > (3 ^ (evalWindow K y).2 : Nat)))
  -- Проверяем условие левого аннулятора напрямую через арифметический критерий Теоремы 2:
  -- ∀ y ∈ activeCols, (c(x) + 3^{s(x)} * y) mod 2^K ∉ activeCols
  let isArithAnnihilator (x : Nat) : Bool :=
    let (cx, sx) := evalWindow K x
    activeCols.all fun y =>
      let z := (cx + (3 ^ sx) * y) % mod2
      !activeCols.contains z
  let annList := activeCols.filter isArithAnnihilator
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" АРИФМЕТИЧЕСКИЙ СПЕКТР ЛЕВЫХ АННУЛЯТОРОВ ПО УРОВНЯМ E_s (окно K = {K}, |Σ_{K}| = {activeCols.length})"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Всего левых аннуляторов (по Теореме 2): {annList.length} / {activeCols.length} ({if activeCols.isEmpty then 0 else (100 * annList.length) / activeCols.length}%)"
  for s in List.range (K + 1) do
    let lvlTiles := activeCols.filter (fun x => (evalWindow K x).2 == s)
    if !lvlTiles.isEmpty then
      let lvlAnn := lvlTiles.filter isArithAnnihilator
      -- Проверяем также, сколько аннуляторов на этом уровне имеют чётный сдвиг c(x)
      let evenShiftAnn := lvlAnn.filter (fun x => (evalWindow K x).1 % 2 == 0)
      IO.println s!"    └─▶ Уровень E_{s} (3^{s} > 2^{K}): всего {lvlTiles.length} плиток | левых аннуляторов = {lvlAnn.length} (из них с чётным выходом c(x) = {evenShiftAnn.length})"

def run : IO Unit := do
  for k in [4, 5, 6, 7, 8, 9, 10] do
    inspectAnnihilatorSpectrumByEnergy k

end CollatzRemake.q00__HyperCollatz.f084t__LeftAnnihilators
