import CollatzRemake.q01__CantorShift.f095t__RationalRays

/-!
# Жёсткие Конечные Пробы на Канторовом Аттракторе (`q01__CantorShift.f096t__HardProbes`)

Ставит три точных, неасимптотических вычислительных эксперимента на скелете $\mathcal{K}_\infty$:
1. **Проба 1 (Жесткое ультраметрическое расхождение):** измеряет точное падение 2-адической
   точности $v_2(|H_K^t(x) - H_K^t(y)|) = v_2(|x - y|) - t \cdot K$ при имитации рационального
   цикла $\omega = -2579 / 1931$ ($K = 8$).
2. **Проба 2 (Гетероклинические мосты между циклами $K = 8$):** перечисляет все точные
   переходы между 4 рациональными циклами непикового скелета $K = 8$ и их 2-адическую стоимость.
3. **Проба 3 (Каталог разрешённых 3-грамм скелета $K = 8$):** из $11^3 = 1331$ комбинаций
   изолирует точное множество допустимых троек $(u, v, w)$ в символическом подшифте.
-/

namespace CollatzRemake.q01__CantorShift.f096t__HardProbes

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f081t__CycleBurnout
open CollatzRemake.q00__HyperCollatz.f082t__MagmaIdeals
open CollatzRemake.q00__HyperCollatz.f083t__RadicalPruning

/-- Точное 2-адическое нормирование $v_2(n)$ для $n > 0$ -/
private def exactV2 (n : Nat) : Nat :=
  let rec go (x acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc

    | f + 1 => if x == 0 || x % 2 == 1 then acc else go (x / 2) (acc + 1) f
  go n 0 10000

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

/-- **ПРОБА 1:** Жесткое ультраметрическое расхождение двух орбит в одном 32-битном цилиндре ($K=8$, петля `103`).
    Строит точное приближение $y$ к рациональной дроби $\omega = -2579/1931$ на 40 битах
    и возмущённое число $x = y + 2^{32}$, совпадающее с $y$ на первых 32 битах! -/
def probeCylinderDivergence : IO Unit := do
  let K := 8
  -- Находим точное 40-битное приближение y к дроби -2579 / 1931 (1931 * y + 2579 ≡ 0 mod 2^40)
  let rec liftZ2 (curD curY : Nat) : Nat :=
    if curD ≥ 40 then curY
    else
      let nextD := curD + 8
      let m := (List.range 256).find? (fun k =>
        (1931 * (curY + (2 ^ curD) * k) + 2579) % (2 ^ nextD) == 0) |>.getD 0
      liftZ2 nextD (curY + (2 ^ curD) * m)
  let y := liftZ2 0 0
  let x := y + (2 ^ 32) -- возмущение ровно в 33-м бите: v_2(|x - y|) = 32!
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ПРОБА 1: ЖЁСТКОЕ УЛЬТРАМЕТРИЧЕСКОЕ РАСХОЖДЕНИЕ В ЦИЛИНДРЕ (K = 8, ω = -2579/1931)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Эталон y (40 бит) = {y} | Возмущённый x = y + 2^32 = {x}"
  let mut curX := x
  let mut curY := y
  for t in List.range 6 do
    let dist := natDist curX curY
    let v2d := exactV2 dist
    IO.println s!"  [Шаг t = {t}] x mod 256 = {curX % 256} | y mod 256 = {curY % 256} │ v_2(|x - y|) = {v2d} │ |x - y| = {dist}"
    curX := hyperStep K curX
    curY := hyperStep K curY

/-- **ПРОБА 2:** Поиск всех жёстких гетероклинических переходов (мостиков) между 4 циклами скелета $K = 8$ -/
def probeHeteroclinicSwitches : IO Unit := do
  let K := 8
  let mod2 := 256
  let cycles : List (String × List Nat) := [
    ("C1_петля[103]", [103]),
    ("C2_3цикл[63,71,253]", [63, 71, 253]),
    ("C3_3цикл[191,235,253]", [191, 235, 253]),
    ("C4_4цикл[63,233,235,253]", [63, 233, 235, 253])
  ]
  IO.println s!"\n════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ПРОБА 2: ЖЁСТКИЕ ГЕТЕРОКЛИНИЧЕСКИЕ МОСТЫ МЕЖДУ 4 ЦИКЛАМИ СКЕЛЕТА K = 8"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  for (nameA, nodesA) in cycles do
    for (nameB, nodesB) in cycles do
      if nameA != nameB then
        -- Ищем прямой одношаговый мост u ∈ A -> v ∈ B через минимальный множитель m < 256
        let mut bridges : List String := []
        for u in nodesA do
          let (c, s) := evalWindow K u
          for v in nodesB do
            -- Существует ли m < 256 такое, что (c + 3^s * m) mod 256 = v? (Всегда да, ровно одно!)
            -- Проверяем, лежит ли (u + 256 * m) в зоне упрямых 16-битных пар (3^{s2} > 2^16)!
            let m := (List.range mod2).find? (fun k => (c + (3 ^ s) * k) % mod2 == v) |>.getD 0
            let (_, s16) := evalWindow 16 (u + mod2 * m)
            if (3 ^ s16 : Nat) > (2 ^ 16 : Nat) then
              bridges := bridges ++ [s!"{u}──(m={m}, s16={s16})──▶{v}"]
        IO.println s!"  • {nameA}  ==>  {nameB}: жёстких мостов (3^s16 > 2^16) = {bridges.length}"
        for b in bridges.take 3 do
          IO.println s!"      └─▶ {b}"

/-- **ПРОБА 3:** Точный каталог разрешённых 3-грамм `(u, v, w)` в символическом подшифте $K = 8$ -/
def probeAllowedThreeGrams : IO Unit := do
  let K := 8
  let mod2 := 256
  let skel := getNonPeakSkel K
  let mut totalTriples : Nat := 0
  let mut validTriples : Nat := 0
  for u in skel do
    let (cu, su) := evalWindow K u
    for v in skel do
      let m1 := (List.range mod2).find? (fun k => (cu + (3 ^ su) * k) % mod2 == v) |>.getD 0
      let y16 := u + mod2 * m1
      let (c16, s16) := evalWindow 16 y16
      if (3 ^ s16 : Nat) > (2 ^ 16 : Nat) then
        for w in skel do
          totalTriples := totalTriples + 1
          let m2 := (List.range mod2).find? (fun k => (c16 + (3 ^ s16) * k) % mod2 == w) |>.getD 0
          let y24 := y16 + (2 ^ 16) * m2
          let (_, s24) := evalWindow 24 y24
          if (3 ^ s24 : Nat) > (2 ^ 24 : Nat) then
            validTriples := validTriples + 1
  IO.println s!"\n════════════════════════════════════════════════════════════════════════════"
  IO.println s!" ПРОБА 3: ЖЁСТКИЕ ЗАПРЕТЫ 3-ГРАММ В ПОДШИФТЕ K = 8 (из {skel.length}^3 = {skel.length ^ 3} троек)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!"  • Разрешённых 2-грамм (3^s16 > 2^16): {totalTriples / skel.length} / {skel.length * skel.length}"
  IO.println s!"  • Разрешённых 3-грамм (3^s24 > 2^24): {validTriples} / {skel.length ^ 3}"

def run : IO Unit := do
  probeCylinderDivergence
  probeHeteroclinicSwitches
  probeAllowedThreeGrams

end CollatzRemake.q01__CantorShift.f096t__HardProbes
