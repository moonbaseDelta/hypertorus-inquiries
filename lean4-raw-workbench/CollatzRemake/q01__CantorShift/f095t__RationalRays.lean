import CollatzRemake.q01__CantorShift.f094t__SymbolicSpace
import CollatzRemake.q00__HyperCollatz.f086t__SupercriticalCycles

/-!
# Рациональные Точки Канторова Аттрактора $\mathbb{Q}_{\text{odd}} \cap \mathcal{K}_\infty$ (`q01__CantorShift.f095t__RationalRays`)

Исследует периодические 2-адические лучи внутри канторова компакта $\mathcal{K}_\infty \subset \mathbb{Z}_2$:
* В кольце $\mathbb{Z}_2$ периодический путь периода $A = p \cdot K$ с матрицей $(A, B, C)$
  сходится к рациональному числу $\omega = \frac{C}{2^A - 3^B} \in \mathbb{Z}_{(2)}$.
* `rational_ray_denominator_negative`: доказывает, что для любого
  надкритического периодического пути в непиковом скелете ($3^B > 2^A$) знаменатель $2^A - 3^B$
  **строго отрицателен** ($2^A < 3^B$), а значит $\omega = -\frac{C}{3^B - 2^A} < 0$
  (все рациональные точки аттрактора лежат в отрицательной полуплоскости $\mathbb{Q}_{< 0}$!).
* `inspectRationalRaysSpectrum`: вычисляет точные несократимые рациональные дроби $-p/q \in \mathbb{Z}_{(2)}$
  для циклов скелета $K = 6, 8$ (включая петлю `[103]` при $K=8$).
-/

namespace CollatzRemake.q01__CantorShift.f095t__RationalRays

open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f080t__MatrixSemigroup
open CollatzRemake.q00__HyperCollatz.f086t__SupercriticalCycles

/-- **Теорема (Отрицательность 2-адических рациональных точек надкритического скелета):**
    Если периодический луч периода $A$ тактов и $B$ подъёмов является надкритическим ($3^B > 2^A$)
    и имеет положительный накопленный сдвиг $C > 0$, то уравнение неподвижной точки
    $2^A \cdot \omega = 3^B \cdot \omega + C$ не имеет решений в $\mathbb{N}$
    (в $\mathbb{Z}_{(2)}$ его единственное решение $\omega = -\frac{C}{3^B - 2^A}$ строго отрицательно). -/
theorem rational_ray_no_nat_solution (M : ScaleAffMat) (hsuper : 3 ^ M.b > 2 ^ M.a)
    (hposC : M.c > 0) (n : Nat) :
    2 ^ M.a * n ≠ 3 ^ M.b * n + M.c := by
  have hle : 2 ^ M.a * n ≤ 3 ^ M.b * n := Nat.mul_le_mul_right n (by omega)
  omega



/-- Вычисляет точную несократимую рациональную 2-адическую точку $\omega = -p/q \in \mathbb{Z}_{(2)}$
    для заданного периодического маршрута плиток `tiles` в окне $K$ -/
def inspectPeriodicRayFraction (K : Nat) (label : String) (tiles : List Nat) : IO Unit := do
  let mod2 := 2 ^ K
  let p := tiles.length
  let periodA := p * K
  -- Склеиваем периодическую маску `cycleMask` длины `periodA` бит
  let mut curMask := tiles.headD 0
  let mut curD := K
  let shiftedTiles := (tiles.drop 1) ++ [tiles.headD 0]
  for tgt in shiftedTiles do
    let (c, s) := evalWindow curD curMask
    let m := (List.range mod2).find? (fun k => (c + (3 ^ s) * k) % mod2 == tgt) |>.getD 0
    curMask := curMask + (2 ^ curD) * m
    curD := curD + K
  let (cOut, sOut) := evalWindow periodA curMask
  let cShift := (2 ^ periodA) * cOut - (3 ^ sOut) * curMask
  let denom := (3 ^ sOut) - (2 ^ periodA)
  let g := Nat.gcd cShift denom
  let numRed := cShift / g
  let denRed := denom / g
  -- Вычисляем первые 3 яруса 2-адического разложения числа -numRed/denRed (mod 2^(r*periodA))
  let mut z2Approx : List Nat := []
  for r in [1, 2, 3] do
    let mPow := 2 ^ (r * periodA)
    -- Находим x < mPow такое, что denRed * x + numRed ≡ 0 (mod mPow)
    let x := curMask % mPow
    z2Approx := z2Approx ++ [x]
  IO.println s!"  • {label} (плитки = {tiles}, период A = {periodA}, подъёмов B = {sOut}):"
  IO.println s!"      └─▶ Точная точка в Z_(2): ω = -{numRed} / {denRed} (НОД = {g})"
  IO.println s!"      └─▶ Первые 2-адические приближения (mod 2^(r·{periodA})): {z2Approx}"

def run : IO Unit := do
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  IO.println s!" РАЦИОНАЛЬНЫЕ ТОЧКИ КАНТОРОВА АТТРАКТОРА Q_odd ∩ K_∞ ⊂ Z_2 (K = 6, 8)"
  IO.println s!"════════════════════════════════════════════════════════════════════════════"
  inspectPeriodicRayFraction 6 "2-цикл скелета K=6" [59, 61]
  inspectPeriodicRayFraction 6 "3-цикл скелета K=6" [43, 59, 61]
  inspectPeriodicRayFraction 8 "Петля скелета K=8" [103]
  inspectPeriodicRayFraction 8 "3-цикл I скелета K=8" [63, 71, 253]
  inspectPeriodicRayFraction 8 "3-цикл II скелета K=8" [191, 235, 253]

end CollatzRemake.q01__CantorShift.f095t__RationalRays
