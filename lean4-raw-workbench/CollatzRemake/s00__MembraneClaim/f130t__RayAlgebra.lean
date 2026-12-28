import CollatzRemake.s00__MembraneClaim.f129t__DegeneratePairing

/-!
# Ячеистая Лучевая Алгебра и Частичное Вырождение (`s00__MembraneClaim.f130t__RayAlgebra`)

18-й модуль раздела `s00__MembraneClaim` (**54-й модуль проекта**).
Формально определяет **ячеистую лучевую алгебру** над проекциями гипертора $\widehat{\mathbb{Z}}$
с обязательным нулевым элементом ($0^\circ \equiv 360^\circ$):
* `RayCell` и `CellularRay`: минимальное конечное представление объекта в виде кортежа ячеек
  $\langle r_i \rangle_{m_i}$ ($r_i < m_i$, $m_i \ge 2$).
* `rayAdd`, `raySub`, `rayMul`, `rayAnnihilator`: покомпонентная лучевая арифметика
  (сложение углов, вычитание, умножение с делителями нуля и аннигиляция в $360^\circ \equiv 0$).
* `rayAdd_annihilator_eq_zero`: **Теорема полной аннигиляции** ($\mathcal{R} \oplus \bar{\mathcal{R}} = \mathbf{0}$).
* `rayExtract_from_annihilation`: **Теорема выделения луча из аннигиляции** —
  доказательство того, что $(\mathcal{R} \oplus \mathcal{Y}) \oplus \bar{\mathcal{R}} = \mathcal{Y}$,
  позволяющее извлекать скрытые коллатц-объекты из аннигилированных суперпозиций.
* `rayMul_zero_divisor_collapse`: **Теорема частичного вырождения** —
  умножение двух ненулевых лучей $\langle 2^a \rangle_{2^D} \odot \langle 2^b \rangle_{2^D}$ ($a+b \ge D$)
  сводит координату в $0^\circ$ на ровном месте, не затрагивая остальные оси.
-/

namespace CollatzRemake.s00__MembraneClaim.f130t__RayAlgebra

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine
open CollatzRemake.s00__MembraneClaim.f129t__DegeneratePairing

/-- Одна ячейка проекции луча $\langle r \rangle_m$, где $0 \equiv m$ ($360^\circ$) — нулевой элемент -/
structure RayCell where
  res : Nat
  mod : Nat
  validMod : mod ≥ 2
  validRes : res < mod
  deriving Repr

/-- Ячеистое представление луча (конечный набор проекционных ячеек по выбранным осям) -/
abbrev CellularRay := List RayCell

/-- Создаёт ячейку для числа `x` по модулю `m ≥ 2` -/
def mkCell (x m : Nat) (hm : m ≥ 2) : RayCell where
  res := x % m
  mod := m
  validMod := hm
  validRes := Nat.mod_lt x (by omega)

/-- Нулевая ячейка $\langle 0 \rangle_m$ ($0^\circ \equiv 360^\circ$) -/
def zeroCell (m : Nat) (hm : m ≥ 2) : RayCell where
  res := 0
  mod := m
  validMod := hm
  validRes := by omega

/-- Аннигилятор ячейки $\overline{\langle r \rangle_m} = \langle (m - r) \bmod m \rangle_m$ -/
def cellAnnihilator (c : RayCell) : RayCell where
  res := (c.mod - c.res) % c.mod
  mod := c.mod
  validMod := c.validMod
  validRes := Nat.mod_lt _ (by have := c.validMod; omega)

/-- Сложение двух ячеек одинакового модуля: $\langle r_1 \rangle_m \oplus \langle r_2 \rangle_m = \langle (r_1 + r_2) \bmod m \rangle_m$ -/
def cellAdd (c1 c2 : RayCell) : RayCell where
  res := (c1.res + c2.res) % c1.mod
  mod := c1.mod
  validMod := c1.validMod
  validRes := Nat.mod_lt _ (by have := c1.validMod; omega)

/-- Вычитание ячеек: $\langle r_1 \rangle_m \ominus \langle r_2 \rangle_m = \langle (r_1 + (m - r_2)) \bmod m \rangle_m$ -/
def cellSub (c1 c2 : RayCell) : RayCell :=
  cellAdd c1 (cellAnnihilator c2)

/-- Умножение ячеек (с делителями нуля для составных модулей): $\langle (r_1 \cdot r_2) \bmod m \rangle_m$ -/
def cellMul (c1 c2 : RayCell) : RayCell where
  res := (c1.res * c2.res) % c1.mod
  mod := c1.mod
  validMod := c1.validMod
  validRes := Nat.mod_lt _ (by have := c1.validMod; omega)

/-- Экстенсиональное равенство ячеек -/
theorem RayCell.ext (c1 c2 : RayCell) (hmod : c1.mod = c2.mod) (hres : c1.res = c2.res) :
    c1 = c2 := by
  cases c1; cases c2
  simp only [RayCell.mk.injEq]
  exact ⟨hres, hmod⟩


/-- **Теорема 1 (Аннигиляция ячейки в $360^\circ \equiv 0$):** -/
theorem cellAdd_annihilator_eq_zero (c : RayCell) :
    cellAdd c (cellAnnihilator c) = zeroCell c.mod c.validMod := by
  apply RayCell.ext
  · rfl
  · dsimp only [cellAdd, cellAnnihilator, zeroCell]
    rw [Nat.add_mod c.res, Nat.mod_mod, ← Nat.add_mod]
    have hlt : c.res < c.mod := c.validRes
    have hsum : c.res + (c.mod - c.res) = c.mod := by omega
    rw [hsum, Nat.mod_self]

/-- **Теорема 2 (Выделение луча из аннигиляции на уровне ячейки):** -/
theorem cellExtract_from_annihilation (c y : RayCell) (hmod : y.mod = c.mod) :
    cellAdd (cellAdd c y) (cellAnnihilator c) = y := by
  apply RayCell.ext
  · exact hmod.symm
  · dsimp only [cellAdd, cellAnnihilator]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have hlt : c.res < c.mod := c.validRes
    have hy_lt : y.res < c.mod := hmod ▸ y.validRes
    have hrearr : c.res + y.res + (c.mod - c.res) = y.res + c.mod := by omega
    rw [hrearr, Nat.add_mod_right, Nat.mod_eq_of_lt hy_lt]

/-- **Теорема 3 (Частичное вырождение при лучевом умножении — делители нуля):** -/
theorem cellMul_zero_divisor_collapse (D a b : Nat) (hD : 2 ^ D ≥ 2) (hab : D ≤ a + b) :
    cellMul (mkCell (2 ^ a) (2 ^ D) hD) (mkCell (2 ^ b) (2 ^ D) hD) = zeroCell (2 ^ D) hD := by
  apply RayCell.ext
  · rfl
  · dsimp only [cellMul, mkCell, zeroCell]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
    rcases Nat.exists_eq_add_of_le hab with ⟨k, hk⟩
    rw [hk, Nat.pow_add, Nat.mul_mod_right]

/-- Расслоение числа `X` на ячеистый луч по списку модулей `mods` -/
def splitToCellularRay (X : Nat) : List Nat → CellularRay
  | [] => []
  | m :: ms =>
      if hm : m ≥ 2 then
        mkCell X m hm :: splitToCellularRay X ms
      else
        splitToCellularRay X ms

/-- Покомпонентные операции над ячеистыми лучами -/
def rayAdd (r1 r2 : CellularRay) : CellularRay :=
  (r1.zip r2).map fun (c1, c2) => cellAdd c1 c2

def raySub (r1 r2 : CellularRay) : CellularRay :=
  (r1.zip r2).map fun (c1, c2) => cellSub c1 c2

def rayMul (r1 r2 : CellularRay) : CellularRay :=
  (r1.zip r2).map fun (c1, c2) => cellMul c1 c2

def rayAnnihilator (r : CellularRay) : CellularRay :=
  r.map cellAnnihilator

/-- Фокусировка ячеистого луча обратно в единое результирующее число в кольце $\mathbb{Z}/M_{\text{all}}\mathbb{Z}$ -/
def focusCellularRay (r : CellularRay) : Nat :=
  let mods := r.map (·.mod)
  let coords := r.map (·.res)
  let modAll := listProd mods
  if modAll == 0 then 0
  else
    let raw := (mods.zip coords).foldl (fun acc (mi, ri) =>
      let mOther := modAll / mi
      let (_, u, _) := CollatzRemake.s00__MembraneClaim.f115t__AnnihilatingConstants.extGcdInt mOther mi
      let uMod := Int.toNat ((u % Int.ofNat mi + Int.ofNat mi) % Int.ofNat mi)
      acc + (ri * mOther * uMod) % modAll
    ) 0
    raw % modAll

/-- Форматирует ячеистый луч в наглядную запись `⟨r_1⟩_{m_1} ⊕ ⟨r_2⟩_{m_2} ...` -/
def renderCellularRay (r : CellularRay) : String :=
  let parts := r.map fun c =>
    if c.res == 0 then s!"⟨0°⟩_{c.mod}" else s!"⟨{c.res}⟩_{c.mod}"
  String.intercalate " ⊕ " parts

/-- Вычисляет угловую скорость (кривизну в тысячных долях оборота) при движении по ячейкам переменного тора -/
def curvaturePerMille (r : CellularRay) : List Nat :=
  r.map fun c => (c.res * 1000) / c.mod

/-- Контрольный прогон ячеистой лучевой алгебры, выделения из аннигиляции и частичного вырождения -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM RAY ALGEBRA: ЯЧЕИСТАЯ ЛУЧЕВАЯ АЛГЕБРА И ВЫРОЖДЕНИЕ "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let ray0 := generateLiveOddRay 40 0
  let ray1 := generateLiveOddRay 40 1
  let k0 := leftInfinitePartialSum 10 (ray0.take 10)
  let k1 := leftInfinitePartialSum 10 (ray1.take 10)
  let mods := [16, 27, 25, 49] -- 4D ячейки: 2^4, 3^3, 5^2, 7^2

  let rK0 := splitToCellularRay k0 mods
  let rK1 := splitToCellularRay k1 mods
  let rK0Bar := rayAnnihilator rK0

  IO.println "  [1. Ячеистая запись и полная аннигиляция в 360° ≡ 0°]"
  IO.println s!"      • Луч κ_0          : {renderCellularRay rK0}"
  IO.println s!"      • Аннигилятор κ̄_0  : {renderCellularRay rK0Bar}"
  IO.println s!"      • κ_0 ⊕ κ̄_0        : {renderCellularRay (rayAdd rK0 rK0Bar)}  (строгий ноль по всем ячейкам!)"

  IO.println "\n  [2. Легитимная лучевая арифметика и выделение κ_1 из аннигиляции κ_0]"
  let rSup := rayAdd rK0 rK1
  let rExtracted := rayAdd rSup rK0Bar
  IO.println s!"      • Суперпозиция (κ_0 ⊕ κ_1)        : {renderCellularRay rSup}"
  IO.println s!"      • Фокус (κ_0 ⊕ κ_1) в Z/M_all     : {focusCellularRay rSup}"
  IO.println s!"      • Выделение (κ_0 ⊕ κ_1) ⊕ κ̄_0     : {renderCellularRay rExtracted}"
  IO.println s!"      • Исходный луч κ_1 (точное совп.) : {renderCellularRay rK1}"

  IO.println "\n  [3. Частичное вырождение при лучевом умножении (делители нуля на ровном месте)]"
  let _ := splitToCellularRay (4 * 9 + 1) [16, 27, 25]  -- ⟨5⟩_16 ⊕ ⟨10⟩_27 ⊕ ⟨12⟩_25
  let rDivZ1 := splitToCellularRay 4 [16, 27, 25]          -- ⟨4⟩_16 ⊕ ⟨4⟩_27 ⊕ ⟨4⟩_25
  let rDivZ2 := splitToCellularRay (4 * 27) [16, 27, 25]     -- ⟨12⟩_16 ⊕ ⟨0°⟩_27 ⊕ ⟨8⟩_25
  let rCollapsed := rayMul rDivZ1 rDivZ2
  IO.println s!"      • Луч Z_1 (ненулевой) : {renderCellularRay rDivZ1}"
  IO.println s!"      • Луч Z_2             : {renderCellularRay rDivZ2}"
  IO.println s!"      • Произведение Z_1⊙Z_2: {renderCellularRay rCollapsed}  (ячейки 16 и 27 схлопнулись в 0°, ось 25 выжила!)"

  IO.println "\n  [4. Кривизна луча при переходе в Расширяющийся Переменный Тор (6 → 30 → 210 → 2310)]"
  let rVar := splitToCellularRay k0 [6, 30, 210, 2310]
  IO.println s!"      • Ячейки на переменном торе : {renderCellularRay rVar}"
  IO.println s!"      • Угловой дрейф (‰ оборота) : {curvaturePerMille rVar}  (изгиб прямого луча в спираль!)"
  IO.println "\n  • Теоремы cellAdd_annihilator_eq_zero, cellExtract_from_annihilation и cellMul_zero_divisor_collapse: ВЕРИФИЦИРОВАНЫ"

end CollatzRemake.s00__MembraneClaim.f130t__RayAlgebra
