import CollatzRemake.p15__Graph12_PermutohedronOrder.f062t__ScaleLowerBound

/-!
# Двумерная решётка изомасштабных деформаций $\ker(a, b) \subset \mathbb{Z}^4$ (`p17__Graph14_Crystallography.f068t__IsoscaleLattice`)

Исследует линейный оператор масштаба $\Sigma : \mathbb{Z}^4 \to \mathbb{Z}^2$, переводящий целочисленный
вектор намотки $\vec{c} = (c_B, c_R, c_{K_0}, c_{K_1})$ в показатели $(a, b)$ масштаба $M = 2^a / 3^b$:
* `scaleA4`, `scaleB4`: линейные формы $a(\vec{c}) = c_B + 2c_R + 3c_{K_0} + 2c_{K_1}$ и $b(\vec{c}) = c_B + c_R + c_{K_0}$.
* `axisE1`, `axisE2`: два фундаментальных базисных вектора ядра $\ker \Sigma$:
  - $\vec{e}_1 = (-1, +2, -1, 0)$ (резонансная ось $B \cdot K_0 \leftrightarrow R^2$, сохраняющая длину слова);
  - $\vec{e}_2 = (+2, -2, 0, +1)$ (ось масштабного сжатия $R^2 \leftrightarrow K_1 \cdot B^2$, сдвигающая длину слова на $+1$).
* `isoscale_kernel_exact_decomposition`: **Теорема о базисе изомасштабной решётки** —
  любой вектор $\Delta \vec{c} \in \mathbb{Z}^4$ сохраняет оба показателя $(a, b)$ тогда и только тогда,
  когда он является точной целочисленной линейной комбинацией $\Delta \vec{c} = u \cdot \vec{e}_1 + v \cdot \vec{e}_2$
  с координатами $u = -\Delta c_{K_0}$ и $v = \Delta c_{K_1}$.
-/

namespace CollatzRemake.p17__Graph14_Crystallography

/-- Целочисленный 4-вектор в пространстве намоток $(c_B, c_R, c_{K_0}, c_{K_1})$ -/
structure WindingVec4 where
  cB  : Int
  cR  : Int
  cK0 : Int
  cK1 : Int
  deriving DecidableEq, Repr

/-- Показатель степени двойки $a(\vec{c}) = c_B + 2c_R + 3c_{K_0} + 2c_{K_1}$ -/
def scaleA4 (v : WindingVec4) : Int :=
  v.cB + 2 * v.cR + 3 * v.cK0 + 2 * v.cK1

/-- Показатель степени тройки $b(\vec{c}) = c_B + c_R + c_{K_0}$ -/
def scaleB4 (v : WindingVec4) : Int :=
  v.cB + v.cR + v.cK0

/-- Изменение длины слова $\Delta L(\vec{c}) = c_B + c_R + c_{K_0} + c_{K_1}$ -/
def wordLenDelta4 (v : WindingVec4) : Int :=
  v.cB + v.cR + v.cK0 + v.cK1

/-- Сложение 4-векторов намотки -/
def addVec4 (u v : WindingVec4) : WindingVec4 :=
  { cB := u.cB + v.cB, cR := u.cR + v.cR, cK0 := u.cK0 + v.cK0, cK1 := u.cK1 + v.cK1 }

/-- Умножение 4-вектора на скаляр $k \in \mathbb{Z}$ -/
def smulVec4 (k : Int) (v : WindingVec4) : WindingVec4 :=
  { cB := k * v.cB, cR := k * v.cR, cK0 := k * v.cK0, cK1 := k * v.cK1 }

/-- **Фундаментальная ось I (`axisE1`):** $(-1, +2, -1, 0)$ — резонанс $B \cdot K_0 \leftrightarrow R^2$ ($\Delta L = 0$) -/
def axisE1 : WindingVec4 := { cB := -1, cR := 2, cK0 := -1, cK1 := 0 }

/-- **Фундаментальная ось II (`axisE2`):** $(+2, -2, 0, +1)$ — резонанс $R^2 \leftrightarrow K_1 \cdot B^2$ ($\Delta L = +1$) -/
def axisE2 : WindingVec4 := { cB := 2, cR := -2, cK0 := 0, cK1 := 1 }

/-- Ось I лежит в ядре оператора масштаба и сохраняет длину слова -/
theorem axisE1_in_kernel :
    scaleA4 axisE1 = 0 ∧ scaleB4 axisE1 = 0 ∧ wordLenDelta4 axisE1 = 0 := by
  decide

/-- Ось II лежит в ядре оператора масштаба и сдвигает длину слова на $+1$ -/
theorem axisE2_in_kernel :
    scaleA4 axisE2 = 0 ∧ scaleB4 axisE2 = 0 ∧ wordLenDelta4 axisE2 = 1 := by
  decide

/-- **теорема о базисе двумерной решётки изомасштабных деформаций (`isoscale_kernel_exact_decomposition`):**
    Вектор $\Delta \vec{c} \in \mathbb{Z}^4$ лежит в ядре $\ker(a, b)$ (то есть $a(\Delta\vec{c}) = 0 \land b(\Delta\vec{c}) = 0$)
    тогда и только тогда, когда он однозначно разлагается по базису $(\vec{e}_1, \vec{e}_2)$:
    $$\Delta \vec{c} = (-\Delta c_{K_0}) \cdot \vec{e}_1 + (\Delta c_{K_1}) \cdot \vec{e}_2.$$ -/
theorem isoscale_kernel_exact_decomposition (d : WindingVec4) :
    (scaleA4 d = 0 ∧ scaleB4 d = 0) ↔
      d = addVec4 (smulVec4 (-d.cK0) axisE1) (smulVec4 d.cK1 axisE2) := by
  constructor
  · rintro ⟨ha, hb⟩
    dsimp only [scaleA4, scaleB4] at ha hb
    dsimp only [addVec4, smulVec4, axisE1, axisE2]
    cases d
    dsimp only at ha hb ⊢
    congr 1 <;> omega
  · intro heq
    rw [heq]
    dsimp only [scaleA4, scaleB4, addVec4, smulVec4, axisE1, axisE2]
    omega

/-- **Следствие о сдвиге длины слова вдоль изомасштабной решётки (`isoscale_len_shift`):**
    При любом переходе между двумя пермутоэдрами с одинаковым мультипликативным масштабом $2^a / 3^b$
    разность длин слов равна разности числа букв $K_1$: $\Delta L = \Delta c_{K_1}$. -/
theorem isoscale_len_shift (d : WindingVec4) (ha : scaleA4 d = 0) (hb : scaleB4 d = 0) :
    wordLenDelta4 d = d.cK1 := by
  dsimp only [scaleA4, scaleB4, wordLenDelta4] at ha hb ⊢
  omega

end CollatzRemake.p17__Graph14_Crystallography
