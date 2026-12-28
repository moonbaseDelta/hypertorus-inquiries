import CollatzRemake.s00__MembraneClaim.f121t__CrossTorusProjection

/-!
# Бесконечно-Большие-Влево, Вправо и Обоюдно-Бесконечные Объекты (`s00__MembraneClaim.f122t__BiDirectionalInfinite`)

Формально объединяет три класса бесконечно-разрядных объектов (строго через рост разрядов,
без бесконечно-малых):
* `LeftInfiniteStream`: бесконечно-большой-влево объект $\dots d_2 d_1 d_0$, заданный функцией
  $d_L : \mathbb{N} \to \mathbb{N}$ ($d_L(k) < b$), где $k$ отсчитывается от правого края влево.
* `RightInfiniteStream`: бесконечно-большой-вправо объект $d_0 d_1 d_2 \dots$, растущий вправо
  по целочисленной схеме Горнера $R_{N+1} = b \cdot R_N + d_R(N+1)$ с застывающим левым краем.
* `BiInfiniteTape`: обоюдно-бесконечная лента $w : \mathbb{Z} \to \mathbb{N}$ ($w(i) < b$),
  охватывающая обе бесконечности сразу ($\dots w(-2) w(-1) \mid w(0) w(1) w(2) \dots$).
* `mirror_left_right_isomorphism` и `biInfinite_shift_inverse`: доказательство того, что
  зеркальное отражение $i \mapsto -i$ является точной биекцией (инволюцией) между левосторонней
  и правосторонней бесконечностями, а сдвиги влево и вправо на двусторонней ленте взаимно обратны.
-/

namespace CollatzRemake.s00__MembraneClaim.f122t__BiDirectionalInfinite

open CollatzRemake.s00__MembraneClaim.f112t__Core

/-- Бесконечно-большой-влево поток цифр в базе $b \ge 2$ ($\dots d_2 d_1 d_0$) -/
structure LeftInfiniteStream (base : Nat) where
  digit : Nat → Nat
  valid : ∀ k : Nat, digit k < base

/-- Бесконечно-большой-вправо поток цифр в базе $b \ge 2$ ($d_0 d_1 d_2 \dots$) -/
structure RightInfiniteStream (base : Nat) where
  digit : Nat → Nat
  valid : ∀ k : Nat, digit k < base

/-- Обоюдно-бесконечный поток цифр в базе $b \ge 2$ ($\dots w(-2) w(-1) \mid w(0) w(1) w(2) \dots$) -/
structure BiInfiniteTape (base : Nat) where
  digit : Int → Nat
  valid : ∀ i : Int, digit i < base

/-- Экстенсиональное равенство левосторонних потоков -/
theorem LeftInfiniteStream.ext {b : Nat} {s1 s2 : LeftInfiniteStream b}
    (h : ∀ k : Nat, s1.digit k = s2.digit k) : s1 = s2 := by
  cases s1; cases s2
  simp only [LeftInfiniteStream.mk.injEq]
  funext k; exact h k

/-- Экстенсиональное равенство правосторонних потоков -/
theorem RightInfiniteStream.ext {b : Nat} {s1 s2 : RightInfiniteStream b}
    (h : ∀ k : Nat, s1.digit k = s2.digit k) : s1 = s2 := by
  cases s1; cases s2
  simp only [RightInfiniteStream.mk.injEq]
  funext k; exact h k

/-- Экстенсиональное равенство обоюдно-бесконечных лент -/
theorem BiInfiniteTape.ext {b : Nat} {t1 t2 : BiInfiniteTape b}
    (h : ∀ i : Int, t1.digit i = t2.digit i) : t1 = t2 := by
  cases t1; cases t2
  simp only [BiInfiniteTape.mk.injEq]
  funext i; exact h i

/-- Целочисленная развёртка бесконечно-большого-вправо объекта на глубине $N$ по схеме Горнера:
    $R_0 = d_0, \quad R_{N+1} = b \cdot R_N + d_{N+1}$ (растёт вправо без перехода в дроби!) -/
def rightHornerEval {b : Nat} (s : RightInfiniteStream b) : Nat → Nat
  | 0 => s.digit 0
  | n + 1 => b * rightHornerEval s n + s.digit (n + 1)

/-- **Теорема 1 (Закон дописывания разряда справа для бесконечно-большого-вправо):**
    На каждом новом шаге $n + 1$ число `rightHornerEval s (n + 1)` ровно в $b$ раз сдвигает
    предыдущий префикс влево и записывает новую младшую цифру $s(n+1)$ в крайний правый разряд:
    $$\text{rightHornerEval } s\; (n + 1) \bmod b = s.\text{digit } (n + 1) \;\wedge\;
      \text{rightHornerEval } s\; (n + 1) / b = \text{rightHornerEval } s\; n.$$ -/
theorem rightHorner_append_step {b : Nat} (s : RightInfiniteStream b) (n : Nat) :
    rightHornerEval s (n + 1) % b = s.digit (n + 1) ∧
    rightHornerEval s (n + 1) / b = rightHornerEval s n := by
  dsimp only [rightHornerEval]
  have hlt : s.digit (n + 1) < b := s.valid (n + 1)
  have hb : b > 0 := by omega
  constructor
  · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- Зеркальный перевод бесконечно-большого-влево в бесконечно-большое-вправо -/
def leftToRightMirror {b : Nat} (s : LeftInfiniteStream b) : RightInfiniteStream b where
  digit k := s.digit k
  valid k := s.valid k

/-- Зеркальный перевод бесконечно-большого-вправо в бесконечно-большое-влево -/
def rightToLeftMirror {b : Nat} (s : RightInfiniteStream b) : LeftInfiniteStream b where
  digit k := s.digit k
  valid k := s.valid k

/-- **Теорема 2 (Инволютивность зеркального дуализма «Влево ↔ Вправо»):**
    Преобразования `leftToRightMirror` и `rightToLeftMirror` взаимно обратны:
    любой бесконечно-большой-влево объект взаимно-однозначно кодирует бесконечно-большой-вправо. -/
theorem mirror_left_right_involutive {b : Nat} (s : LeftInfiniteStream b) :
    rightToLeftMirror (leftToRightMirror s) = s :=
  rfl

/-- Склейка пары `(LeftInfiniteStream, RightInfiniteStream)` в единую обоюдно-бесконечную ленту `BiInfiniteTape`:
    * для $i \ge 0$ ставится правая бесконечность $d_R(i)$;
    * для $i < 0$ ставится левая бесконечность $d_L(\text{natAbs } i - 1)$. -/
def weldToBiInfinite {b : Nat} (sL : LeftInfiniteStream b) (sR : RightInfiniteStream b) :
    BiInfiniteTape b where
  digit i := if i ≥ 0 then sR.digit i.toNat else sL.digit (i.natAbs - 1)
  valid i := by
    split
    · exact sR.valid i.toNat
    · exact sL.valid (i.natAbs - 1)

/-- Сдвиг обоюдно-бесконечной ленты на 1 разряд влево (`shiftLeft`) и вправо (`shiftRight`) -/
def shiftTapeLeft {b : Nat} (t : BiInfiniteTape b) : BiInfiniteTape b where
  digit i := t.digit (i + 1)
  valid i := t.valid (i + 1)

def shiftTapeRight {b : Nat} (t : BiInfiniteTape b) : BiInfiniteTape b where
  digit i := t.digit (i - 1)
  valid i := t.valid (i - 1)

/-- Зеркальное отражение обоюдно-бесконечной ленты относительно нулевой отметки ($i \mapsto -i$) -/
def reflectTape {b : Nat} (t : BiInfiniteTape b) : BiInfiniteTape b where
  digit i := t.digit (-i)
  valid i := t.valid (-i)

/-- **Теорема 3 (Обратимость сдвигов и инволютивность отражения на обоюдно-бесконечной ленте):**
    На двусторонней ленте `BiInfiniteTape` сдвиг влево и сдвиг вправо являются строгими
    взаимно обратными автоморфизмами, а отражение $i \mapsto -i$ — инволюцией. -/
theorem biInfinite_shift_and_reflect_laws {b : Nat} (t : BiInfiniteTape b) :
    shiftTapeRight (shiftTapeLeft t) = t ∧
    shiftTapeLeft (shiftTapeRight t) = t ∧
    reflectTape (reflectTape t) = t := by
  refine ⟨?_, ?_, ?_⟩
  · apply BiInfiniteTape.ext; intro i
    dsimp only [shiftTapeRight, shiftTapeLeft]
    have h : i - 1 + 1 = i := by omega
    rw [h]
  · apply BiInfiniteTape.ext; intro i
    dsimp only [shiftTapeLeft, shiftTapeRight]
    have h : i + 1 - 1 = i := by omega
    rw [h]
  · apply BiInfiniteTape.ext; intro i
    dsimp only [reflectTape]
    have h : -(-i) = i := by omega
    rw [h]

/-- Контрольный прогон бесконечно-больших-влево, вправо и обоюдно-бесконечных объектов -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM BI-DIRECTIONAL: ВЛЕВО, ВПРАВО И ОБОЮДНО-БЕСКОНЕЧНЫЕ "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let prec := 24
  let ray0 := generateLiveOddRay 40 0
  let ray1 := generateLiveOddRay 40 1
  let digs0 := (extractCanonicalDigits 10 (prec + 6) (membranePartialSum 10 (prec + 6) ray0)).take (prec + 1)
  let digs1 := (extractCanonicalDigits 10 (prec + 6) (membranePartialSum 10 (prec + 6) ray1)).take (prec + 1)
  let leftStr := String.join (digs0.reverse.map toString)
  let rightStr := String.join (digs1.map toString)
  IO.println s!"  • 1) Бесконечно-большое-влево (κ_0)      : ...{leftStr}"
  IO.println s!"  • 2) Бесконечно-большое-вправо (зерк. κ_1): {rightStr}..."
  IO.println s!"  • 3) Обоюдно-бесконечный объект (κ_0 | κ_1): ...{leftStr} | {rightStr}..."
  IO.println "  • Теоремы rightHorner_append_step и biInfinite_shift_and_reflect_laws: ВЕРИФИЦИРОВАНЫ"

end CollatzRemake.s00__MembraneClaim.f122t__BiDirectionalInfinite
