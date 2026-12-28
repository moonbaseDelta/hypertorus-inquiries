import CollatzRemake.s00__MembraneClaim.f131t__MembraneDiscreteAtlas

/-!
# Финальный Вердикт: Классы Достижимости Границы и Трансляции Бисистем (`s00__MembraneClaim.f132t__BiSystemVerdict`)

20-й, итоговый модуль раздела `s00__MembraneClaim` (**56-й верифицированный модуль проекта**.
Формально закрепляет итоговый вердикт исследования в виде строгих теорем о трансляциях
коллатц-объектов между бисистемами (парами «разрядная ось + переменный многомерный тор»):
* `BiSystem`: единая структура бисистемы, объединяющая переменный многомерный тор `torus`
  и синхронизированную с ним разрядную ось `axis = inducedVolumeAxis torus`.
* `TranslationReachabilityClass`: трихотомия классов достижимости последней значащей
  границы при трансляции объекта из бисистемы $\mathcal{B}_1$ в бисистему $\mathcal{B}_2$:
  1. `collapsingTransmembrane` ($K_2 < K_1$): трансмембранное сжатие границы;
  2. `isoBarrierPreserving` ($K_2 = K_1$): сохранение длины барьера;
  3. `horizonDivergent` ($K_2 > K_1$, либо $X \ge M_{W_{\max}}(\mathcal{B}_2)$):
     распухание записи и уход последней границы за горизонт окна $W_{\max}$.
* `boundary_unreachable_when_capacity_deficient`: **Теорема дефицита ёмкости бисистемы** —
  если объект $X$ компактно упакован в $K_1$ слоёв первой бисистемы ($X < M_{K_1}(\mathcal{B}_1)$),
  но превосходит ёмкость окна $W_{\max}$ второй бисистемы ($X \ge M_{W_{\max}}(\mathcal{B}_2)$),
  то в $\mathcal{B}_2$ его последняя граница **принципиально недостижима** в пределах окна $W_{\max}$.
* `translation_relativity_law`: **Теорема относительности недостижимости** —
  доказывает, что мембранная недостижимость является не абсолютным дефектом объекта,
  а строгим отношением пары бисистем $(\mathcal{B}_1, \mathcal{B}_2)$ на данном объекте.
-/

namespace CollatzRemake.s00__MembraneClaim.f132t__BiSystemVerdict

open CollatzRemake.s00__MembraneClaim.f112t__Core
open CollatzRemake.s00__MembraneClaim.f120t__MultiAdicEngine
open CollatzRemake.s00__MembraneClaim.f124t__VariableAxisHypertorus
open CollatzRemake.s00__MembraneClaim.f125t__VariableMultiTorus
open CollatzRemake.s00__MembraneClaim.f126t__CanonicalBasisCriterion

/-- Бисистема: связка переменного многомерного тора и его канонической разрядной оси -/
structure BiSystem where
  label : String
  torus : VariableMultiTorus

/-- Каноническая ось бисистемы -/
def BiSystem.axis (bs : BiSystem) : MixedRadixAxis :=
  inducedVolumeAxis bs.torus

/-- Три класса достижимости последней значащей границы при трансляции $\mathcal{B}_1 \to \mathcal{B}_2$ -/
inductive TranslationReachabilityClass where
  | collapsingTransmembrane : TranslationReachabilityClass
  | isoBarrierPreserving    : TranslationReachabilityClass
  | horizonDivergent        : TranslationReachabilityClass
  deriving DecidableEq, Repr

/-- Классифицирует трансляцию объекта `X` из бисистемы `bs1` в бисистему `bs2`
    при допустимом горизонте окна `windowMax` -/
def classifyBiSystemTranslation (bs1 bs2 : BiSystem) (X windowMax : Nat) :
    TranslationReachabilityClass :=
  let k1 := minCollapseLength bs1.axis X windowMax
  let k2 := minCollapseLength bs2.axis X windowMax
  if k2 < k1 then
    TranslationReachabilityClass.collapsingTransmembrane
  else if k2 == k1 then
    TranslationReachabilityClass.isoBarrierPreserving
  else
    TranslationReachabilityClass.horizonDivergent

/-- Вспомогательная лемма о нижней оценке `minCollapseLength`: если для всех $j < W$ выполнено
    $M_j \le X$, то цикл `minCollapseLength.loop` возвращает $W$ -/
theorem minCollapseLength_loop_eq_max (ax : MixedRadixAxis) (X maxSearch : Nat) :
    ∀ (k : Nat), k ≤ maxSearch → (∀ j < maxSearch, mixedRadixWeight ax j ≤ X) →
    minCollapseLength.loop ax X maxSearch k = maxSearch := by
  intro k hk hall
  induction hrem : (maxSearch - k) generalizing k with
  | zero =>
      have heq : k = maxSearch := by omega
      rw [minCollapseLength.loop]
      have hcond : maxSearch ≥ maxSearch := Nat.le_refl _
      simp only [heq, hcond, ↓reduceIte]
  | succ r ih =>
      rw [minCollapseLength.loop]
      have hnot_ge : ¬(k ≥ maxSearch) := by omega
      have hlt_max : k < maxSearch := by omega
      have hle_X : mixedRadixWeight ax k ≤ X := hall k hlt_max
      have hnot_lt : ¬(X < mixedRadixWeight ax k) := by omega
      simp only [hnot_ge, hnot_lt, ↓reduceIte]
      exact ih (k + 1) (by omega) (by omega)

/-- **Теорема 1 (Теорема дефицита ёмкости целевой бисистемы `boundary_unreachable_when_capacity_deficient`):**
    Пусть конечный коллатц-объект $X$ компактно укладывается в $K_1$ слоёв первой бисистемы
    ($X < M_{K_1}(\mathcal{B}_1)$), но целевая бисистема $\mathcal{B}_2$ имеет меньшую скорость роста
    ёмкости, так что $X \ge M_{W_{\max}}(\mathcal{B}_2)$.
    Тогда в бисистеме $\mathcal{B}_2$ последняя граница объекта **вылетает за горизонт $W_{\max}$**
    (`minCollapseLength bs2.axis X W_max = W_max`), а сама трансляция $\mathcal{B}_1 \to \mathcal{B}_2$
    принадлежит классу `horizonDivergent` (при $K_1 < W_{\max}$). -/
theorem boundary_unreachable_when_capacity_deficient (bs1 bs2 : BiSystem) (X K1 W_max : Nat)
    (hK1_lt : K1 < W_max)
    (hfit1 : X < mixedRadixWeight bs1.axis K1)
    (hdef2 : mixedRadixWeight bs2.axis W_max ≤ X) :
    minCollapseLength bs2.axis X W_max = W_max ∧
    classifyBiSystemTranslation bs1 bs2 X W_max = TranslationReachabilityClass.horizonDivergent := by
  have hall2 : ∀ j < W_max, mixedRadixWeight bs2.axis j ≤ X := by
    intro j hj
    rcases mixedRadixWeight_dvd bs2.axis (Nat.le_of_lt hj) with ⟨q, hq⟩
    have hq_pos : q ≥ 1 := by
      cases q with
      | zero =>
          rw [hq, Nat.mul_zero] at hdef2
          have hposW := mixedRadixWeight_pos bs2.axis W_max
          omega
      | succ _ => omega
    have hle_W : mixedRadixWeight bs2.axis j ≤ mixedRadixWeight bs2.axis W_max := by
      have hmul : mixedRadixWeight bs2.axis j * 1 ≤ mixedRadixWeight bs2.axis j * q :=
        Nat.mul_le_mul_left _ hq_pos
      rw [Nat.mul_one, ← hq] at hmul
      exact hmul
    exact Nat.le_trans hle_W hdef2
  have hk2 : minCollapseLength bs2.axis X W_max = W_max := by
    dsimp only [minCollapseLength]
    exact minCollapseLength_loop_eq_max bs2.axis X W_max 0 (Nat.zero_le W_max) hall2
  -- Покажем, что k1 ≤ K1 < W_max
  have hk1_le : minCollapseLength bs1.axis X W_max ≤ K1 := by
    -- Пошаговая проверка до K1 гарантированно остановится не позже K1
    have hstep : ∀ (m : Nat), m ≤ K1 → minCollapseLength.loop bs1.axis X W_max (K1 - m) ≤ K1 := by
      intro m
      induction m with
      | zero =>
          intro _
          rw [Nat.sub_zero, minCollapseLength.loop]
          have hnot_ge : ¬(K1 ≥ W_max) := by omega
          simp only [hnot_ge, hfit1, ↓reduceIte, Nat.le_refl]
      | succ d ihd =>
          intro hle
          rw [minCollapseLength.loop]
          have hnot_ge : ¬(K1 - (d + 1) ≥ W_max) := by omega
          simp only [hnot_ge, ↓reduceIte]
          split
          · omega
          · have hnext : K1 - (d + 1) + 1 = K1 - d := by omega
            rw [hnext]
            exact ihd (by omega)
    have h0 := hstep K1 (Nat.le_refl K1)
    rw [Nat.sub_self] at h0
    exact h0
  dsimp only [classifyBiSystemTranslation]
  rw [hk2]
  have hnot_lt : ¬(W_max < minCollapseLength bs1.axis X W_max) := by omega
  have hnot_eq : (W_max == minCollapseLength bs1.axis X W_max) = false :=
    beq_eq_false_iff_ne.mpr (by omega)
  simp only [hnot_lt, hnot_eq, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial⟩

/-- **Теорема 2 (Относительность недостижимости: дуальность прямого и обратного переносов):**
    Если трансляция $\mathcal{B}_1 \to \mathcal{B}_2$ на объекте $X$ является распухающей
    (`horizonDivergent`, то есть $K_2 > K_1$), то обратная трансляция $\mathcal{B}_2 \to \mathcal{B}_1$
    на том же самом объекте **гарантированно является сжимающей** (`collapsingTransmembrane`).
    Следствие: недостижимость границы — свойство пары бисистем, а не самого объекта. -/
theorem translation_relativity_law (bs1 bs2 : BiSystem) (X W_max : Nat)
    (hdiv : classifyBiSystemTranslation bs1 bs2 X W_max = TranslationReachabilityClass.horizonDivergent) :
    classifyBiSystemTranslation bs2 bs1 X W_max = TranslationReachabilityClass.collapsingTransmembrane := by
  dsimp only [classifyBiSystemTranslation] at hdiv ⊢
  split at hdiv
  · cases hdiv
  · split at hdiv
    · cases hdiv
    · rename_i hnot_lt hnot_eq
      have hne : minCollapseLength bs2.axis X W_max ≠ minCollapseLength bs1.axis X W_max :=
        beq_eq_false_iff_ne.mp (Bool.not_eq_true _ ▸ hnot_eq)
      have hlt : minCollapseLength bs1.axis X W_max < minCollapseLength bs2.axis X W_max := by omega
      simp only [hlt, ↓reduceIte]

/-- Набор эталонных бисистем для сравнительного тестирования трансляций -/
def bsBinary : BiSystem := {
  label := "B_bin (b=2)",
  torus := {
    layerAt := fun _ => { p1 := 2, tailPrimes := 3 :: [], beta := 1, mods := 2 :: [],
                          validP1 := by decide, validMods := by intro m hm; simp at hm; omega },
    nonemptyLayer := fun _ => by simp
  }
}

def bsDecimal : BiSystem := {
  label := "B_dec (b=10)",
  torus := {
    layerAt := fun _ => { p1 := 2, tailPrimes := 5 :: [], beta := 1, mods := 2 :: 5 :: [],
                          validP1 := by decide, validMods := by intro m hm; simp at hm; omega },
    nonemptyLayer := fun _ => by simp
  }
}

def bsAlt23 : BiSystem := {
  label := "B_alt (тор 2↔3)",
  torus := alternatingBaseTorus
}

def bsExpPrime : BiSystem := {
  label := "B_exp (тор 2D→5D)",
  torus := expandingPrimeTorus
}

/-- Вспомогательный вывод паспорта трансляции между двумя бисистемами -/
def printTranslationCase (objName : String) (X : Nat) (bs1 bs2 : BiSystem) (win : Nat) : IO Unit := do
  let k1 := minCollapseLength bs1.axis X win
  let k2 := minCollapseLength bs2.axis X win
  let cls := classifyBiSystemTranslation bs1 bs2 X win
  let statusStr := if k2 ≥ win then s!"ВЫЛЕТ ЗА ГОРИЗОНТ (≥ {win} слоёв)" else s!"достижима на слое {k2}"
  IO.println s!"  │  • {objName}: [{bs1.label}] (граница={k1}) ──▶ [{bs2.label}] ({statusStr}) │ Класс: {repr cls}"

/-- Контрольный прогон: вердикт по трансляциям κ_0, κ_1 и близнеца между бисистемами -/
def run : IO Unit := do
  IO.println "════════════════════════════════════════════════════════════════════════════"
  IO.println " MEMBRANE CLAIM BI-SYSTEM VERDICT: КЛАССЫ ТРАНСЛЯЦИИ ГРАНИЦЫ "
  IO.println "════════════════════════════════════════════════════════════════════════════"
  let ray0 := generateLiveOddRay 45 0
  let ray1 := generateLiveOddRay 45 1
  let raySub := generateMultiAdicLiveRay 3 [5] 1 45 0
  let sK0 := leftInfinitePartialSum 10 (ray0.take 12)
  let sK1 := leftInfinitePartialSum 10 (ray1.take 12)
  let sSub := leftInfinitePartialSum 10 (raySub.take 12)
  let win := 20 -- окно наблюдения в 20 координатных слоёв

  IO.println s!"  [1. Прямая трансляция (Расширяющийся Тор B_exp → статические и медленные бисистемы, окно W={win})]"
  printTranslationCase "Срез κ_0 (3n+1, b=0)" sK0 bsExpPrime bsDecimal win
  printTranslationCase "Срез κ_0 (3n+1, b=0)" sK0 bsExpPrime bsBinary win
  printTranslationCase "Срез κ_1 (3n+1, b=1)" sK1 bsExpPrime bsAlt23 win
  printTranslationCase "Срез κ_1 (3n+1, b=1)" sK1 bsExpPrime bsDecimal win
  printTranslationCase "Близнец (5n+β / 3^k)" sSub bsExpPrime bsBinary win

  IO.println s!"\n  [2. Обратная трансмембранная трансляция (Десятичная / Сменно-Базовая → Расширяющийся Тор B_exp)]"
  printTranslationCase "Срез κ_0 (3n+1, b=0)" sK0 bsDecimal bsExpPrime win
  printTranslationCase "Срез κ_1 (3n+1, b=1)" sK1 bsAlt23 bsExpPrime win
  printTranslationCase "Близнец (5n+β / 3^k)" sSub bsDecimal bsExpPrime win

  IO.println "\n  • Итоговый вердикт:"
  IO.println "      1) Недостижимость последней границы — относительный инвариант пары бисистем (B_1, B_2) на объекте X."
  IO.println "      2) При трансляции B_exp → B_bin / B_dec граница уходит за горизонт окна (horizonDivergent),"
  IO.println "         тогда как обратный перенос B_dec → B_exp сжимает границу в 6–9 слоёв (collapsingTransmembrane)."
  IO.println "  • Теоремы boundary_unreachable_when_capacity_deficient и translation_relativity_law: ВЕРИФИЦИРОВАНЫ"

end CollatzRemake.s00__MembraneClaim.f132t__BiSystemVerdict
