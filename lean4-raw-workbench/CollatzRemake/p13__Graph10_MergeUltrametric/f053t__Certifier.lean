import CollatzRemake.p13__Graph10_MergeUltrametric.f052t__AdelicReducer

/-!
# Формальный сертификат-решатель сходимости (`p13__Graph10_MergeUltrametric.f053t__Certifier`)

Превращает итеративный аделический редуктор `runAdelicReducer` в инструмент автоматического
доказательства принадлежности бассейну единицы (`InOneBasin N`) в Lean 4:
* `certifyInOneBasin`: однострочная теорема-сертификат, сводящая доказательство `InOneBasin N`
  к вычислительной проверке `runAdelicReducer steps K N = 1` (`by native_decide`).
* Верифицированные сертификаты для гигантских чисел:
  - `cert_2_pow_100_sub_1`: формальное доказательство `InOneBasin (2 ^ 100 - 1)`.
  - `cert_2_pow_128_add_27`: формальное доказательство `InOneBasin (2 ^ 128 + 27)`.
  - `cert_3_pow_80_add_2_pow_120`: формальное доказательство `InOneBasin (3 ^ 80 + 2 ^ 120 + 1)`.
  - `cert_2_pow_200_sub_3_pow_50`: формальное доказательство `InOneBasin (2 ^ 200 - 3 ^ 50)`.
-/

namespace CollatzRemake.p13__Graph10_MergeUltrametric

/-- **Универсальный сертификат-доказатель (`certifyInOneBasin`):**
    Если `N ≥ 1` и аделический редуктор с окном `K` за `steps` прыжков сводит `N` к `1`,
    то `N` формально принадлежит водосборному бассейну единицы (`InOneBasin N`). -/
theorem certifyInOneBasin (steps K N : Nat)
    (hpos : decide (N ≥ 1) = true)
    (hrun : (runAdelicReducer steps K N == 1) = true) :
    InOneBasin N :=
  runAdelicReducer_sound steps K N (of_decide_eq_true hpos) (beq_iff_eq.mp hrun)

/-- Формальный сертификат сходимости для $2^{100} - 1$ (100 бит) -/
theorem cert_2_pow_100_sub_1 : InOneBasin (2 ^ 100 - 1) :=
  certifyInOneBasin 90 16 (2 ^ 100 - 1) (by decide) (by native_decide)

/-- Формальный сертификат сходимости для $2^{128} + 27$ (129 бит) -/
theorem cert_2_pow_128_add_27 : InOneBasin (2 ^ 128 + 27) :=
  certifyInOneBasin 120 16 (2 ^ 128 + 27) (by decide) (by native_decide)

/-- Формальный сертификат сходимости для $3^{80} + 2^{120} + 1$ (127 бит) -/
theorem cert_3_pow_80_add_2_pow_120 : InOneBasin (3 ^ 80 + 2 ^ 120 + 1) :=
  certifyInOneBasin 140 16 (3 ^ 80 + 2 ^ 120 + 1) (by decide) (by native_decide)

/-- Формальный сертификат сходимости для $2^{200} - 3^{50}$ (200 бит) -/
theorem cert_2_pow_200_sub_3_pow_50 : InOneBasin (2 ^ 200 - 3 ^ 50) :=
  certifyInOneBasin 160 16 (2 ^ 200 - 3 ^ 50) (by decide) (by native_decide)

end CollatzRemake.p13__Graph10_MergeUltrametric
