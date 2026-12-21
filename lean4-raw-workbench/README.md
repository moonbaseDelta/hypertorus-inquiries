# CollatzRemake — Иерархическая кристаллографическая и автомато-теоретическая модель гипотезы Коллатца (Lean 4)

Формализованный и верифицированный на чистом **Lean 4** (без внешних зависимостей и без единого) исследовательский проект, строящий 8-уровневую башню эквивалентных редукций процесса Коллатца — от классического бинарного графа до кристаллографических резонансных групп на пермутоэдрах и детерминированного макро-автомата кристаллических фрагментов.

---

## 1. Архитектура 8 уровней редукции

```text
[Уровень 1] p01__Graph1_Binary         ──▶ Классический шаг cltz(n): чётные n/2 и нечётные 3n+1
                 │ (сжатие всех делителей 2 за 1 шаг)
[Уровень 2] Graph2_OddTree        ──▶ Бинарное дерево на нечётных числах N_odd (ветви V и W)
                 │ (обращение шага к корню 1 и стяжение башен (4n+1))
[Уровень 3] p04__Graph3_Ternary        ──▶ Тернарное дерево L-системы (B, R, K) с 4-м узлом стяжения
            p05__Graph3_Mosaic         ──▶ Конечный мозаичный автомат по модулю 8 · 3^(h+1) (отсутствие памяти масштаба)
                 │ (снятие запретов: переход в рациональную 4-арную L-систему с 4 узлами стяжения)
[Уровень 4] p06__Graph4_Unrestricted   ──▶ Свободная рациональная L-система на Q_odd (B, R, K0, K1)
                 │ (факторизация коллизий и выбор канонических слов)
[Уровень 5] p08__Graph5_NormalWords    ──▶ Бесклизионное универсальное накрытие L_norm (ветвление (2 + √3)^d)
            p07__Graph5_FactorSurface  ──▶ Компактные фактор-поверхности S_h (структура A_w = 2^a · 3^c)
                 │ (расслоение слов по вектору намотки (c_B, c_R, c_K0, c_K1))
[Уровень 6] p09__Graph6_Permutohedron  ──▶ Многомерные пермутоэдры и закрытая формула числителя S(w) = A_w + B_w
                 │ (действие группы перестановок на слоях постоянного состава)
[Уровень 7] p10__Graph7_ResonanceGroup ──▶ Кристаллографические резонансные операторы, стерильность фасет,
                 │                    дихотомия стволов [K1, K0] / [K1, K1] и закон тупиков (3 ∣ n ∧ last = B)
                 │ (отсечение мёртвых дробных веток и сворачивание вынужденных K1-трубок)
[Уровень 8] p11__Graph8_MacroTree      ──▶ Чистый детерминированный макро-автомат кристаллических фрагментов
                                      и конструктивная матрица переходов M_h с многочленом 9λ³ - 12λ² - 17λ + 2 = 0
```

---

## 2. Структура репозитория и ключевые верифицированные теоремы (75+ теорем)

### Базовые уровни и мосты (`Graph1` — `Graph5`)
* **`CollatzRemake/p01__Graph1_Binary/`**: базовый шаг `cltz`, цикл `1 → 4 → 2 → 1` (`cycle_1_4_2_1`).
* **`CollatzRemake/Graph2_OddTree/`** & **`p02__Bridges/BinaryToOdd.lean`**: редукция к нечётным числам, эквивалентность сходимости (`convergesToOne_iff_oddTree`).
* **`CollatzRemake/p04__Graph3_Ternary/`** & **`p05__Graph3_Mosaic/`**: тернарная L-система, теорема об отсутствии памяти масштаба и детерминированный мозаичный фильтр вычетов в кольце $\mathbb{Z} / (8 \cdot 3^{h+1})\mathbb{Z}$.
* **`CollatzRemake/p06__Graph4_Unrestricted/`** & **`p02__Bridges/LSystemToNat.lean`**: 4-арная рациональная L-система (`blue`, `red`, `black0`, `black1`), инвариантность нечётности числителя/знаменателя (`evalFreeWord_odd_inv`), аффинная компиляция слов `compileLWord` и мост корректности `resolveWordToNat_sound` (любое слово с $3^d \mid S(w)$ задаёт сходящееся к `1` нечётное число).
* **`CollatzRemake/p08__Graph5_NormalWords/`** & **`p07__Graph5_FactorSurface/`**: канонический язык $\mathcal{L}_{\text{norm}}$ (запрет `R` в начале и запрет пары `[B, K1]`), явная формула коэффициента $A_w = 2^{c_B + 2c_R + 3c_{K_0} + 2c_{K_1}} \cdot 3^{c_{K_1}}$ (`coeffA_closed_form`).

### Геометрия пермутоэдров и резонансные группы (`Graph6` — `Graph7`)
* **`CollatzRemake/p09__Graph6_Permutohedron/`**:
  * `wordSumS_closed_form`: закрытая формула числителя $S(w) = A_w + B_w$ при перестановке букв в слое постоянного состава.
  * `adjacent_swap_commutator`: точный закон дифференциального коммутатора при обмене соседних букв.
* **`CollatzRemake/p10__Graph7_ResonanceGroup/`**:
  * `resonanceOp_step_formula` и `resonanceOp_preserves_integer_divisibility`: резонансные операторы (перестановки на одном векторе намотки с шагом $3^L \mid \Delta B$) переводят целые нечётные числа строго в целые нечётные числа ($3^d \mid S(w) \implies 3^{d'} \mid S(w')$).
  * `non_K1_start_never_integer`: **Теорема о стерильности входных фасет** — входные фасеты `B`, `R`, `K0` полностью пусты; 100% нечётных натуральных чисел лежат на одной входной фасете `K1`.
  * `k1_edge_dichotomy`: **Теорема о дихотомии магистральных хребтов** — для любой глубины $d \ge 3$ все живые натуральные числа вырастают строго из двух стволов: `[K1, K0, ...]` (ветка числа `13`) и `[K1, K1, ...]` (ветка числа `21`).
  * `blue_leaf_mod3_dead_end`: **Теорема об абсолютном тупике** — любое слово, оканчивающееся на `B` и дающее число $n$ с $3 \mid n$, имеет ровно ноль целочисленных потомков на всех больших глубинах.

### Детерминированный макро-автомат и матричный спектр (`Graph8`)
* **`CollatzRemake/p11__Graph8_MacroTree/`**:
  * `Defs.lean`: детерминированный автомат `macroChildren` живых нечётных чисел, где каждое ребро — кристаллический фрагмент длины 1 или 2 (`[X]` или `[X, K1]`), автоматически проглатывающий вынужденные трубки $3 \mid n'$.
  * `Theorems.lean`:
    * `macroStep_preserves_valid`: **теорема корректности уровня 8** — каждый узел макро-дерева строго нечётен, имеет каноническое слово $w \in \mathcal{L}_{\text{norm}}$ и точно реализует L-систему (`resolveWordToNat u.word = some u.val`).
    * `scaledMatrix_1_exact`: точная целочисленная матрица переходов $3 M_1$ на горизонте $h = 1$.
    * `charPoly_scaledMatrix_1` и `charPoly_scaledMatrix_2_exact`: точные характеристические многочлены $\det(\mu I - 3 M_1) = \mu(\mu^3 - 4\mu^2 - 17\mu + 6)$ и $\det(\mu I - 3 M_2) = \mu^5(\mu^4 + 9\mu^2 + 81)(\mu^3 - 4\mu^2 - 17\mu + 6)$ по алгоритму Фаддеева — Леверье.
    * `lambda1_root_bracket`: строгая рациональная локализация собственного значения роста макро-дерева $9\lambda_1^3 - 12\lambda_1^2 - 17\lambda_1 + 2 = 0$ в интервале $(2.160138, 2.160139)$.
  * `Matrix.lean` & `Examples.lean`: вычислительные верификаторы слоёв, резонансных орбит и характеристических многочленов.
    * `dipole_plus_two`, `dipole_plus_four`, `dipole_len3_plus_four`: **Теоремы об универсальных резонансных диполях** — бесконечные генераторы пар близких нечётных чисел $(N, N+2)$ на $n \equiv 7 \pmod 9$ и $(N, N+4)$ на $n \equiv 0, 1 \pmod 9$.
    * `winding_classes_poly_bound` & `wordWinding4_in_poly_classes`: **Теорема о полиномиальной упаковке** — число кристаллографических слоёв намотки на глубине $d$ строго равно кубическому многочлену $\binom{d+3}{3} = \frac{(d+1)(d+2)(d+3)}{6}$.
      * **`DipoleLattice.lean`** *(3-адическая решётка резонансных диполей)*:
    * `dipole_mod9_4_plus_28`, `dipole_mod9_5_plus_24`, `dipole_mod9_8_plus_14`: точные 4-буквенные генераторы диполей на остатках $4, 5, 8 \pmod 9$.
    * `full_mod9_resonance_lattice_coverage`: **теорема 100%-го 3-адического покрытия** — любой не-тупиковый узел дерева (по всем 9 остаткам $\bmod 9$, включая расщепление $2 \pmod 9$ по модулю $27$) гарантированно порождает резонансный диполь с фиксированным шагом $\Delta N \in \{2, 4, 14, 24, 28\}$.
  * **`ExactMemoryMatrix.lean`** *(Точная многошаговая матрица памяти без марковского усреднения)*:
    * `buildBlockMemoryMatrix`: построение точных целочисленных матриц $3^h T_h$ по модулю $3^{h+1}$ ($h = 1, 2, 3, 4$) без усреднения старших разрядов.
    * `reduceTo3x3_trace_eq` & `reduceTo3x3_commutes_embed` & `blockMemory_3x3_reduction`: **Теоремы о проективной редукции $4 \times 4 \to 3 \times 3$** на инвариантном подпространстве голубого канала $V_3 = \{v_{(1,B)} = v_{(2,B)}\}$ с сохранением следа и неприводимого кубического многочлена ($\mu^3 - 50\mu^2 + 337\mu - 36$ для $h=2$, $\mu^3 - 250\mu^2 - 6029\mu + 216$ для $h=3$).
    * `exactMacroStepPair_eq_macroChildren`: **Теорема о точном соответствии** числового оператора памяти и конструктора макро-дерева `macroChildren`.


### 9. 2-адическое сопряжение и двойственность циклов (`CollatzRemake/p12__Graph9_twoAdicConjugacy/`)
* **`Defs.lean` & `Bijection.lean`**:
  * `terrasStep_mod_pow2` & `parityAddress_congr`: теоремы 2-адической непрерывности шага Терраса и локальности $m$-битного адреса чётностей $Q_m(n)$ по модулю $2^m$.
  * `terrasIter_shift_parity` & `parityAddress_injective_mod_pow2`: **Фундаментальная теорема инъективности 2-адической адресации** — отображение $Q_m : \mathbb{Z}/2^m\mathbb{Z} \to \{0, \dots, 2^m - 1\}$ является строгой биекцией.
* **`WordConjugacy.lean` & `CycleDuality.lean`**:
  * `invertParityAddress`: быстрый $O(m^2)$ побитовый 2-адический инвертор, восстанавливающий числа (`27`, `871`, `6171`) напрямую из битового потока спуска нормального слова $W \in \mathcal{L}_{\text{norm}}$.
  * `wordAffineParams` & `no_nontrivial_normal_cycles_up_to_len_8`: совместная 3-адическая и 2-адическая характеризация циклов $(3^{S_{\text{odd}}} - 2^K) n_0 = B(W)$ и формальное доказательство отсутствия нетривиальных циклов ($n_0 > 1$) по всему нормальному языку $\mathcal{L}_{\text{norm}}$ длины $1 \le |W| \le 8$.

### 10. Ультраметрика слияния, опорные мосты и Аделическая трансдукция (`CollatzRemake/p13__Graph10_MergeUltrametric/`)
* **`Defs.lean` & `p02__Bridges.lean`**:
  * `lcaDepth_symm` & `lcaDepth_ultrametric_triangle`: строгие аксиомы древесной ультраметрики слияния $d_{\text{merge}}(w_1, w_2) = 2^{-\text{lcaDepth}(w_1, w_2)}$ на $\mathbb{N}_{\text{odd}}$.
  * `bridge_BR_mod9_2`, `bridge_RB_mod9_4`, `bridge_BB_mod9_8`, `bridge_K1_mod9_1`, `bridge_BK1_mod9_5`, `bridge_RK1_mod9_7`, `all_active_mod9_bridges`: **Теорема 100%-го покрытия опорными мостами** по всем 6 активным остаткам $x \bmod 9 \in \{1, 2, 4, 5, 7, 8\}$ (включая сжимающие 2-шаговые мосты, покрывающие $\approx 66\%$ букв рекордных траекторий).
* **`DualUltrametrics.lean` & `AdelicTransduction.lean`**:
  * `terrasIter_mod_pow2` & `dual_ultrametric_prefix_protection` & `cascade_bridge_BB_2adic_stability`: двойственность 2-адической ультраметрики и ультраметрики слияния (2-адическая стабильность сжимающих мостов).
  * `adelic_transduction_law` & `adelic_transduction_invariance`: **Фундаментальная теорема Аделической Трансдукции** — для любых $K, y, m \in \mathbb{N}$ выполняется $T^K(y + 2^K \cdot m) = T^K(y) + 3^{\text{oddStepsCount } K\ y} \cdot m$ с сохранением всего $K$-битного адреса спуска $Q_K$.
* **`AdelicCascade.lean` & `BasinConnectivity.lean`**:
  * `glueAdelicLayers`, `glueAdelicChain` & `adelic_cascade_composition`: конструктивная склейка аделических цилиндров через модульный обратный по теореме Эйлера ($T^{K_1 + K_2}(y_{12} + 2^{K_1 + K_2} r) = T^{K_2}(y_2) + 3^{S_2} q + 3^{S_1 + S_2} r$).
  * `adelic_unit_shift_descent`, `adelic_even_shift_mod9_one` & `basin_transfer_by_adelic_shift`: склейка ультраметрических шаров и редукция водосборного бассейна единицы `InOneBasin`.
* **`AdelicReducer.lean` & `Certifier.lean`**:
  * `adelicWindowStep_eq_terrasIter` & `runAdelicReducer_sound`: формально верифицированный оконный редуктор сходимости.
  * `certifyInOneBasin`: тактический сертификат-доказатель `InOneBasin N`, протоколирующий сходимость 100–200-битных чисел (`cert_2_pow_100_sub_1`, `cert_2_pow_128_add_27`, `cert_3_pow_80_add_2_pow_120`, `cert_2_pow_200_sub_3_pow_50`).

### 11. Эргодический дрейф и спектральные балансы траекторий (`CollatzRemake/p14__Graph11_ErgodicDrift/`)
* **`Defs.lean` & `Theorems.lean`**:
  * Формализованы показатели 2-адического расширения и 3-адического сжатия вдоль слов нормального языка $\mathcal{L}_{\text{norm}}$, а также аффинные и логарифмические балансы дрейфа.
  * Доказаны законы накопления дрейфа при конкатенации префиксов и суффиксов и детерминированные пороги роста/сжатия вдоль ветвей обратного дерева.
* **`Examples.lean`**:
  * Вычислительная верификация профилей дрейфа на начальных отрезках $\mathbb{N}_{\text{odd}}$ и сверка с критическими порогами.

### 12. Порядок пермутоэдра и вариационная геометрия намотки (`CollatzRemake/p15__Graph12_PermutohedronOrder/`)
* **`CommutatorLattice.lean` — Решётка коммутаторов пермутоэдра**:
  * `opRank` & `permutohedron_edge_strict_pos`: строгий линейный порядок алфавита $B < R < K_0 < K_1$ и полная $4 \times 4$ матрица константных рациональных сдвигов $\Delta(X, Y) = \pi_{\mathbb{Q}}(Y \cdot X) - \pi_{\mathbb{Q}}(X \cdot Y)$ по всем 6 рёбрам 4-арного пермутоэдра ($\Delta(B, R) = +\frac{2}{9}$, $\Delta(R, K_0) = +\frac{4}{9}$, $\Delta(B, K_0) = +\frac{2}{3}$, $\Delta(B, K_1) = +\frac{2}{3}$, $\Delta(R, K_1) = +\frac{4}{3}$, $\Delta(K_0, K_1) = +\frac{8}{3}$).
  * `blue_head_resolve_none`: **Теорема стерильности $Q$-минимума** — любое слово, начинающееся с `.blue` (включая глобальный $Q$-минимум $B^{c_B} R^{c_R} K_0^{c_{K_0}} K_1^{c_{K_1}}$ при $c_B \ge 1$), никогда не разрешается в $\mathbb{N}$.
* **`RootGate.lean` — Теорема Единственных Врат Корня**:
  * `black0_head_resolve_none` & `primitive_word_must_start_with_K1`: доказана стерильность луча $K_0$ на корне и установлено, что любое примитивное слово нормального языка $\mathcal{L}_{\text{norm}}$, разрешающееся в $N > 1$, обязано начинаться строго с `.black1` ($1 \xrightarrow{K_1} 5$).
* **`BlueFreePermutohedron.lean` — Беспрепятственный подпермутоэдр ($c_B = 0$)**:
  * `blueFreeWord_is_normal` & `blueFreeWord_append_K1_preserves`: любое слово над $\{R, K_0, K_1\}$ автоматически принадлежит нормальному языку $\mathcal{L}_{\text{norm}}$ и сохраняет разрешимость при дописывании `.black1`.
* **`PermutohedronExtremal.lean` — Глобальная вариационная теорема потолка**:
  * `sortDesc`, `countOp_sortDesc` & `permutohedron_global_max`: пузырьковый подъём по рёбрам пермутоэдра с сохранением вектора намотки $(c_B, c_R, c_{K_0}, c_{K_1})$ и доказательство абсолютного глобального максимума $\pi_{\mathbb{Q}}(W) \le \pi_{\mathbb{Q}}(K_1^{c_{K_1}} K_0^{c_{K_0}} R^{c_R} B^{c_B})$.
* **`WindingCeiling.lean` — Закон Потолка Намотки и сертификаты стерильности слоёв**:
  * `evalWordOnRoot_eq_evalRat`, `blue_preserves_below_one` & `permutohedron_ceiling_below_one_sterile`: если потолок пермутоэдра $\pi_{\mathbb{Q}}(W_{\max}) < 1$, весь слой целиком пуст в $\mathbb{N}_{\text{odd}}$.
  * `sterile_layer_A_cB6` & `sterile_layer_B_cB31`: машинно-верифицированные сертификаты полной стерильности целых слоёв $(6, 1, 1, 1)$ и $(31, 12, 4, 4)$ (всех $\approx 10^{22}$ перестановок 51-буквенного пермутоэдра).
* **`ScaleLowerBound.lean` — Теорема точной нижней границы беспрепятственного пермутоэдра**:
  * `pow2Exp`, `pow3Exp`, `blueFree_tail_preserves_margin` & `blueFree_exact_lower_bound`: доказано сохранение положительного аффинного задела $+3^b$ вдоль любого беспрепятственного слова $W \in \{R, K_0, K_1\}^*$, порождающего $N > 1$, с точной границей $N \cdot 3^{b(W)} \ge 2^{a(W)} + 3^{b(W)}$ (т.е. $N \ge \frac{2^{a(W)}}{3^{b(W)}} + 1$).
* **`Examples.lean`**:
  * Генераторы пермутоэдров, фильтрация выживших слов, зонды фазового перехода потолка $Q_{\max} \ge 1 \to Q_{\max} < 1$, декомпозиция $N = \frac{2^a}{3^b} + \delta(W)$ ($\delta(W) > 0$ на всех проверенных $N \le 16001$) и анализ относительной глубины инверсий до $W_{\max}$.



### 1. Канонический L-кристалл и геометрия пермутоэдров намотки (Уровни 1–12)
* **4-буквенный алфавит и регулярный язык \(\mathcal{L}_{\text{norm}}\):** порождение нечётных траекторий от корня `1` генераторами \(\{B, R, K_0, K_1\}\) с единственным локальным запретом смежной пары `[B, K1]`.
* **Теорема Единственных Врат Корня (`RootGate.lean`):** каждое примитивное слово \(W \in \mathcal{L}_{\text{norm}}\) для N > 1 обязано начинаться с генератора K₁.
* **Пермутоэдр намотки \(\mathcal{P}(c_B, c_R, c_{K_0}, c_{K_1})\):** расслоение траекторий по вектору частот операторов, решётка инверсий относительно потолка \(W_{\max}\), **Закон Потолка** (\(Q_{\max} \ge 1\)) и точная нижняя граница для беспрепятственного кристалла (\(c_B = 0 \implies N \ge 2^a / 3^b + 1\)).

### 2. Морфизмы плиток и кристаллографическая классификация (Уровни 13–14)
* **Двумерные аделические плитки и морфизм склейки \(\Phi_U\) (`p16__Graph13_TileMorphisms`):** точное 6-дольное разбиение плиток \(\tau = (r_2 \bmod 2^m, r_3 \bmod 3^h)\), теорема замкнутости шага K₁ на образе \(\mathcal{L}_{\text{norm}}\) (`inNormalImage_four_mul_add_one`) и единое индуктивное ядро вычетов `inductive_step_of_coveredMod32`.
* **Изомасштабная решётка и 16 кристаллографических сингоний (`p17__Graph14_Crystallography`):**
  * Доказан точный базис двумерного ядра \(\ker(a, b) \subset \mathbb{Z}^4\), сохраняющего мультипликативный масштаб \(M = 2^a / 3^b\): \(\vec{e}_1 = (-1, +2, -1, 0)\) (Δ L = 0) и \(\vec{e}_2 = (+2, -2, 0, +1)\) (Δ L = +1).
  * Построена полная классификация всех 2⁴ = 16 сингоний пермутоэдра (спектр размерностей `(5, 6, 4, 1)` для `0D..3D`) и доказано, что ровно **8 сингоний** без K₁ стерильны в \(\mathbb{N}_{>1}\), а 100% нечётных чисел N > 1 живут в **8 открытых сингониях**.

### 3. Постредукторные графы и Автономный Гиперколлатц \(\mathcal{H}_K\) (Уровень 15 + `q00__HyperCollatz`)
* **Фактор-графы ренормализации \(\mathcal{G}_K\) (`p18__Graph15_SimplicialRenormalization`):** сжатие K-битных окон Терраса в постредукторный граф с перенумерацией вершин, трекингом исходных классов вычетов и отсечением сжимающих над-плиток (\(2^K > 3^s\)).
* **Автономное ядро Гиперколлатца \(\mathcal{H}_K\) (`CollatzRemake/q00__HyperCollatz/`):**
  * `EnergyGraph.lean`: агрегация постредукторного графа в **Энергетический фактор-граф \(\mathcal{E}_K\)** из одного **Стока (\(\mathcal{S}\))** и 3–4 возбуждённых энергетических уровней \(E_s\) (\(3^s > 2^K\)).
  * `BinomialLaw.lean`: строгое доказательство **биномиального закона треугольника Паскаля** (\(\vert{}E_s\vert{} = \binom{K-1}{s-1}\)).
  * `EquivalenceBridge.lean`: **Мост Эквивалентности** — доказательство побитовой тождественности гипершага K-кратной итерации Терраса (\(H_K(N) = T^K(N)\)), строгого сжатия на Стоке (\(H_K(N) < N\)) и редукции сходимости классической гипотезы Коллатца к падению орбит \(\mathcal{H}_K\) в базовое окно.

---

## Трансформация открытой проблемы (Soundness vs Completeness)

Главный итог 12-уровневой формальной редукции заключается в том, что **динамическая задача о поведении орбит на бесконечности сведена к алгебро-геометрической задаче о покрытии $\mathbb{N}_{\text{odd}}$ склейками пермутоэдров намотки**:

1. **Доказано (`Soundness & Structural Architecture`, Уровни 1–12):**
   * **Эквивалентность и бесклизионный кристалл:** полная редукция бинарного шага к нечётному дереву (`BinaryToOdd`), отсутствие памяти масштаба в кольце $\mathbb{Z}/(8 \cdot 3^{h+1})\mathbb{Z}$ и выделение канонического языка нормальных слов $\mathcal{L}_{\text{norm}}$ (запрет `R` в начале и пары `[B, K1]`, рост $2 + \sqrt{3}$), каждое разрешённое слово которого $3^{\vert{}w\vert{}} \mid S(w)$ гарантированно задаёт сходящееся к `1` нечётное число (`resolveWordToNat_sound`).
   * **Спектральная и 2-адическая / 3-адическая двойственность:** построение детерминированного макро-автомата (`macroChildren`) и точных матриц памяти без марковского усреднения, биективность 2-адической адресации $Q_m : \mathbb{Z}/2^m\mathbb{Z} \to \{0, \dots, 2^m - 1\}$ (`parityAddress_injective_mod_pow2`), формальный запрет нетривиальных циклов в $\mathcal{L}_{\text{norm}}$ на длинах $1 \le \vert{}W\vert{} \le 8$, а также 100%-е покрытие активных остатков $\bmod 9$ опорными мостами и закон аделической трансдукции $T^K(y + 2^K m) = T^K(y) + 3^{\text{odd}} m$.
   * **Направленная геометрия пермутоэдров намотки:** установление строгого порядка алфавита $B < R < K_0 < K_1$ и точных константных весов всех 6 рёбер пермутоэдра (`permutohedron_edge_strict_pos`), доказательство Единственных Врат Корня (`primitive_word_must_start_with_K1` — старт строго с `K1`), глобального вариационного потолка $W_{\max} = K_1^{c_{K_1}} K_0^{c_{K_0}} R^{c_R} B^{c_B}$ (`permutohedron_global_max`), стерильности всех подпороговых пермутоэдров с $\pi_{\mathbb{Q}}(W_{\max}) < 1$ (`permutohedron_ceiling_below_one_sterile`) и точной нижней границы $N \ge \frac{2^{a(W)}}{3^{b(W)}} + 1$ для беспрепятственных слоёв (`blueFree_exact_lower_bound`).

2. **Локализованная открытая проблема (`Completeness`):**
   На уровне 12 показано, что движение *внутри* отдельного пермутоэдра постоянной намотки $\mathcal{P}(c_B, c_R, c_{K_0}, c_{K_1})$ жёстко зажато в узком коридоре $[2^a/3^b, Q_{\max}]$ и сильно разрежено 3-адическим фильтром. Вся неразрешённая сложность гипотезы Коллатца изолирована в **индуктивной связности между соседними пермутоэдрами** — в утверждении о том, что дерево обратного спуска в $\mathcal{L}_{\text{norm}}$, порождаемое сжимающими мостами из корня `1`, накрывает всё множество нечётных натуральных чисел:
   $$\forall N \in \mathbb{N}_{\text{odd}},\quad \exists! w \in \mathcal{L}_{\text{norm}},\quad 3^{\vert{}w\vert{}} \mid S(w) \;\land\; \frac{S(w)}{3^{\vert{}w\vert{}}} = N$$
   *(где единственность $\exists!$ обеспечивается детерминизмом обратного спуска, а существование $\exists w$ редуцируется к построению для каждого $N > 1$ сжимающего суффиксного моста $U$, переводящего некоторое меньшее покрытое число $N' < N$ в $N$).*

---

## Структура репозитория и запуск

```text
CollatzRemake/
├── Core/Defs.lean                  -- базовые типы OrdIdx и контейнер графов
├── p01__Graph1_Binary/                  -- бинарный граф на [N] и [N.5]
├── Graph2_Towers/                  -- граф со склеенными башнями и веерами
├── p04__Graph3_Ternary/                 -- тернарный граф исключительно нечётных чисел
├── p05__Graph3_Mosaic/                  -- символьная мозаика и фактор-алгебра ℤ / (8 · 3^(h+1)) ℤ
├── p06__Graph4_Unrestricted/            -- свободный 4-арный рациональный граф / L-система
├── p08__Graph5_NormalWords/             -- бесклизионное дерево нормальных L-слов (универсальное накрытие)
├── p07__Graph5_FactorSurface/           -- компактный клеточный фактор-комплекс S_h и гомологии намоток
├── p09__Graph6_Permutohedron/           -- пермутоэдры намотки, коммутатор перестановок и 3-адические резонансы
├── Graph1_Basic/ .. p13__Graph10_MergeUltrametric/   # Базовая динамика, L-язык, аффинные мосты и трансдукция T^K
├── Graph11_WordPermutohedron/                   # Комбинаторика перестановок и решётка инверсий
├── p15__Graph12_PermutohedronOrder/                  # Врата корня K1, Закон Потолка и границы беспрепятственного кристалла
├── p16__Graph13_TileMorphisms/                       # Аделические плитки, морфизмы Φ_U и индуктивное ядро вычетов
├── p17__Graph14_Crystallography/                     # Базис изомасштабной решётки ker(a,b) и 16 сингоний
├── p18__Graph15_SimplicialRenormalization/           # Постредукторные графы G_K и отсечение над-плиток
├── q00__HyperCollatz/                                # Автономное ядро Гиперколлатца H_K, граф E_K и Мост Эквивалентности
├── p02__Bridges/
│   ├── NatToBinary.lean            -- мост между cltz(n) на ℕ⁺ и p01__Graph1_Binary
│   ├── MosaicResolver.lean         -- резолвер паспорта числа, родственников и корня макро-тайла
│   └── LSystemToNat.lean           -- аффинная форма L-слов и разложение коэффициентов A_w, B_w
└── AllExamples.lean                -- сводный прогон всех уровней и проверка аксиом
```
### Сборка и проверка
Требуется только **Lean 4** (`elan` / `lake`, без внешних пакетов):

```bash
# Полная верификация всех модулей и 35+ теорем
lake build

# Запуск всех визуализаций, паспортов макро-тайлов и синтеза L-слов (включая n = 25, 27, 12345)
lake env lean --run Main.lean
```
### Автономный над-уровень: `CollatzRemake/q00__HyperCollatz/` (18 верифицированных модулей)
* **Навигатор:** `q00__HyperCollatz.md` в корне репозитория.
* **Индуцированный граф и мост эквивалентности:**
  * `EnergyGraph.lean`, `BinomialLaw.lean` (`energyLevel_tileCount_eq_binom`), `EquivalenceBridge.lean` (`hyperStep_eq_terrasIter`, `sink_hyperStep_strict_lt`, `q00__HyperCollatz_reaches_base_implies_collatz`).
* **Геометрический пресс (ультраметрические симплексы и возгонка):**
  * `SimplexSieve.lean` (`simplex_exact_bisection`, зеркальная разметка с чертой сверху, таблица Кэли $A_K \times A_K \to A_K$, `94.78%` покрытия $\mathbb{N}_{\text{odd}}$ на 20 битах).
  * `RenormalizationTower.lean` (`tower_residue_lower_bound`, `tower_contraction_threshold`, этажи возгонки `50.00% → 6.83%`).
* **Алгебраический пресс (матричная полугруппа, выгорание циклов и магмы):**
  * `TopLevelBurnout.lean` (`top_level_burnout_guaranteed`, `BigInt`-тесты до `19048` бит), `MatrixSemigroup.lean` (`ScaleAffMat`, `scaleAffMat_mul_assoc`, `stubborn_mul_stays_stubborn`), `CycleBurnout.lean` (`general_cycle_burnout_bound`, тесты до $A=999$), `SupercriticalCycles.lean` (`supercritical_has_no_fixed_point`, `supercritical_cycle_forced_burnout`).
  * `MagmaIdeals.lean`, `RadicalPruning.lean` (`radical_pruning_theorem`, каскадное сжатие скелета до $K=10$), `LeftAnnihilators.lean` (`sink_zone_trap_implies_left_annihilator`), `CoreAnatomy.lean`.
  * `ThreeAdicSkeleton.lean` (`hyperStep_mod_three_invariant`, заморозка в $2 \pmod 3$, паспорт сопряжённости в $(\mathbb{Z}/256\mathbb{Z})^\times$), `ResonantAutomaton.lean` ($\mathfrak{R}_K$).
* **Модель побитового ключа, замыкание ленты и канторов аттрактор:**
  * `KeySpectrum.lean` (`key_exhaustion_autonomous_step`, `key_branching_exact_count`, нулевой бонусный пробег после ключа), `AutonomousTail.lean` (`autonomous_tail_escape_bound`), `TapeClosure.lean` (`two_phase_tape_closure`, `key_measure_exponential_decay`), `FractalCantorAttractor.lean` (`cantor_approx_exact_card`, мера Хаара `3 ppm` на 32 битах).
* **`CollatzRemake/q00__HyperCollatz/`** — независимый плацдарм ренормализации из 18 верифицированных модулей: индуцированный граф в медленном времени (`EnergyGraph`, `BinomialLaw`, `EquivalenceBridge`), симплексное сито и башня возгонки (`SimplexSieve`, `RenormalizationTower`), матричная полугруппа `ScaleAffMat` и теоремы 2-адического выгорания (`TopLevelBurnout`, `MatrixSemigroup`, `CycleBurnout`, `SupercriticalCycles`), алгебра магм и отсечение радикалов (`MagmaIdeals`, `RadicalPruning`, `LeftAnnihilators`, `CoreAnatomy`, `ThreeAdicSkeleton`, `ResonantAutomaton`), а также модель побитового ключа, замыкание ленты и канторов аттрактор в $\mathbb{Z}_2$ (`KeySpectrum`, `AutonomousTail`, `TapeClosure`, `FractalCantorAttractor`).
* **`CollatzRemake/Graph1` .. `Graph10`:** базовые графовые, 2-адические, спектральные и адельные конструкции.
* **`CollatzRemake/q00__HyperCollatz/` (18 модулей):**
  Индуцированный граф в медленном времени $H_K$, биномиальный спектр, симплексное сито, матричный моноид `ScaleAffMat`, законы 2-адического выгорания, редукция конечных магм, левые аннуляторы, 3-адический фильтр, резонансный автомат $\mathfrak{R}_K$, модель побитового ключа, обрыв автономного хвоста и канторов аттрактор $\mathcal{K}_\infty \subset \mathbb{Z}_2$.
* **`CollatzRemake/q01__CantorShift/` (16 модулей):**
  2-адический софический подшифт $(\mathcal{K}_\infty, \sigma_K)$, отрицательные рациональные лучи $\mathbb{Q}_{\text{odd}} \cap \mathcal{K}_\infty$, закон ультраметрического растяжения, закон адельного баланса разности, сжатие адельного объёма трубки, матрица 2-адических цен переключения на гетероклинических мостах, запрет бесшумного скольжения, субмультипликативный оператор переноса Рюэля — Перрона — Фробениуса $W_K$, анализ дефекта переноса на границе ленты и финальный синтез `AdelicFinale`.


License

• Source Code: Distributed under the MIT License. See LICENSE for more information.
• Conceptual Framework, Diagrams & Visual Atlases: Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). You are free to share and adapt the visual materials provided appropriate credit is given to this repository.

Acknowledgments & Collaborative Methodology

This research and software suite were developed through an intensive human–AI collaborative workflow between [Твоё Имя / Никнейм] (conceptual direction, mathematical intuition, architectural framing, and problem formulation) and Google Gemini (LLM) acting as an AI research co-pilot and computational architect.
Specifically, the AI assistant contributed significantly to:
• Formalizing the heuristic structures, algebraic operators, and projection frameworks (s00__MembraneClaim, \(p\)-adic hyper-torus models, and ray algebras);
• Designing and implementing the automated visualization pipelines, multi-dimensional commutative diagram generators, and parameter-space explorers;
• Iterative debugging, mathematical structuring, and synthesis of the visual atlases.