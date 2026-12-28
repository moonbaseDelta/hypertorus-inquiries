import CollatzRemake.q00__HyperCollatz.f093t__CantorSubshift

/-!
# Фундамент 2-адического Софического Подшифта (`q01__CantorShift.f094t__SymbolicSpace`)

Автономный плацдарм символической динамики на канторовом компакте $\mathcal{K}_\infty \subset \mathbb{Z}_2$
с явным верифицированным мостом к `q00__HyperCollatz` и классической задаче Коллатца:
* `ProjectiveAdicRay`: формальный объект 2-адического целого числа $\omega \in \mathbb{Z}_2$,
  заданный проективной башней остатков $\omega_r \in \mathbb{Z} / 2^{rK}\mathbb{Z}$ с условием
  согласования $\omega_{r+1} \bmod 2^{rK} = \omega_r$.
* `AdicCylinder`: ультраметрический шар в $\mathbb{Z}_2$ радиуса $2^{-rK}$ вокруг префикса `pref`.
* `cylinder_nested_inclusion`: строгая вложенность цилиндров при подъёме на ярус $r + 1$.
* `q00__HyperCollatz_bridge_identity`: верифицированный мост тождественности, связывающий сдвиг $\sigma$
  на символическом подшифте с $K$-кратной классической итерацией Терраса $T^K(x)$.
-/

namespace CollatzRemake.q01__CantorShift.f094t__SymbolicSpace

open CollatzRemake.p12__Graph9_twoAdicConjugacy
open CollatzRemake.q00__HyperCollatz.f073t__EnergyGraph
open CollatzRemake.q00__HyperCollatz.f075t__EquivalenceBridge
open CollatzRemake.q00__HyperCollatz.f092t__FractalCantorAttractor
open CollatzRemake.q00__HyperCollatz.f093t__CantorSubshift

/-- Формальный элемент кольца 2-адических целых чисел $\omega \in \mathbb{Z}_2$,
    представленный проективной башней приближений по модулям $2^{r \cdot K}$ -/
structure ProjectiveAdicRay (K : Nat) where
  approx     : Nat → Nat
  inRange    : ∀ r : Nat, approx r < 2 ^ (r * K)
  consistent : ∀ r : Nat, (approx (r + 1)) % (2 ^ (r * K)) = approx r

/-- Ультраметрический 2-адический цилиндр (шар радиуса $2^{-rK}$) с центром в `pref` -/
def AdicCylinder (K r pref : Nat) (ω : ProjectiveAdicRay K) : Prop :=
  ω.approx r = pref

/-- **Теорема 1 (Вложенность 2-адических цилиндров в проективной башне):**
    Если луч $\omega \in \mathbb{Z}_2$ лежит в цилиндре яруса $r + 1$ с центром `pref'`,
    то он автоматически лежит в цилиндре яруса $r$ с центром `pref' % 2^(r * K)`. -/
theorem cylinder_nested_inclusion (K r pref' : Nat) (ω : ProjectiveAdicRay K)
    (hcyl : AdicCylinder K (r + 1) pref' ω) :
    AdicCylinder K r (pref' % (2 ^ (r * K))) ω := by
  dsimp only [AdicCylinder] at hcyl ⊢
  rw [← hcyl, ω.consistent r]

/-- **Теорема 2 (Ультраметрическая согласованность на произвольной глубине $r \le R$):**
    Для любого $r \le R$ приближение яруса $R$ совпадает с приближением яруса $r$ по модулю $2^{rK}$:
    $$\omega_R \bmod 2^{rK} = \omega_r.$$ -/
theorem projective_ray_mod_le (K : Nat) (ω : ProjectiveAdicRay K) : ∀ (r d : Nat),
    (ω.approx (r + d)) % (2 ^ (r * K)) = ω.approx r
  | r, 0 => Nat.mod_eq_of_lt (ω.inRange r)
  | r, d + 1 => by
      have ih := projective_ray_mod_le K ω r d
      have hcons := ω.consistent (r + d)
      have hdiv : 2 ^ (r * K) ∣ 2 ^ ((r + d) * K) := by
        apply Nat.pow_dvd_pow 2
        exact Nat.mul_le_mul_right K (by omega)
      have hmod_step : (ω.approx (r + d + 1)) % (2 ^ (r * K)) = (ω.approx (r + d)) % (2 ^ (r * K)) := by
        rw [← hcons]
        exact (Nat.mod_mod_of_dvd _ hdiv).symm
      have hassoc : r + (d + 1) = r + d + 1 := by omega
      rw [hassoc, hmod_step, ih]

/-- **Мост Тождественности к `q00__HyperCollatz` и классической задаче Коллатца:**
    Любая редукция сдвига $\sigma$ на пространстве символических кодов $\Phi_K$
    побитово эквивалентна $K$-кратной итерации классического оператора Терраса $T^K(x)$. -/
theorem cantor_shift_terras_equivalence (K x : Nat) :
    shiftLeft (orbitCode K x) = orbitCode K (terrasIter K x) :=
  orbitCode_shift_terras_comm K x

end CollatzRemake.q01__CantorShift.f094t__SymbolicSpace
