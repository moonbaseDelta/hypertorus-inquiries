import CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-!
# Решётка 3-адического покрытия резонансными диполями (`p11__Graph8_MacroTree.DipoleLattice`)

Доказывает полное накрытие классов вычетов по модулю 9 (и расщепление $2 \pmod 9$ по модулю 27)
универсальными резонансными генераторами диполей.
-/

namespace CollatzRemake.p11__Graph8_MacroTree.f038t__DipoleLattice

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-- **Диполь на вычете $n \equiv 4 \pmod 9$ (`dipole_mod9_4_plus_28`):**
    Суффикс `[R, K0, K1, K1]` против `[K1, K0, K1, R]` даёт шаг $\Delta N = +28$.
    При $n = 9q + 4$: $N_1 = 512q + 213$, $N_2 = 512q + 241$. -/
theorem dipole_mod9_4_plus_28 (P : List FreeOp) (n : Nat)
    (hres : resolveWordToNat P = some n) (hmod9 : n % 9 = 4) :
    resolveWordToNat (P ++ [.red, .black0, .black1, .black1]) = some ((512 * n - 131) / 9) ∧
    resolveWordToNat (P ++ [.black1, .black0, .black1, .red]) = some ((512 * n + 121) / 9) ∧
    (512 * n + 121) / 9 = (512 * n - 131) / 9 + 28 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 9 * q + 4 := ⟨n / 9, by omega⟩
  have hmod3 : n % 3 = 1 := by omega
  -- Левая ветвь: P ++ [R, K0, K1, K1]
  let wL1 := P ++ [.red]
  let nL1 := (4 * n - 1) / 3
  have hL1 : resolveWordToNat wL1 = some nL1 := resolveWordToNat_append_R P n hres hmod3
  have hnL1_q : nL1 = 12 * q + 5 := by dsimp only [nL1]; rw [hq]; omega
  have hmodL1 : nL1 % 3 = 2 := by omega
  let wL2 := wL1 ++ [.black0]
  let nL2 := (8 * nL1 - 1) / 3
  have hL2 : resolveWordToNat wL2 = some nL2 := resolveWordToNat_append_K0 wL1 nL1 hL1 hmodL1
  have hnL2_q : nL2 = 32 * q + 13 := by dsimp only [nL2]; rw [hnL1_q]; omega
  let wL3 := wL2 ++ [.black1]
  let nL3 := 4 * nL2 + 1
  have hL3 : resolveWordToNat wL3 = some nL3 := resolveWordToNat_append_K1 wL2 nL2 hL2
  have hnL3_q : nL3 = 128 * q + 53 := by dsimp only [nL3]; rw [hnL2_q]; omega
  let wL4 := wL3 ++ [.black1]
  let nL4 := 4 * nL3 + 1
  have hL4 : resolveWordToNat wL4 = some nL4 := resolveWordToNat_append_K1 wL3 nL3 hL3
  -- Правая ветвь: P ++ [K1, K0, K1, R]
  let wR1 := P ++ [.black1]
  let nR1 := 4 * n + 1
  have hR1 : resolveWordToNat wR1 = some nR1 := resolveWordToNat_append_K1 P n hres
  have hnR1_q : nR1 = 36 * q + 17 := by dsimp only [nR1]; rw [hq]; omega
  have hmodR1 : nR1 % 3 = 2 := by omega
  let wR2 := wR1 ++ [.black0]
  let nR2 := (8 * nR1 - 1) / 3
  have hR2 : resolveWordToNat wR2 = some nR2 := resolveWordToNat_append_K0 wR1 nR1 hR1 hmodR1
  have hnR2_q : nR2 = 96 * q + 45 := by dsimp only [nR2]; rw [hnR1_q]; omega
  let wR3 := wR2 ++ [.black1]
  let nR3 := 4 * nR2 + 1
  have hR3 : resolveWordToNat wR3 = some nR3 := resolveWordToNat_append_K1 wR2 nR2 hR2
  have hnR3_q : nR3 = 384 * q + 181 := by dsimp only [nR3]; rw [hnR2_q]; omega
  have hmodR3 : nR3 % 3 = 1 := by omega
  let wR4 := wR3 ++ [.red]
  let nR4 := (4 * nR3 - 1) / 3
  have hR4 : resolveWordToNat wR4 = some nR4 := resolveWordToNat_append_R wR3 nR3 hR3 hmodR3
  -- Сводим списки и числа
  have hwL : wL4 = P ++ [.red, .black0, .black1, .black1] := by
    dsimp only [wL4, wL3, wL2, wL1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hwR : wR4 = P ++ [.black1, .black0, .black1, .red] := by
    dsimp only [wR4, wR3, wR2, wR1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnL : nL4 = (512 * n - 131) / 9 := by dsimp only [nL4]; rw [hnL3_q, hq]; omega
  have hnR : nR4 = (512 * n + 121) / 9 := by dsimp only [nR4]; rw [hnR3_q, hq]; omega
  rw [hwL, hnL] at hL4
  rw [hwR, hnR] at hR4
  exact ⟨hL4, hR4, by rw [hq]; omega⟩

/-- **Диполь на вычете $n \equiv 5 \pmod 9$ (`dipole_mod9_5_plus_24`):**
    Суффикс `[K0, R, K1, K1]` против `[K1, K1, R, K0]` даёт шаг $\Delta N = +24$.
    При $n = 9q + 5$: $N_1 = 512q + 277$, $N_2 = 512q + 301$. -/
theorem dipole_mod9_5_plus_24 (P : List FreeOp) (n : Nat)
    (hres : resolveWordToNat P = some n) (hmod9 : n % 9 = 5) :
    resolveWordToNat (P ++ [.black0, .red, .black1, .black1]) = some ((512 * n - 67) / 9) ∧
    resolveWordToNat (P ++ [.black1, .black1, .red, .black0]) = some ((512 * n + 149) / 9) ∧
    (512 * n + 149) / 9 = (512 * n - 67) / 9 + 24 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 9 * q + 5 := ⟨n / 9, by omega⟩
  have hmod3 : n % 3 = 2 := by omega
  -- Левая ветвь: P ++ [K0, R, K1, K1]
  let wL1 := P ++ [.black0]
  let nL1 := (8 * n - 1) / 3
  have hL1 : resolveWordToNat wL1 = some nL1 := resolveWordToNat_append_K0 P n hres hmod3
  have hnL1_q : nL1 = 24 * q + 13 := by dsimp only [nL1]; rw [hq]; omega
  have hmodL1 : nL1 % 3 = 1 := by omega
  let wL2 := wL1 ++ [.red]
  let nL2 := (4 * nL1 - 1) / 3
  have hL2 : resolveWordToNat wL2 = some nL2 := resolveWordToNat_append_R wL1 nL1 hL1 hmodL1
  have hnL2_q : nL2 = 32 * q + 17 := by dsimp only [nL2]; rw [hnL1_q]; omega
  let wL3 := wL2 ++ [.black1]
  let nL3 := 4 * nL2 + 1
  have hL3 : resolveWordToNat wL3 = some nL3 := resolveWordToNat_append_K1 wL2 nL2 hL2
  have hnL3_q : nL3 = 128 * q + 69 := by dsimp only [nL3]; rw [hnL2_q]; omega
  let wL4 := wL3 ++ [.black1]
  let nL4 := 4 * nL3 + 1
  have hL4 : resolveWordToNat wL4 = some nL4 := resolveWordToNat_append_K1 wL3 nL3 hL3
  -- Правая ветвь: P ++ [K1, K1, R, K0]
  let wR1 := P ++ [.black1]
  let nR1 := 4 * n + 1
  have hR1 : resolveWordToNat wR1 = some nR1 := resolveWordToNat_append_K1 P n hres
  let wR2 := wR1 ++ [.black1]
  let nR2 := 4 * nR1 + 1
  have hR2 : resolveWordToNat wR2 = some nR2 := resolveWordToNat_append_K1 wR1 nR1 hR1
  have hnR2_q : nR2 = 144 * q + 85 := by dsimp only [nR2, nR1]; rw [hq]; omega
  have hmodR2 : nR2 % 3 = 1 := by omega
  let wR3 := wR2 ++ [.red]
  let nR3 := (4 * nR2 - 1) / 3
  have hR3 : resolveWordToNat wR3 = some nR3 := resolveWordToNat_append_R wR2 nR2 hR2 hmodR2
  have hnR3_q : nR3 = 192 * q + 113 := by dsimp only [nR3]; rw [hnR2_q]; omega
  have hmodR3 : nR3 % 3 = 2 := by omega
  let wR4 := wR3 ++ [.black0]
  let nR4 := (8 * nR3 - 1) / 3
  have hR4 : resolveWordToNat wR4 = some nR4 := resolveWordToNat_append_K0 wR3 nR3 hR3 hmodR3
  -- Сводим списки и числа
  have hwL : wL4 = P ++ [.black0, .red, .black1, .black1] := by
    dsimp only [wL4, wL3, wL2, wL1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hwR : wR4 = P ++ [.black1, .black1, .red, .black0] := by
    dsimp only [wR4, wR3, wR2, wR1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnL : nL4 = (512 * n - 67) / 9 := by dsimp only [nL4]; rw [hnL3_q, hq]; omega
  have hnR : nR4 = (512 * n + 149) / 9 := by dsimp only [nR4]; rw [hnR3_q, hq]; omega
  rw [hwL, hnL] at hL4
  rw [hwR, hnR] at hR4
  exact ⟨hL4, hR4, by rw [hq]; omega⟩

/-- **Диполь на вычете $n \equiv 8 \pmod 9$ (`dipole_mod9_8_plus_14`):**
    Суффикс `[B, K0, K1, K1]` против `[K0, K1, K1, B]` даёт шаг $\Delta N = +14$.
    При $n = 9q + 8$: $N_1 = 256q + 213$, $N_2 = 256q + 227$. -/
theorem dipole_mod9_8_plus_14 (P : List FreeOp) (n : Nat)
    (hres : resolveWordToNat P = some n) (hmod9 : n % 9 = 8) :
    resolveWordToNat (P ++ [.blue, .black0, .black1, .black1]) = some ((256 * n - 131) / 9) ∧
    resolveWordToNat (P ++ [.black0, .black1, .black1, .blue]) = some ((256 * n - 5) / 9) ∧
    (256 * n - 5) / 9 = (256 * n - 131) / 9 + 14 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 9 * q + 8 := ⟨n / 9, by omega⟩
  have hmod3 : n % 3 = 2 := by omega
  -- Левая ветвь: P ++ [B, K0, K1, K1]
  let wL1 := P ++ [.blue]
  let nL1 := (2 * n - 1) / 3
  have hL1 : resolveWordToNat wL1 = some nL1 := resolveWordToNat_append_B P n hres hmod3
  have hnL1_q : nL1 = 6 * q + 5 := by dsimp only [nL1]; rw [hq]; omega
  have hmodL1 : nL1 % 3 = 2 := by omega
  let wL2 := wL1 ++ [.black0]
  let nL2 := (8 * nL1 - 1) / 3
  have hL2 : resolveWordToNat wL2 = some nL2 := resolveWordToNat_append_K0 wL1 nL1 hL1 hmodL1
  have hnL2_q : nL2 = 16 * q + 13 := by dsimp only [nL2]; rw [hnL1_q]; omega
  let wL3 := wL2 ++ [.black1]
  let nL3 := 4 * nL2 + 1
  have hL3 : resolveWordToNat wL3 = some nL3 := resolveWordToNat_append_K1 wL2 nL2 hL2
  have hnL3_q : nL3 = 64 * q + 53 := by dsimp only [nL3]; rw [hnL2_q]; omega
  let wL4 := wL3 ++ [.black1]
  let nL4 := 4 * nL3 + 1
  have hL4 : resolveWordToNat wL4 = some nL4 := resolveWordToNat_append_K1 wL3 nL3 hL3
  -- Правая ветвь: P ++ [K0, K1, K1, B]
  let wR1 := P ++ [.black0]
  let nR1 := (8 * n - 1) / 3
  have hR1 : resolveWordToNat wR1 = some nR1 := resolveWordToNat_append_K0 P n hres hmod3
  have hnR1_q : nR1 = 24 * q + 21 := by dsimp only [nR1]; rw [hq]; omega
  let wR2 := wR1 ++ [.black1]
  let nR2 := 4 * nR1 + 1
  have hR2 : resolveWordToNat wR2 = some nR2 := resolveWordToNat_append_K1 wR1 nR1 hR1
  let wR3 := wR2 ++ [.black1]
  let nR3 := 4 * nR2 + 1
  have hR3 : resolveWordToNat wR3 = some nR3 := resolveWordToNat_append_K1 wR2 nR2 hR2
  have hnR3_q : nR3 = 384 * q + 341 := by dsimp only [nR3, nR2]; rw [hnR1_q]; omega
  have hmodR3 : nR3 % 3 = 2 := by omega
  let wR4 := wR3 ++ [.blue]
  let nR4 := (2 * nR3 - 1) / 3
  have hR4 : resolveWordToNat wR4 = some nR4 := resolveWordToNat_append_B wR3 nR3 hR3 hmodR3
  -- Сводим списки и числа
  have hwL : wL4 = P ++ [.blue, .black0, .black1, .black1] := by
    dsimp only [wL4, wL3, wL2, wL1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hwR : wR4 = P ++ [.black0, .black1, .black1, .blue] := by
    dsimp only [wR4, wR3, wR2, wR1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnL : nL4 = (256 * n - 131) / 9 := by dsimp only [nL4]; rw [hnL3_q, hq]; omega
  have hnR : nR4 = (256 * n - 5) / 9 := by dsimp only [nR4]; rw [hnR3_q, hq]; omega
  rw [hwL, hnL] at hL4
  rw [hwR, hnR] at hR4
  exact ⟨hL4, hR4, by rw [hq]; omega⟩

/-- **ПОЛНАЯ ТЕОРЕМА 3-АДИЧЕСКОГО ПОКРЫТИЯ (`full_mod9_resonance_lattice_coverage`):**
    Для **ЛЮБОГО** слова `P`, разрешающегося в нечётное число `n` (`resolveWordToNat P = some n`),
    если `P` не является доказанным тупиком (`3 ∣ n ∧ P.getLast? = some .blue`),
    то без каких-либо исключений по вычетам существуют два различных суффикса `W1 ≠ W2`
    и два нечётных натуральных числа `N1 < N2` с фиксированным резонансным шагом
    `N2 - N1 ∈ {2, 4, 14, 24, 28}`! -/
theorem full_mod9_resonance_lattice_coverage (P : List FreeOp) (n : Nat)
    (hres : resolveWordToNat P = some n)
    (hnot_dead : n % 3 = 0 → P.getLast? ≠ some .blue) :
    ∃ (W1 W2 : List FreeOp) (N1 N2 : Nat),
      W1 ≠ W2 ∧
      resolveWordToNat (P ++ W1) = some N1 ∧
      resolveWordToNat (P ++ W2) = some N2 ∧
      (N2 = N1 + 2 ∨ N2 = N1 + 4 ∨ N2 = N1 + 14 ∨ N2 = N1 + 24 ∨ N2 = N1 + 28) := by
  have hlt9 : n % 9 < 9 := Nat.mod_lt n (by decide)
  match h9 : n % 9 with
  | 0 =>
      obtain ⟨hL, hR, hdiff⟩ := dipole_plus_four P n hres h9
      refine ⟨_, _, _, _, by decide, hL, hR, Or.inr (Or.inl hdiff)⟩
  | 1 =>
      obtain ⟨hL, hR, hdiff⟩ := dipole_len3_plus_four P n hres h9
      refine ⟨_, _, _, _, by decide, hL, hR, Or.inr (Or.inl hdiff)⟩
  | 2 =>
      -- Шаг B переводит n ≡ 2 (mod 9) в n1 = (2n - 1)/3, накрывая {1, 4, 7} mod 9 по модулю 27!
      have hmod3 : n % 3 = 2 := by omega
      let P1 := P ++ [.blue]
      let n1 := (2 * n - 1) / 3
      have hB : resolveWordToNat P1 = some n1 := resolveWordToNat_append_B P n hres hmod3
      have hlt27 : n % 27 < 27 := Nat.mod_lt n (by decide)
      have hcases27 : n % 27 = 2 ∨ n % 27 = 11 ∨ n % 27 = 20 := by omega
      rcases hcases27 with h27 | h27 | h27
      · have h9' : n1 % 9 = 1 := by dsimp only [n1]; omega
        obtain ⟨hL, hR, hdiff⟩ := dipole_len3_plus_four P1 n1 hB h9'
        dsimp only [P1] at hL hR
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hL hR
        refine ⟨_, _, _, _, by decide, hL, hR, Or.inr (Or.inl hdiff)⟩
      · have h9' : n1 % 9 = 7 := by dsimp only [n1]; omega
        obtain ⟨hL, hR, hdiff⟩ := dipole_plus_two P1 n1 hB h9'
        dsimp only [P1] at hL hR
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hL hR
        refine ⟨_, _, _, _, by decide, hL, hR, Or.inl hdiff⟩
      · have h9' : n1 % 9 = 4 := by dsimp only [n1]; omega
        obtain ⟨hL, hR, hdiff⟩ := dipole_mod9_4_plus_28 P1 n1 hB h9'
        dsimp only [P1] at hL hR
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hL hR
        refine ⟨_, _, _, _, by decide, hL, hR, Or.inr (Or.inr (Or.inr (Or.inr hdiff)))⟩
  | 3 =>
      have _ := hnot_dead (by omega)
      let P1 := P ++ [.black1]
      let n1 := 4 * n + 1
      have hK1 : resolveWordToNat P1 = some n1 := resolveWordToNat_append_K1 P n hres
      have h9' : n1 % 9 = 4 := by dsimp only [n1]; omega
      obtain ⟨hL, hR, hdiff⟩ := dipole_mod9_4_plus_28 P1 n1 hK1 h9'
      dsimp only [P1] at hL hR
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hL hR
      refine ⟨_, _, _, _, by decide, hL, hR, Or.inr (Or.inr (Or.inr (Or.inr hdiff)))⟩
  | 4 =>
      obtain ⟨hL, hR, hdiff⟩ := dipole_mod9_4_plus_28 P n hres h9
      refine ⟨_, _, _, _, by decide, hL, hR, Or.inr (Or.inr (Or.inr (Or.inr hdiff)))⟩
  | 5 =>
      obtain ⟨hL, hR, hdiff⟩ := dipole_mod9_5_plus_24 P n hres h9
      refine ⟨_, _, _, _, by decide, hL, hR, Or.inr (Or.inr (Or.inr (Or.inl hdiff)))⟩
  | 6 =>
      have _ := hnot_dead (by omega)
      let P1 := P ++ [.black1]
      let n1 := 4 * n + 1
      have hK1 : resolveWordToNat P1 = some n1 := resolveWordToNat_append_K1 P n hres
      have h9' : n1 % 9 = 7 := by dsimp only [n1]; omega
      obtain ⟨hL, hR, hdiff⟩ := dipole_plus_two P1 n1 hK1 h9'
      dsimp only [P1] at hL hR
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hL hR
      refine ⟨_, _, _, _, by decide, hL, hR, Or.inl hdiff⟩
  | 7 =>
      obtain ⟨hL, hR, hdiff⟩ := dipole_plus_two P n hres h9
      refine ⟨_, _, _, _, by decide, hL, hR, Or.inl hdiff⟩
  | 8 =>
      obtain ⟨hL, hR, hdiff⟩ := dipole_mod9_8_plus_14 P n hres h9
      refine ⟨_, _, _, _, by decide, hL, hR, Or.inr (Or.inr (Or.inl hdiff))⟩
  | k + 9 => omega

end CollatzRemake.p11__Graph8_MacroTree.f038t__DipoleLattice
