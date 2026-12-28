import CollatzRemake.p13__Graph10_MergeUltrametric.f046t__Defs

/-!
# Классификация 2-шаговых сжимающих мостов (`p13__Graph10_MergeUltrametric.f047t__Bridges`)

Доказывает существование универсальных 2-буквенных сжимающих мостов внутри ультраметрических
шаров для всех трёх «сжимающих» остатков по модулю 9 ($2, 4, 8 \pmod 9$):
* `bridge_BR_mod9_2`: $x \equiv 2 \pmod 9 \implies x \xrightarrow{[B, R]} \frac{8x - 7}{9} < x$ ($11 \to 9$, $29 \to 25$).
* `bridge_RB_mod9_4`: $x \equiv 4 \pmod 9 \implies x \xrightarrow{[R, B]} \frac{8x - 5}{9} < x$ ($13 \to 11$, $31 \to 27$).
* `bridge_BB_mod9_8`: $x \equiv 8 \pmod 9 \implies x \xrightarrow{[B, B]} \frac{4x - 5}{9} < x$ ($17 \to 7$, $35 \to 15$).
* `two_step_contraction_bridges_mod9`: объединяющая теорема существования 2-буквенного
  сжимающего моста для любого узла $x$ с $x \bmod 9 \in \{2, 4, 8\}$.
-/

namespace CollatzRemake.p13__Graph10_MergeUltrametric

open CollatzRemake.p06__Graph4_Unrestricted
open CollatzRemake.p02__Bridges.f021t__LSystemToNat
open CollatzRemake.p11__Graph8_MacroTree.f035t__Theorems

/-- **Мост 1 (`bridge_BR_mod9_2`):**
    Для любого $x \equiv 2 \pmod 9$ (достижимого префиксом $P$) 2-буквенный фрагмент `[.blue, .red]`
    гарантированно порождает меньшее нечётное число $y = \frac{8x - 7}{9} < x$. -/
theorem bridge_BR_mod9_2 (P : List FreeOp) (x : Nat)
    (hres : resolveWordToNat P = some x) (hmod9 : x % 9 = 2) :
    resolveWordToNat (P ++ [.blue, .red]) = some ((8 * x - 7) / 9) ∧
    (8 * x - 7) / 9 < x := by
  have hmod3 : x % 3 = 2 := by omega
  let PB := P ++ [.blue]
  let xB := (2 * x - 1) / 3
  have hB : resolveWordToNat PB = some xB :=
    resolveWordToNat_append_B P x hres hmod3
  have hxB_eq : 3 * xB = 2 * x - 1 := by dsimp only [xB]; omega
  have hmod3_B : xB % 3 = 1 := by
    have hrem : (3 * xB) % 9 = (2 * x - 1) % 9 := congrArg (· % 9) hxB_eq
    omega
  have hR : resolveWordToNat (PB ++ [.red]) = some ((4 * xB - 1) / 3) :=
    resolveWordToNat_append_R PB xB hB hmod3_B
  have hlist : P ++ [.blue, .red] = PB ++ [.red] := by
    dsimp only [PB]
    simp [List.append_assoc]
  rw [hlist, hR]
  have hval : (4 * xB - 1) / 3 = (8 * x - 7) / 9 := by
    have hlin : 9 * ((4 * xB - 1) / 3) = 8 * x - 7 := by omega
    omega
  rw [hval]
  refine ⟨rfl, ?_⟩
  omega

/-- **Мост 3 (`bridge_BB_mod9_8`):**
    Для любого $x \equiv 8 \pmod 9$ (достижимого префиксом $P$) 2-буквенный фрагмент `[.blue, .blue]`
    гарантированно порождает строго меньшее нечётное число $y = \frac{4x - 5}{9} < x$ (коэффициент сжатия $4/9$). -/
theorem bridge_BB_mod9_8 (P : List FreeOp) (x : Nat)
    (hres : resolveWordToNat P = some x) (hmod9 : x % 9 = 8) :
    resolveWordToNat (P ++ [.blue, .blue]) = some ((4 * x - 5) / 9) ∧
    (4 * x - 5) / 9 < x := by
  have hmod3 : x % 3 = 2 := by omega
  let PB := P ++ [.blue]
  let xB := (2 * x - 1) / 3
  have hB : resolveWordToNat PB = some xB :=
    resolveWordToNat_append_B P x hres hmod3
  have hxB_eq : 3 * xB = 2 * x - 1 := by dsimp only [xB]; omega
  have hmod3_B : xB % 3 = 2 := by
    have hrem : (3 * xB) % 9 = (2 * x - 1) % 9 := congrArg (· % 9) hxB_eq
    omega
  have hB2 : resolveWordToNat (PB ++ [.blue]) = some ((2 * xB - 1) / 3) :=
    resolveWordToNat_append_B PB xB hB hmod3_B
  have hlist : P ++ [.blue, .blue] = PB ++ [.blue] := by
    dsimp only [PB]
    simp [List.append_assoc]
  rw [hlist, hB2]
  have hval : (2 * xB - 1) / 3 = (4 * x - 5) / 9 := by
    have hlin : 9 * ((2 * xB - 1) / 3) = 4 * x - 5 := by omega
    omega
  rw [hval]
  refine ⟨rfl, ?_⟩
  omega

/-- **Объединяющая теорема 2-шаговых сжимающих мостов (`two_step_contraction_bridges_mod9`):**
    Для любого узла $x$ в ультраметрическом дереве, чей остаток $x \bmod 9 \in \{2, 4, 8\}$,
    существует 2-буквенный фрагмент `bridge : List FreeOp` (длины 2), который порождает
    потомка $y < x$ в том же ультраметрическом шаре (`lcaDepth P (P ++ bridge) = P.length`). -/
theorem two_step_contraction_bridges_mod9 (P : List FreeOp) (x : Nat)
    (hres : resolveWordToNat P = some x)
    (hmod9 : x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 8) :
    ∃ (bridge : List FreeOp) (y : Nat),
      bridge.length = 2 ∧
      resolveWordToNat (P ++ bridge) = some y ∧
      y < x := by
  rcases hmod9 with h2 | h4 | h8
  · obtain ⟨hbr, hlt⟩ := bridge_BR_mod9_2 P x hres h2
    exact ⟨[.blue, .red], (8 * x - 7) / 9, rfl, hbr, hlt⟩
  · obtain ⟨hrb, hlt⟩ := bridge_RB_mod9_4 P x hres h4
    exact ⟨[.red, .blue], (8 * x - 5) / 9, rfl, hrb, hlt⟩
  · obtain ⟨hbb, hlt⟩ := bridge_BB_mod9_8 P x hres h8
    exact ⟨[.blue, .blue], (4 * x - 5) / 9, rfl, hbb, hlt⟩

/-- **Лемма о сохранении ультраметрического шара (`lcaDepth_append_bridge`):**
    Любой потомок $P +\!+ \text{bridge}$ остаётся внутри ультраметрического шара узла $P$:
    $\text{lcaDepth}(P, P +\!+ \text{bridge}) = |P|$. -/
theorem lcaDepth_append_bridge : ∀ (P bridge : List FreeOp),
    lcaDepth P (P ++ bridge) = P.length
  | [], _ => rfl
  | x :: xs, bridge => by
      simp only [lcaDepth, lcaWord, List.cons_append, beq_self_eq_true, ↓reduceIte, List.length_cons]
      exact congrArg (· + 1) (lcaDepth_append_bridge xs bridge)


/-- **Мост 4a (`bridge_mod27_5`):**
    Для любого $x \equiv 5 \pmod{27}$ 4-буквенный фрагмент `[.blue, .black1, .red, .blue]`
    переводит $x$ через трубку `[B, K1]` в $x_{BK} \equiv 4 \pmod 9$, а затем мостом `[R, B]`
    в $y = \frac{64x - 23}{27}$ внутри того же ультраметрического шара. -/
theorem bridge_mod27_5 (P : List FreeOp) (x : Nat)
    (hres : resolveWordToNat P = some x) (hmod27 : x % 27 = 5) :
    resolveWordToNat (P ++ [.blue, .black1, .red, .blue]) = some ((64 * x - 23) / 27) := by
  have hmod3 : x % 3 = 2 := by omega
  let PB := P ++ [.blue]
  let xB := (2 * x - 1) / 3
  have hB : resolveWordToNat PB = some xB :=
    resolveWordToNat_append_B P x hres hmod3
  let PBK := PB ++ [.black1]
  let xBK := 4 * xB + 1
  have hBK : resolveWordToNat PBK = some xBK :=
    resolveWordToNat_append_K1 PB xB hB
  have hxB_eq : 3 * xB = 2 * x - 1 := by dsimp only [xB]; omega
  have hxBK_eq : 3 * xBK = 8 * x - 1 := by dsimp only [xBK]; omega
  have hmod9_BK : xBK % 9 = 4 := by
    have hq : x = 27 * (x / 27) + 5 := by omega
    have hlin : xBK = 72 * (x / 27) + 13 := by omega
    omega
  obtain ⟨hRB, _⟩ := bridge_RB_mod9_4 PBK xBK hBK hmod9_BK
  have hlist : P ++ [.blue, .black1, .red, .blue] = PBK ++ [.red, .blue] := by
    dsimp only [PBK, PB]
    simp [List.append_assoc]
  rw [hlist, hRB]
  congr 1
  have hlin2 : 27 * ((8 * xBK - 5) / 9) = 64 * x - 23 := by omega
  omega

/-- **Мост 4 (`bridge_K1_mod9_1`):**
    Для любого $x \equiv 1 \pmod 9$ 1-шаговый опорный мост `[.black1]` переводит $x$
    в $y = 4x + 1 \equiv 5 \pmod 9$ внутри ультраметрического шара узла $P$. -/
theorem bridge_K1_mod9_1 (P : List FreeOp) (x : Nat)
    (hres : resolveWordToNat P = some x) :
    resolveWordToNat (P ++ [.black1]) = some (4 * x + 1) :=
  resolveWordToNat_append_K1 P x hres

/-- **Мост 5 (`bridge_BK1_mod9_5`):**
    Для любого $x \equiv 5 \pmod 9$ 2-шаговый трубчатый мост `[.blue, .black1]`
    переводит $x$ через кратный 3 узел в нечётного потомка $y = \frac{8x - 1}{3}$
    внутри ультраметрического шара узла $P$. -/
theorem bridge_BK1_mod9_5 (P : List FreeOp) (x : Nat)
    (hres : resolveWordToNat P = some x) (hmod9 : x % 9 = 5) :
    resolveWordToNat (P ++ [.blue, .black1]) = some ((8 * x - 1) / 3) := by
  have hmod3 : x % 3 = 2 := by omega
  let PB := P ++ [.blue]
  let xB := (2 * x - 1) / 3
  have hB : resolveWordToNat PB = some xB :=
    resolveWordToNat_append_B P x hres hmod3
  have hBK : resolveWordToNat (PB ++ [.black1]) = some (4 * xB + 1) :=
    resolveWordToNat_append_K1 PB xB hB
  have hlist : P ++ [.blue, .black1] = PB ++ [.black1] := by
    dsimp only [PB]; simp [List.append_assoc]
  rw [hlist, hBK]
  congr 1
  have hxB_eq : 3 * xB = 2 * x - 1 := by dsimp only [xB]; omega
  omega

/-- **Мост 6 (`bridge_RK1_mod9_7`):**
    Для любого $x \equiv 7 \pmod 9$ 2-шаговый трубчатый мост `[.red, .black1]`
    переводит $x$ через кратный 3 узел в нечётного потомка $y = \frac{16x - 1}{3}$
    внутри ультраметрического шара узла $P$. -/
theorem bridge_RK1_mod9_7 (P : List FreeOp) (x : Nat)
    (hres : resolveWordToNat P = some x) (hmod9 : x % 9 = 7) :
    resolveWordToNat (P ++ [.red, .black1]) = some ((16 * x - 1) / 3) := by
  have hmod3 : x % 3 = 1 := by omega
  let PR := P ++ [.red]
  let xR := (4 * x - 1) / 3
  have hR : resolveWordToNat PR = some xR :=
    resolveWordToNat_append_R P x hres hmod3
  have hRK : resolveWordToNat (PR ++ [.black1]) = some (4 * xR + 1) :=
    resolveWordToNat_append_K1 PR xR hR
  have hlist : P ++ [.red, .black1] = PR ++ [.black1] := by
    dsimp only [PR]; simp [List.append_assoc]
  rw [hlist, hRK]
  congr 1
  have hxR_eq : 3 * xR = 4 * x - 1 := by dsimp only [xR]; omega
  omega

/-- **теорема 100%-го покрытия опорными мостами (`all_active_mod9_bridges`):**
    Для ЛЮБОГО активного узла $x$ дерева ($x \% 3 \neq 0$, по всем 6 активным остаткам
    $x \bmod 9 \in \{1, 2, 4, 5, 7, 8\}$) существует конструктивный 1- или 2-буквенный мост
    `bridge : List FreeOp` ($1 \le |\text{bridge}| \le 2$), который гарантированно разрешается
    в нечётного потомка $y$ строго внутри ультраметрического шара узла $P$
    (`lcaDepth P (P ++ bridge) = P.length`). -/
theorem all_active_mod9_bridges (P : List FreeOp) (x : Nat)
    (hres : resolveWordToNat P = some x) (hnot3 : x % 3 ≠ 0) :
    ∃ (bridge : List FreeOp) (y : Nat),
      1 ≤ bridge.length ∧ bridge.length ≤ 2 ∧
      resolveWordToNat (P ++ bridge) = some y ∧
      lcaDepth P (P ++ bridge) = P.length := by
  have hlt9 : x % 9 < 9 := Nat.mod_lt x (by decide)
  have hcases : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by
    omega
  rcases hcases with h1 | h2 | h4 | h5 | h7 | h8
  · exact ⟨[.black1], 4 * x + 1,
      by decide, by decide, bridge_K1_mod9_1 P x hres, lcaDepth_append_bridge P _⟩
  · exact ⟨[.blue, .red], (8 * x - 7) / 9,
      by decide, by decide, (bridge_BR_mod9_2 P x hres h2).1, lcaDepth_append_bridge P _⟩
  · exact ⟨[.red, .blue], (8 * x - 5) / 9,
      by decide, by decide, (bridge_RB_mod9_4 P x hres h4).1, lcaDepth_append_bridge P _⟩
  · exact ⟨[.blue, .black1], (8 * x - 1) / 3,
      by decide, by decide, bridge_BK1_mod9_5 P x hres h5, lcaDepth_append_bridge P _⟩
  · exact ⟨[.red, .black1], (16 * x - 1) / 3,
      by decide, by decide, bridge_RK1_mod9_7 P x hres h7, lcaDepth_append_bridge P _⟩
  · exact ⟨[.blue, .blue], (4 * x - 5) / 9,
      by decide, by decide, (bridge_BB_mod9_8 P x hres h8).1, lcaDepth_append_bridge P _⟩

end CollatzRemake.p13__Graph10_MergeUltrametric
