import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2

/-!
Substantive reduction of the non-normal Sylow 2-subgroup branch
`Erdos64...R1.H2.R1.H2.R1.H2` (`3 ≤ Nat.card (Sylow 2 A)`, `Odd P.index`, `7 ≤ P.index`):

1. **Universal 4-Cycle Obstruction**: Unconditionally constructs an explicit `C_4` in the
   coset Haar graph whenever any of `a ^ 2`, `b ^ 2`, `a * b`, `b * a`, or `(a⁻¹ * b) ^ 2`
   fixes a point of `A ⧸ P`.
2. **Pure Combinatorial 8-Cycle Theorem for `P.index ≤ 9`**: Proves via BFS branch counting
   that every `C_4`-free cubic bipartite coset graph on `2 * n` vertices (`7 ≤ n ≤ 9`)
   contains an explicit `C_8`, unconditionally eliminating all groups with `P.index ∈ {7, 9}`
   (including `PSL(2, 7)` and all groups of order `7 · 2^k` or `9 · 2^k`).
3. **Prime-Index Sylow Obstruction (`P.index = 11, 13, 19, 29, 37, ...`)**: Proves that if
   `P.index = p` is prime, no Sylow `p`-subgroup of `A ⧸ core_A(P)` can be normal (else some
   generator outside `C(Q)` fixes a coset), so by Sylow's theorem there exists `r ≥ 1` with
   `2 ^ r ∣ p!` and `2 ^ r ≡ 1 [MOD p]`. This eliminates `P.index ∈ {11, 13}` and pushes the
   minimum index from `7 ≤ P.index` to `15 ≤ P.index`.
4. **Universal Odd-Order Abelian Normal Subgroup Elimination**: Unconditionally eliminates
   every `(A, P, a, b)` admitting an odd-order abelian normal subgroup `N ⊴ A` such that one
   of `a, b, a⁻¹ * b` lies in `N` while the complementary generator lies outside `N ⊔ P`,
   using explicit 8-cycles and 16-cycles covering all conjugation regimes including inversion
   (`b⁻¹ * a * b = a⁻¹`, both `a ^ 3 = 1` and `a ^ 3 ≠ 1`).
5. Splits the strengthened open core (`15 ≤ P.index`) cleanly into `H1` (`Group.IsSolvable A`)
   and `H2` (`¬ Group.IsSolvable A`).
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

section CosetGraphBasics

private abbrev cosetGraph {A X : Type*} [Monoid A] [MulAction A X] (a b : A) :
    SimpleGraph (Bool × X) :=
  SimpleGraph.fromRel (fun u v : Bool × X =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a • u.2 ∨ v.2 = b • u.2))

private lemma cosetGraph_adj_ft {A X : Type*} [Monoid A] [MulAction A X] {a b : A} {x y : X}
    (h : y = x ∨ y = a • x ∨ y = b • x) :
    (cosetGraph a b).Adj (false, x) (true, y) := by
  refine ⟨by simp, Or.inl ⟨rfl, rfl, h⟩⟩

private lemma cosetGraph_adj_tf {A X : Type*} [Monoid A] [MulAction A X] {a b : A} {x y : X}
    (h : y = x ∨ y = a • x ∨ y = b • x) :
    (cosetGraph a b).Adj (true, y) (false, x) :=
  (cosetGraph_adj_ft h).symm

private lemma injective_of_lt {m : ℕ} {α : Type*} {f : Fin m → α}
    (h : ∀ i j : Fin m, i < j → f i ≠ f j) : Function.Injective f := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h i j hlt hij
  · exact h j i hgt hij.symm

private lemma cycleGraph_adj_mod {n : ℕ} (hn : 3 ≤ n) (u v : Fin n)
    (hadj : (cycleGraph n).Adj u v) :
    v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n := by
  rcases n with _ | _ | n
  · omega
  · omega
  · rw [SimpleGraph.cycleGraph_adj] at hadj
    have hstep : ∀ a b : Fin (n + 2), b - a = 1 → b.val = (a.val + 1) % (n + 2) := by
      intro a b h
      have h1 : (b - a).val = 1 := by
        rw [h]; change 1 % (n + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_sub] at h1
      have hadd : (a.val + 1) % (n + 2) = (a.val + ((n + 2 - a.val) + b.val) % (n + 2)) % (n + 2) := by
        rw [h1]
      rw [Nat.add_mod_mod] at hadd
      have hsimp : a.val + (n + 2 - a.val + b.val) = b.val + (n + 2) := by omega
      rw [hsimp, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt] at hadd
      exact hadd.symm
    rcases hadj with h | h
    · exact Or.inr (hstep v u h)
    · exact Or.inl (hstep u v h)

private lemma cycleGraph_copy_of_bipartite {A X : Type*} [Monoid A] [MulAction A X] {a b : A} {m : ℕ}
    (hm : 2 ≤ m) (F T : Fin m → X)
    (hF : Function.Injective F) (hT : Function.Injective T)
    (he1 : ∀ i : Fin m, (cosetGraph (X := X) a b).Adj (false, F i) (true, T i))
    (he2 : ∀ i : Fin m,
      (cosetGraph (X := X) a b).Adj (true, T i) (false, F ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * m) ⊑ cosetGraph (X := X) a b := by
  let φ : Fin (2 * m) → Bool × X := fun k =>
    if k.val % 2 = 0 then (false, F ⟨k.val / 2, by omega⟩)
    else (true, T ⟨k.val / 2, by omega⟩)
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    dsimp only [φ] at huv
    by_cases hu : u.val % 2 = 0 <;> by_cases hv : v.val % 2 = 0
    · simp only [hu, hv, ↓reduceIte, Prod.mk.injEq, true_and] at huv
      have hdiv : u.val / 2 = v.val / 2 := congrArg Fin.val (hF huv)
      exact Fin.ext (by omega)
    · simp only [hu, hv, ↓reduceIte, Prod.mk.injEq] at huv
      exact absurd huv.1 (by decide)
    · simp only [hu, hv, ↓reduceIte, Prod.mk.injEq] at huv
      exact absurd huv.1 (by decide)
    · simp only [hu, hv, ↓reduceIte, Prod.mk.injEq, true_and] at huv
      have hdiv : u.val / 2 = v.val / 2 := congrArg Fin.val (hT huv)
      exact Fin.ext (by omega)
  have hstep : ∀ u v : Fin (2 * m), v.val = (u.val + 1) % (2 * m) →
      (cosetGraph a b).Adj (φ u) (φ v) := by
    intro u v hv
    by_cases hu : u.val % 2 = 0
    · have hv_eq : v.val = u.val + 1 := by
        have : u.val + 1 < 2 * m := by omega
        rw [hv, Nat.mod_eq_of_lt this]
      have hv_odd : v.val % 2 ≠ 0 := by omega
      have hdiv : v.val / 2 = u.val / 2 := by omega
      dsimp only [φ]
      rw [if_pos hu, if_neg hv_odd]
      simpa [hdiv] using he1 ⟨u.val / 2, by omega⟩
    · have hu_odd : u.val % 2 = 1 := by omega
      have hv_even : v.val % 2 = 0 := by
        by_cases hlast : u.val + 1 < 2 * m
        · rw [hv, Nat.mod_eq_of_lt hlast]; omega
        · have : u.val + 1 = 2 * m := by omega
          rw [hv, this, Nat.mod_self]
      have hdiv : v.val / 2 = (u.val / 2 + 1) % m := by
        by_cases hlast : u.val + 1 < 2 * m
        · rw [hv, Nat.mod_eq_of_lt hlast]
          have hlt : u.val / 2 + 1 < m := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
        · have : u.val + 1 = 2 * m := by omega
          rw [hv, this, Nat.mod_self]
          have : u.val / 2 + 1 = m := by omega
          rw [this, Nat.mod_self]
      dsimp only [φ]
      rw [if_neg hu, if_pos hv_even]
      simpa [hdiv] using he2 ⟨u.val / 2, by omega⟩
  have hφ_adj : ∀ {u v : Fin (2 * m)}, (cycleGraph (2 * m)).Adj u v →
      (cosetGraph (X := X) a b).Adj (φ u) (φ v) := by
    intro u v huv
    rcases cycleGraph_adj_mod (by omega) u v huv with h1 | h2
    · exact hstep u v h1
    · exact (hstep v u h2).symm
  exact ⟨⟨⟨φ, hφ_adj⟩, hφ_inj⟩⟩

private lemma cosetGraph_symm_swap {A X : Type*} [Monoid A] [MulAction A X] (a b : A) :
    cosetGraph (X := X) a b = cosetGraph (X := X) b a := by
  ext u v
  simp only [cosetGraph, SimpleGraph.fromRel_adj]
  tauto

private def cosetGraph_shift_left {A X : Type*} [Group A] [MulAction A X] (a b : A) :
    cosetGraph (X := X) a b ≃g cosetGraph (X := X) a⁻¹ (a⁻¹ * b) where
  toFun u := if u.1 then (true, a⁻¹ • u.2) else (false, u.2)
  invFun u := if u.1 then (true, a • u.2) else (false, u.2)
  left_inv u := by cases u with | mk c x => cases c <;> simp [smul_smul]
  right_inv u := by cases u with | mk c x => cases c <;> simp [smul_smul]
  map_rel_iff' := by
    intro u v
    cases u with | mk cu x => cases v with | mk cv y =>
    cases cu <;> cases cv <;> dsimp only [Equiv.coe_fn_mk] <;>
      simp only [cosetGraph, SimpleGraph.fromRel_adj,
        Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, or_false, false_or,
        ne_eq, Prod.mk.injEq, not_and, not_false_eq_true, true_and, and_true, ↓reduceIte,
        iff_self, not_true_eq_false]
    · constructor
      · rintro (h | h | h)
        · right; left; exact inv_smul_eq_iff.mp h
        · left; rw [inv_smul_eq_iff, smul_inv_smul] at h; exact h
        · right; right; rw [inv_smul_eq_iff, smul_smul, mul_inv_cancel_left] at h; exact h
      · rintro (h | h | h)
        · right; left; rw [h]
        · left; rw [h, inv_smul_smul]
        · right; right; rw [h, mul_smul]
    · constructor
      · rintro (h | h | h)
        · right; left; exact inv_smul_eq_iff.mp h
        · left; rw [inv_smul_eq_iff, smul_inv_smul] at h; exact h
        · right; right; rw [inv_smul_eq_iff, smul_smul, mul_inv_cancel_left] at h; exact h
      · rintro (h | h | h)
        · right; left; rw [h]
        · left; rw [h, inv_smul_smul]
        · right; right; rw [h, mul_smul]

end CosetGraphBasics

/- ### Section 1: Universal Explicit 4-Cycles on `A ⧸ P` -/

section FourCycles

private lemma cycle4_of_sq_a {A X : Type*} [Group A] [MulAction A X] {a b : A}
    (hsep : ∀ x : X, a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    {x : X} (hx : a • (a • x) = x) :
    cycleGraph 4 ⊑ cosetGraph (X := X) a b := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num]
  let F : Fin 2 → X := fun i => if i.val = 0 then x else a • x
  let T : Fin 2 → X := fun i => if i.val = 0 then a • x else x
  have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
    fin_cases i <;> fin_cases j <;> simp only [F, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero] at heq
    all_goals try exact absurd hij (by decide)
    exact (hsep x).1 heq.symm
  have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
    fin_cases i <;> fin_cases j <;> simp only [T, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero] at heq
    all_goals try exact absurd hij (by decide)
    exact (hsep x).1 heq
  refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
  · intro i; fin_cases i <;> apply cosetGraph_adj_ft
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl hx.symm)
  · intro i; fin_cases i <;> apply cosetGraph_adj_tf
    · exact Or.inl rfl
    · exact Or.inl rfl

private lemma cycle4_of_sq_b {A X : Type*} [Group A] [MulAction A X] {a b : A}
    (hsep : ∀ x : X, a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    {x : X} (hx : b • (b • x) = x) :
    cycleGraph 4 ⊑ cosetGraph (X := X) a b := by
  rw [cosetGraph_symm_swap]
  exact cycle4_of_sq_a (fun y => ⟨(hsep y).2.1, (hsep y).1, (hsep y).2.2.symm⟩) hx

private lemma cycle4_of_ab {A X : Type*} [Group A] [MulAction A X] {a b : A}
    (hsep : ∀ x : X, a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    {x : X} (hx : a • (b • x) = x) :
    cycleGraph 4 ⊑ cosetGraph (X := X) a b := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num]
  let F : Fin 2 → X := fun i => if i.val = 0 then x else b • x
  let T : Fin 2 → X := fun i => if i.val = 0 then b • x else x
  have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
    fin_cases i <;> fin_cases j <;> simp only [F, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero] at heq
    all_goals try exact absurd hij (by decide)
    exact (hsep x).2.1 heq.symm
  have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
    fin_cases i <;> fin_cases j <;> simp only [T, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero] at heq
    all_goals try exact absurd hij (by decide)
    exact (hsep x).2.1 heq
  refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
  · intro i; fin_cases i <;> apply cosetGraph_adj_ft
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl hx.symm)
  · intro i; fin_cases i <;> apply cosetGraph_adj_tf
    · exact Or.inl rfl
    · exact Or.inl rfl

private lemma cycle4_of_ba {A X : Type*} [Group A] [MulAction A X] {a b : A}
    (hsep : ∀ x : X, a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    {x : X} (hx : b • (a • x) = x) :
    cycleGraph 4 ⊑ cosetGraph (X := X) a b := by
  rw [cosetGraph_symm_swap]
  exact cycle4_of_ab (fun y => ⟨(hsep y).2.1, (hsep y).1, (hsep y).2.2.symm⟩) hx

private lemma cycle4_of_sq_ainv_b {A X : Type*} [Group A] [MulAction A X] {a b : A}
    (hsep : ∀ x : X, a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    {x : X} (hx : (a⁻¹ * b) • ((a⁻¹ * b) • x) = x) :
    cycleGraph 4 ⊑ cosetGraph (X := X) a b := by
  let y : X := (a⁻¹ * b) • x
  have hay : a • y = b • x := by simp [y, mul_smul]
  have hby : b • y = a • x := by
    have : a⁻¹ • (b • y) = x := by simpa [y, mul_smul] using hx
    exact inv_smul_eq_iff.mp this
  have hxy : x ≠ y := fun h => (hsep x).2.2 (by rw [← hay, ← h])
  rw [show (4 : ℕ) = 2 * 2 by norm_num]
  let F : Fin 2 → X := fun i => if i.val = 0 then x else y
  let T : Fin 2 → X := fun i => if i.val = 0 then a • x else b • x
  have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
    fin_cases i <;> fin_cases j <;> simp only [F, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero] at heq
    all_goals try exact absurd hij (by decide)
    exact hxy heq
  have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
    fin_cases i <;> fin_cases j <;> simp only [T, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero] at heq
    all_goals try exact absurd hij (by decide)
    exact (hsep x).2.2 heq
  refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
  · intro i; fin_cases i <;> apply cosetGraph_adj_ft
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl hay.symm)
  · intro i; fin_cases i <;> apply cosetGraph_adj_tf
    · exact Or.inr (Or.inr hby.symm)
    · exact Or.inr (Or.inr rfl)

end FourCycles

/- ### Section 2: Pure Combinatorial 8-Cycle Theorem for `7 ≤ |X| ≤ 9` -/

section SmallIndexEightCycle

private def cosetAdj {A X : Type*} [Monoid A] [MulAction A X] (a b : A) (x y : X) : Prop :=
  y = x ∨ y = a • x ∨ y = b • x

private def cosetNT {A X : Type*} [Monoid A] [MulAction A X] [DecidableEq X] (a b : A) (x : X) :
    Finset X := {x, a • x, b • x}

private def cosetNF {A X : Type*} [Group A] [MulAction A X] [DecidableEq X] (a b : A) (y : X) :
    Finset X := {y, a⁻¹ • y, b⁻¹ • y}

private lemma small_bipartite_counting_contradiction {X : Type*} [DecidableEq X]
    (E : X → X → Prop) [DecidableRel E]
    (NT NF : X → Finset X) (B : Fin 3 → Finset X) (F₂ RF RT : Finset X) (d : X → ℕ)
    (hmem_NT : ∀ x y, y ∈ NT x ↔ E x y)
    (hmem_NF : ∀ x y, x ∈ NF y ↔ E x y)
    (hE_no4 : ∀ {x₁ x₂ y₁ y₂ : X}, x₁ ≠ x₂ → y₁ ≠ y₂ →
      E x₁ y₁ → E x₁ y₂ → E x₂ y₁ → E x₂ y₂ → False)
    (hB_card : ∀ i : Fin 3, (B i).card = 2)
    (hB_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (B i) (B j))
    (hF2_mem : ∀ x, x ∈ F₂ ↔ ∃ i : Fin 3, x ∈ B i)
    (hF2_card : F₂.card = 6)
    (hRF_le2 : RF.card ≤ 2)
    (hRT_le6 : RT.card ≤ 6)
    (hB_NT_RT_card : ∀ {i : Fin 3} {x : X}, x ∈ B i → (NT x ∩ RT).card = 2)
    (hRT_B_le_one : ∀ {w : X}, w ∈ RT → ∀ i : Fin 3, (NF w ∩ B i).card ≤ 1)
    (hd_def : ∀ w, d w = (NF w ∩ F₂).card)
    (hdeg_split : ∀ {w : X}, w ∈ RT → d w + (NF w ∩ RF).card = 3)
    (h8_obstruct : ∀ {i j k : Fin 3} {x y z w₁ w₂ : X},
      i ≠ j → i ≠ k → j ≠ k →
      x ∈ B i → y ∈ B j → z ∈ B k →
      w₁ ∈ RT → w₂ ∈ RT → w₁ ≠ w₂ →
      E x w₁ → E x w₂ → E y w₁ → E z w₂ → False) : False := by
  have hd_eq_one_unique : ∀ {w₁ w₂ : X}, w₁ ∈ RT → w₂ ∈ RT → d w₁ = 1 → d w₂ = 1 → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ hd1 hd2
    by_contra hne
    have hsubRF : ∀ {w : X}, w ∈ RT → d w = 1 → RF ⊆ NF w := by
      intro w hw hdw
      have hcard := hdeg_split hw
      have hle : (NF w ∩ RF).card ≤ RF.card := card_le_card inter_subset_right
      have heq : NF w ∩ RF = RF := eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [← heq]; exact inter_subset_left
    have hRF_ge2 : 2 ≤ RF.card := by
      have hcard := hdeg_split hw₁
      have hle : (NF w₁ ∩ RF).card ≤ RF.card := card_le_card inter_subset_right
      omega
    obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp (by omega : 1 < RF.card)
    exact hE_no4 hrne hne
      ((hmem_NF r₁ w₁).mp (hsubRF hw₁ hd1 hr₁)) ((hmem_NF r₁ w₂).mp (hsubRF hw₂ hd2 hr₁))
      ((hmem_NF r₂ w₁).mp (hsubRF hw₁ hd1 hr₂)) ((hmem_NF r₂ w₂).mp (hsubRF hw₂ hd2 hr₂))
  have hd_sum_B : ∀ w : X, d w = (NF w ∩ B 0).card + (NF w ∩ B 1).card + (NF w ∩ B 2).card := by
    intro w
    have h1 : NF w ∩ F₂ = (NF w ∩ B 0) ∪ (NF w ∩ B 1) ∪ (NF w ∩ B 2) := by
      ext x
      simp only [mem_inter, mem_union, hF2_mem]
      constructor
      · rintro ⟨hx, i, hi⟩
        fin_cases i
        · exact Or.inl (Or.inl ⟨hx, hi⟩)
        · exact Or.inl (Or.inr ⟨hx, hi⟩)
        · exact Or.inr ⟨hx, hi⟩
      · rintro ((⟨hx, hi⟩ | ⟨hx, hi⟩) | ⟨hx, hi⟩)
        · exact ⟨hx, 0, hi⟩
        · exact ⟨hx, 1, hi⟩
        · exact ⟨hx, 2, hi⟩
    have hd01 : Disjoint (NF w ∩ B 0) (NF w ∩ B 1) :=
      (hB_disj (i := 0) (j := 1) (by decide)).mono inter_subset_right inter_subset_right
    have hd02 : Disjoint (NF w ∩ B 0) (NF w ∩ B 2) :=
      (hB_disj (i := 0) (j := 2) (by decide)).mono inter_subset_right inter_subset_right
    have hd12 : Disjoint (NF w ∩ B 1) (NF w ∩ B 2) :=
      (hB_disj (i := 1) (j := 2) (by decide)).mono inter_subset_right inter_subset_right
    rw [hd_def w, h1,
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      card_union_of_disjoint hd01]
  have hd_le_two : ∀ {w : X}, w ∈ RT → d w ≤ 2 := by
    intro w hw
    by_contra hgt
    push Not at hgt
    have hc0 : (NF w ∩ B 0).card = 1 := by
      have := hRT_B_le_one hw 0; have := hRT_B_le_one hw 1; have := hRT_B_le_one hw 2
      have := hd_sum_B w; omega
    have hc1 : (NF w ∩ B 1).card = 1 := by
      have := hRT_B_le_one hw 0; have := hRT_B_le_one hw 1; have := hRT_B_le_one hw 2
      have := hd_sum_B w; omega
    have hc2 : (NF w ∩ B 2).card = 1 := by
      have := hRT_B_le_one hw 0; have := hRT_B_le_one hw 1; have := hRT_B_le_one hw 2
      have := hd_sum_B w; omega
    obtain ⟨x₀, hx₀⟩ := card_eq_one.mp hc0
    obtain ⟨x₁, hx₁⟩ := card_eq_one.mp hc1
    obtain ⟨x₂, hx₂⟩ := card_eq_one.mp hc2
    have hx0_m : x₀ ∈ NF w ∩ B 0 := hx₀ ▸ mem_singleton_self x₀
    have hx1_m : x₁ ∈ NF w ∩ B 1 := hx₁ ▸ mem_singleton_self x₁
    have hx2_m : x₂ ∈ NF w ∩ B 2 := hx₂ ▸ mem_singleton_self x₂
    have hother : ∀ {i : Fin 3} {x : X}, x ∈ NF w ∩ B i →
        ∃ w' ∈ RT, w' ≠ w ∧ E x w' := by
      intro i x hxm
      have hcard2 := hB_NT_RT_card (mem_inter.mp hxm).2
      have hw_in : w ∈ NT x ∩ RT :=
        mem_inter.mpr ⟨(hmem_NT x w).mpr ((hmem_NF x w).mp (mem_inter.mp hxm).1), hw⟩
      have herase : ((NT x ∩ RT).erase w).card = 1 := by
        rw [card_erase_of_mem hw_in, hcard2]
      obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < ((NT x ∩ RT).erase w).card)
      exact ⟨w', (mem_inter.mp (mem_of_mem_erase hw')).2, ne_of_mem_erase hw',
        (hmem_NT x w').mp (mem_inter.mp (mem_of_mem_erase hw')).1⟩
    obtain ⟨w₀, hw₀_RT, hw₀_ne, hxw₀⟩ := hother (i := 0) hx0_m
    obtain ⟨w₁, hw₁_RT, hw₁_ne, hxw₁⟩ := hother (i := 1) hx1_m
    have hdw0 : d w₀ = 1 := by
      have h0 : (NF w₀ ∩ B 0).card = 1 := by
        have hle := hRT_B_le_one hw₀_RT 0
        have hpos : 0 < (NF w₀ ∩ B 0).card :=
          card_pos.mpr ⟨x₀, mem_inter.mpr ⟨(hmem_NF x₀ w₀).mpr hxw₀, (mem_inter.mp hx0_m).2⟩⟩
        omega
      have h1 : (NF w₀ ∩ B 1).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        exact h8_obstruct (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (2 : Fin 3) ≠ 1)
          (mem_inter.mp hx0_m).2 (mem_inter.mp hx2_m).2 (mem_inter.mp hy).2
          hw hw₀_RT hw₀_ne.symm
          ((hmem_NF x₀ w).mp (mem_inter.mp hx0_m).1) hxw₀
          ((hmem_NF x₂ w).mp (mem_inter.mp hx2_m).1) ((hmem_NF y w₀).mp (mem_inter.mp hy).1)
      have h2 : (NF w₀ ∩ B 2).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        exact h8_obstruct (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
          (by decide : (1 : Fin 3) ≠ 2)
          (mem_inter.mp hx0_m).2 (mem_inter.mp hx1_m).2 (mem_inter.mp hy).2
          hw hw₀_RT hw₀_ne.symm
          ((hmem_NF x₀ w).mp (mem_inter.mp hx0_m).1) hxw₀
          ((hmem_NF x₁ w).mp (mem_inter.mp hx1_m).1) ((hmem_NF y w₀).mp (mem_inter.mp hy).1)
      rw [hd_sum_B, h0, h1, h2]
    have hdw1 : d w₁ = 1 := by
      have h1 : (NF w₁ ∩ B 1).card = 1 := by
        have hle := hRT_B_le_one hw₁_RT 1
        have hpos : 0 < (NF w₁ ∩ B 1).card :=
          card_pos.mpr ⟨x₁, mem_inter.mpr ⟨(hmem_NF x₁ w₁).mpr hxw₁, (mem_inter.mp hx1_m).2⟩⟩
        omega
      have h0 : (NF w₁ ∩ B 0).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        exact h8_obstruct (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
          (by decide : (2 : Fin 3) ≠ 0)
          (mem_inter.mp hx1_m).2 (mem_inter.mp hx2_m).2 (mem_inter.mp hy).2
          hw hw₁_RT hw₁_ne.symm
          ((hmem_NF x₁ w).mp (mem_inter.mp hx1_m).1) hxw₁
          ((hmem_NF x₂ w).mp (mem_inter.mp hx2_m).1) ((hmem_NF y w₁).mp (mem_inter.mp hy).1)
      have h2 : (NF w₁ ∩ B 2).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        exact h8_obstruct (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
          (by decide : (0 : Fin 3) ≠ 2)
          (mem_inter.mp hx1_m).2 (mem_inter.mp hx0_m).2 (mem_inter.mp hy).2
          hw hw₁_RT hw₁_ne.symm
          ((hmem_NF x₁ w).mp (mem_inter.mp hx1_m).1) hxw₁
          ((hmem_NF x₀ w).mp (mem_inter.mp hx0_m).1) ((hmem_NF y w₁).mp (mem_inter.mp hy).1)
      rw [hd_sum_B, h0, h1, h2]
    have hw01_eq : w₀ = w₁ := hd_eq_one_unique hw₀_RT hw₁_RT hdw0 hdw1
    have hmem0 : x₀ ∈ NF w₀ ∩ F₂ :=
      mem_inter.mpr ⟨(hmem_NF x₀ w₀).mpr hxw₀, (hF2_mem x₀).mpr ⟨0, (mem_inter.mp hx0_m).2⟩⟩
    have hmem1 : x₁ ∈ NF w₀ ∩ F₂ :=
      mem_inter.mpr ⟨(hmem_NF x₁ w₀).mpr (hw01_eq ▸ hxw₁),
        (hF2_mem x₁).mpr ⟨1, (mem_inter.mp hx1_m).2⟩⟩
    have hx01_ne : x₀ ≠ x₁ := fun h =>
      Finset.disjoint_left.mp (hB_disj (i := 0) (j := 1) (by decide))
        (mem_inter.mp hx0_m).2 (h ▸ (mem_inter.mp hx1_m).2)
    have hge2 : 2 ≤ d w₀ := by
      have hsub : ({x₀, x₁} : Finset X) ⊆ NF w₀ ∩ F₂ := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [hd_def w₀]
      calc 2 = ({x₀, x₁} : Finset X).card := (card_pair hx01_ne).symm
        _ ≤ (NF w₀ ∩ F₂).card := card_le_card hsub
    omega
  have hdouble : ∑ w ∈ RT, d w = 12 := by
    have h1 : ∑ w ∈ RT, d w = ∑ w ∈ RT, ∑ x ∈ F₂, if E x w then 1 else 0 := by
      apply sum_congr rfl; intro w _
      rw [hd_def w, card_eq_sum_ones, ← sum_filter]
      have : F₂.filter (fun x => E x w) = NF w ∩ F₂ := by
        ext x; simp [hmem_NF, and_comm]
      rw [this]
    have h2 : ∑ x ∈ F₂, ∑ w ∈ RT, (if E x w then 1 else 0) = 12 := by
      calc ∑ x ∈ F₂, ∑ w ∈ RT, (if E x w then 1 else 0)
          = ∑ x ∈ F₂, (NT x ∩ RT).card := by
            apply sum_congr rfl; intro x _
            rw [← sum_filter, card_eq_sum_ones]
            have : RT.filter (fun w => E x w) = NT x ∩ RT := by
              ext w; simp [hmem_NT, and_comm]
            rw [this]
        _ = ∑ x ∈ F₂, 2 := by
            apply sum_congr rfl; intro x hx
            obtain ⟨i, hi⟩ := (hF2_mem x).mp hx
            exact hB_NT_RT_card hi
        _ = 12 := by rw [sum_const, hF2_card]; norm_num
    rw [h1, sum_comm, h2]
  have hsum_le : ∑ w ∈ RT, d w ≤ 2 * RT.card := by
    calc ∑ w ∈ RT, d w ≤ ∑ _w ∈ RT, 2 := sum_le_sum fun w hw => hd_le_two hw
      _ = 2 * RT.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hRT_eq6 : RT.card = 6 := by omega
  have hd_eq2 : ∀ {w : X}, w ∈ RT → d w = 2 := by
    intro w hw
    by_contra hne
    have hlt : d w < 2 := lt_of_le_of_ne (hd_le_two hw) hne
    have hsum_lt : ∑ z ∈ RT, d z < ∑ _z ∈ RT, 2 :=
      sum_lt_sum (fun z hz => hd_le_two hz) ⟨w, hw, hlt⟩
    rw [hdouble, sum_const, smul_eq_mul, hRT_eq6] at hsum_lt
    omega
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (by rw [hB_card 0]; omega : 0 < (B 0).card)
  have hNT0_card := hB_NT_RT_card hx₀
  obtain ⟨w₁, hw₁_m, w₂, hw₂_m, hw12_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (NT x₀ ∩ RT).card)
  have hw₁_RT : w₁ ∈ RT := (mem_inter.mp hw₁_m).2
  have hw₂_RT : w₂ ∈ RT := (mem_inter.mp hw₂_m).2
  have hxw1 : E x₀ w₁ := (hmem_NT x₀ w₁).mp (mem_inter.mp hw₁_m).1
  have hxw2 : E x₀ w₂ := (hmem_NT x₀ w₂).mp (mem_inter.mp hw₂_m).1
  have hw1_other : (NF w₁ ∩ B 1).card = 1 ∨ (NF w₁ ∩ B 2).card = 1 := by
    have h0 : (NF w₁ ∩ B 0).card = 1 := by
      have hle := hRT_B_le_one hw₁_RT 0
      have hpos : 0 < (NF w₁ ∩ B 0).card :=
        card_pos.mpr ⟨x₀, mem_inter.mpr ⟨(hmem_NF x₀ w₁).mpr hxw1, hx₀⟩⟩
      omega
    have h1 := hRT_B_le_one hw₁_RT 1
    have h2 := hRT_B_le_one hw₁_RT 2
    have hsum := hd_sum_B w₁
    have hd2 := hd_eq2 hw₁_RT
    omega
  have hfinish : ∀ (j k : Fin 3), (0 : Fin 3) ≠ j → (0 : Fin 3) ≠ k → j ≠ k →
      (NF w₁ ∩ B j).card = 1 → False := by
    intro j k h0j h0k hjk hw1j
    obtain ⟨y₁, hy₁_m⟩ := card_pos.mp (by omega : 0 < (NF w₁ ∩ B j).card)
    have hy₁_B : y₁ ∈ B j := (mem_inter.mp hy₁_m).2
    have hy1_w1 : E y₁ w₁ := (hmem_NF y₁ w₁).mp (mem_inter.mp hy₁_m).1
    have hw2_no_k : (NF w₂ ∩ B k).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      exact h8_obstruct h0j h0k hjk hx₀ hy₁_B (mem_inter.mp hz).2 hw₁_RT hw₂_RT hw12_ne
        hxw1 hxw2 hy1_w1 ((hmem_NF z w₂).mp (mem_inter.mp hz).1)
    have hw2_j : (NF w₂ ∩ B j).card = 1 := by
      have h0 : (NF w₂ ∩ B 0).card = 1 := by
        have hle := hRT_B_le_one hw₂_RT 0
        have hpos : 0 < (NF w₂ ∩ B 0).card :=
          card_pos.mpr ⟨x₀, mem_inter.mpr ⟨(hmem_NF x₀ w₂).mpr hxw2, hx₀⟩⟩
        omega
      have hsum := hd_sum_B w₂
      have hd2 := hd_eq2 hw₂_RT
      have hle_j := hRT_B_le_one hw₂_RT j
      fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
      all_goals try exact absurd rfl h0j
      all_goals try exact absurd rfl h0k
      all_goals try exact absurd rfl hjk
      all_goals omega
    obtain ⟨y₂, hy₂_m⟩ := card_pos.mp (by omega : 0 < (NF w₂ ∩ B j).card)
    have hy₂_B : y₂ ∈ B j := (mem_inter.mp hy₂_m).2
    have hy2_w2 : E y₂ w₂ := (hmem_NF y₂ w₂).mp (mem_inter.mp hy₂_m).1
    have hy12_ne : y₁ ≠ y₂ := fun heq =>
      hE_no4 (fun h : x₀ = y₁ => Finset.disjoint_left.mp (hB_disj h0j) hx₀ (h ▸ hy₁_B)) hw12_ne
        hxw1 hxw2 hy1_w1 (heq ▸ hy2_w2)
    have hother_y : ∀ {y w : X}, y ∈ B j → w ∈ RT → E y w →
        ∃ w' ∈ RT, w' ≠ w ∧ E y w' := by
      intro y w hy hw hyw
      have hcard2 := hB_NT_RT_card hy
      have hw_in : w ∈ NT y ∩ RT := mem_inter.mpr ⟨(hmem_NT y w).mpr hyw, hw⟩
      have herase : ((NT y ∩ RT).erase w).card = 1 := by
        rw [card_erase_of_mem hw_in, hcard2]
      obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < ((NT y ∩ RT).erase w).card)
      exact ⟨w', (mem_inter.mp (mem_of_mem_erase hw')).2, ne_of_mem_erase hw',
        (hmem_NT y w').mp (mem_inter.mp (mem_of_mem_erase hw')).1⟩
    obtain ⟨w₃, hw₃_RT, hw3_ne1, hy1_w3⟩ := hother_y hy₁_B hw₁_RT hy1_w1
    obtain ⟨w₄, hw₄_RT, hw4_ne2, hy2_w4⟩ := hother_y hy₂_B hw₂_RT hy2_w2
    have hw1_no_k : (NF w₁ ∩ B k).card = 0 := by
      have h0 : (NF w₁ ∩ B 0).card = 1 := by
        have hle := hRT_B_le_one hw₁_RT 0
        have hpos : 0 < (NF w₁ ∩ B 0).card :=
          card_pos.mpr ⟨x₀, mem_inter.mpr ⟨(hmem_NF x₀ w₁).mpr hxw1, hx₀⟩⟩
        omega
      have hsum := hd_sum_B w₁; have hd2 := hd_eq2 hw₁_RT
      fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
      all_goals try exact absurd rfl h0j
      all_goals try exact absurd rfl h0k
      all_goals try exact absurd rfl hjk
      all_goals omega
    have hw3_no_k : (NF w₃ ∩ B k).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      exact h8_obstruct h0j.symm hjk h0k hy₁_B hx₀ (mem_inter.mp hz).2 hw₁_RT hw₃_RT hw3_ne1.symm
        hy1_w1 hy1_w3 hxw1 ((hmem_NF z w₃).mp (mem_inter.mp hz).1)
    have hw4_no_k : (NF w₄ ∩ B k).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      exact h8_obstruct h0j.symm hjk h0k hy₂_B hx₀ (mem_inter.mp hz).2 hw₂_RT hw₄_RT hw4_ne2.symm
        hy2_w2 hy2_w4 hxw2 ((hmem_NF z w₄).mp (mem_inter.mp hz).1)
    have hno_two_in_Bj : ∀ {w : X}, w ∈ RT → E y₁ w → E y₂ w → False := by
      intro w hw h1 h2
      have hle := hRT_B_le_one hw j
      have hsub : ({y₁, y₂} : Finset X) ⊆ NF w ∩ B j := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact mem_inter.mpr ⟨(hmem_NF y₁ w).mpr h1, hy₁_B⟩
        · rw [hz]; exact mem_inter.mpr ⟨(hmem_NF y₂ w).mpr h2, hy₂_B⟩
      have := (card_pair hy12_ne).symm.trans_le (card_le_card hsub)
      omega
    have hw3_ne2 : w₃ ≠ w₂ := fun h => hno_two_in_Bj hw₂_RT (h ▸ hy1_w3) hy2_w2
    have hw4_ne1 : w₄ ≠ w₁ := fun h => hno_two_in_Bj hw₁_RT hy1_w1 (h ▸ hy2_w4)
    have hw3_ne4 : w₃ ≠ w₄ := fun h => hno_two_in_Bj hw₄_RT (h ▸ hy1_w3) hy2_w4
    let S4 : Finset X := {w₁, w₂, w₃, w₄}
    have hS4_sub : S4 ⊆ RT := by
      intro w hw; simp only [S4, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hS4_card : S4.card = 4 := by
      simp only [S4]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hw3_ne4]
      · simp [hw3_ne2.symm, hw4_ne2.symm]
      · simp [hw12_ne, hw3_ne1.symm, hw4_ne1.symm]
    have hBk_edges : ∑ w ∈ RT, (NF w ∩ B k).card = 4 := by
      have h1 : ∑ w ∈ RT, (NF w ∩ B k).card = ∑ w ∈ RT, ∑ z ∈ B k, if E z w then 1 else 0 := by
        apply sum_congr rfl; intro w _
        rw [card_eq_sum_ones, ← sum_filter]
        have : (B k).filter (fun z => E z w) = NF w ∩ B k := by
          ext z; simp [hmem_NF, and_comm]
        rw [this]
      rw [h1, sum_comm]
      calc ∑ z ∈ B k, ∑ w ∈ RT, (if E z w then 1 else 0)
          = ∑ z ∈ B k, (NT z ∩ RT).card := by
            apply sum_congr rfl; intro z _
            rw [← sum_filter, card_eq_sum_ones]
            have : RT.filter (fun w => E z w) = NT z ∩ RT := by
              ext w; simp [hmem_NT, and_comm]
            rw [this]
        _ = ∑ _z ∈ B k, 2 := sum_congr rfl fun z hz => hB_NT_RT_card hz
        _ = 4 := by rw [sum_const, hB_card k]; norm_num
    have hBk_le2 : ∑ w ∈ RT, (NF w ∩ B k).card ≤ 2 := by
      rw [← sum_sdiff hS4_sub]
      have hzero : ∑ w ∈ S4, (NF w ∩ B k).card = 0 := by
        apply sum_eq_zero; intro w hw
        simp only [S4, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      rw [hzero, add_zero]
      calc ∑ w ∈ RT \ S4, (NF w ∩ B k).card
          ≤ ∑ _w ∈ RT \ S4, 1 := sum_le_sum fun w hw => hRT_B_le_one (mem_sdiff.mp hw).1 k
        _ = (RT \ S4).card := by simp
        _ = 2 := by rw [card_sdiff_of_subset hS4_sub, hRT_eq6, hS4_card]
    omega
  rcases hw1_other with hw1_1 | hw1_2
  · exact hfinish 1 2 (by decide) (by decide) (by decide) hw1_1
  · exact hfinish 2 1 (by decide) (by decide) (by decide) hw1_2

private lemma cycle4_or_cycle8_of_card_le_nine {A X : Type*} [Group A] [Fintype X] [DecidableEq X]
    [MulAction A X] {a b : A}
    (hsep : ∀ x : X, a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    (h7 : 7 ≤ Fintype.card X) (h9 : Fintype.card X ≤ 9) :
    (cycleGraph 4 ⊑ cosetGraph (X := X) a b) ∨
      (cycleGraph 8 ⊑ cosetGraph (X := X) a b) := by
  classical
  by_contra hnone
  have hno4 : ¬ cycleGraph 4 ⊑ cosetGraph (X := X) a b := fun h => hnone (Or.inl h)
  have hno8 : ¬ cycleGraph 8 ⊑ cosetGraph (X := X) a b := fun h => hnone (Or.inr h)
  let E := cosetAdj (X := X) a b
  have hE_no4 : ∀ {x₁ x₂ y₁ y₂ : X}, x₁ ≠ x₂ → y₁ ≠ y₂ →
      E x₁ y₁ → E x₁ y₂ → E x₂ y₁ → E x₂ y₂ → False := by
    intro x₁ x₂ y₁ y₂ hx hy h11 h12 h21 h22
    apply hno4
    rw [show (4 : ℕ) = 2 * 2 by norm_num]
    let F : Fin 2 → X := fun i => if i.val = 0 then x₁ else x₂
    let T : Fin 2 → X := fun i => if i.val = 0 then y₁ else y₂
    have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
      fin_cases i <;> fin_cases j <;> simp only [F, Fin.val_zero, Fin.val_one, ↓reduceIte,
        Nat.one_ne_zero] at heq
      all_goals try exact absurd hij (by decide)
      exact hx heq
    have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
      fin_cases i <;> fin_cases j <;> simp only [T, Fin.val_zero, Fin.val_one, ↓reduceIte,
        Nat.one_ne_zero] at heq
      all_goals try exact absurd hij (by decide)
      exact hy heq
    refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
    · intro i; fin_cases i <;> apply cosetGraph_adj_ft
      · exact h11
      · exact h22
    · intro i; fin_cases i <;> apply cosetGraph_adj_tf
      · exact h21
      · exact h12
  let NT := cosetNT (X := X) a b
  let NF := cosetNF (X := X) a b
  have hmem_NT : ∀ x y, y ∈ NT x ↔ E x y := by
    intro x y; simp [NT, cosetNT, E, cosetAdj]
  have hmem_NF : ∀ x y, x ∈ NF y ↔ E x y := by
    intro x y
    simp only [NF, cosetNF, E, cosetAdj, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (smul_inv_smul a y).symm)
      · exact Or.inr (Or.inr (smul_inv_smul b y).symm)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (inv_smul_smul a x).symm)
      · exact Or.inr (Or.inr (inv_smul_smul b x).symm)
  have hNT_card : ∀ x : X, (NT x).card = 3 := by
    intro x
    have h1 := (hsep x).1
    have h2 := (hsep x).2.1
    have h3 := (hsep x).2.2
    simp only [NT, cosetNT]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h3]
    · simp [h1.symm, h2.symm]
  have hNF_card : ∀ y : X, (NF y).card = 3 := by
    intro y
    have h1 : a⁻¹ • y ≠ y := fun h => (hsep y).1 (inv_smul_eq_iff.mp h).symm
    have h2 : b⁻¹ • y ≠ y := fun h => (hsep y).2.1 (inv_smul_eq_iff.mp h).symm
    have h3 : a⁻¹ • y ≠ b⁻¹ • y := fun h => by
      have hy : a • (b⁻¹ • y) = y := by rw [← h, smul_inv_smul]
      exact (hsep (b⁻¹ • y)).2.2 (by rw [hy, smul_inv_smul])
    simp only [NF, cosetNF]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h3]
    · simp [h1.symm, h2.symm]
  have hnonempty : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := hnonempty
  let t : Fin 3 → X := fun i =>
    match i.val with | 0 => u | 1 => a • u | _ => b • u
  have ht_inj : Function.Injective t := injective_of_lt fun i j hij heq => by
    fin_cases i <;> fin_cases j <;> simp only [t, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
    all_goals try exact absurd hij (by decide)
    · exact (hsep u).1 heq.symm
    · exact (hsep u).2.1 heq.symm
    · exact (hsep u).2.2 heq
  let T₁ : Finset X := NT u
  have ht_mem_T1 : ∀ i : Fin 3, t i ∈ T₁ := by
    intro i; fin_cases i <;> simp [T₁, NT, cosetNT, t]
  have hT1_eq : ∀ y, y ∈ T₁ ↔ ∃ i : Fin 3, y = t i := by
    intro y
    simp only [T₁, NT, cosetNT, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [t]
  have hE_u_t : ∀ i : Fin 3, E u (t i) := fun i => (hmem_NT u (t i)).mp (ht_mem_T1 i)
  let B (i : Fin 3) : Finset X := (NF (t i)).erase u
  have hB_card : ∀ i : Fin 3, (B i).card = 2 := by
    intro i
    have hu_mem : u ∈ NF (t i) := (hmem_NF u (t i)).mpr (hE_u_t i)
    rw [card_erase_of_mem hu_mem, hNF_card]
  have hB_no_u : ∀ i : Fin 3, u ∉ B i := fun i => notMem_erase u _
  have hB_E : ∀ {i : Fin 3} {x : X}, x ∈ B i → E x (t i) := fun hx =>
    (hmem_NF _ _).mp (mem_of_mem_erase hx)
  have hB_ne_u : ∀ {i : Fin 3} {x : X}, x ∈ B i → x ≠ u := fun hx => ne_of_mem_erase hx
  have hB_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hE_no4 (hB_ne_u hxi).symm (fun h => hij (ht_inj h))
      (hE_u_t i) (hE_u_t j) (hB_E hxi) (hB_E hxj)
  let F₂ : Finset X := B 0 ∪ B 1 ∪ B 2
  have hF2_mem : ∀ x, x ∈ F₂ ↔ ∃ i : Fin 3, x ∈ B i := by
    intro x
    simp only [F₂, mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  have hF2_card : F₂.card = 6 := by
    have hd01 : Disjoint (B 0) (B 1) := hB_disj (i := 0) (j := 1) (by decide)
    have hd02 : Disjoint (B 0) (B 2) := hB_disj (i := 0) (j := 2) (by decide)
    have hd12 : Disjoint (B 1) (B 2) := hB_disj (i := 1) (j := 2) (by decide)
    have hd01_2 : Disjoint (B 0 ∪ B 1) (B 2) := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    calc F₂.card = (B 0 ∪ B 1).card + (B 2).card := Finset.card_union_of_disjoint hd01_2
      _ = (B 0).card + (B 1).card + (B 2).card := by rw [Finset.card_union_of_disjoint hd01]
      _ = 6 := by rw [hB_card 0, hB_card 1, hB_card 2]
  have hu_not_F2 : u ∉ F₂ := by
    rw [hF2_mem]; rintro ⟨i, hi⟩; exact hB_no_u i hi
  let RF : Finset X := univ \ insert u F₂
  let RT : Finset X := univ \ T₁
  have hRF_card : RF.card + 7 = Fintype.card X := by
    have hsub : insert u F₂ ⊆ univ := subset_univ _
    have h1 : RF.card = (univ : Finset X).card - (insert u F₂).card := card_sdiff_of_subset hsub
    rw [card_univ, card_insert_of_notMem hu_not_F2, hF2_card] at h1
    omega
  have hRT_card : RT.card + 3 = Fintype.card X := by
    have hsub : T₁ ⊆ univ := subset_univ _
    have h1 : RT.card = (univ : Finset X).card - T₁.card := card_sdiff_of_subset hsub
    rw [card_univ, hNT_card] at h1
    omega
  have hB_NT_RT_card : ∀ {i : Fin 3} {x : X}, x ∈ B i → (NT x ∩ RT).card = 2 := by
    intro i x hxi
    have h1 : NT x ∩ RT = (NT x).erase (t i) := by
      ext y
      simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_erase, RT]
      constructor
      · rintro ⟨hyN, hyT1⟩
        exact ⟨fun heq => hyT1 (heq ▸ ht_mem_T1 i), hyN⟩
      · rintro ⟨hne, hyN⟩
        refine ⟨hyN, fun hyT1 => ?_⟩
        obtain ⟨j, rfl⟩ := (hT1_eq y).mp hyT1
        have hij : i ≠ j := fun h => hne (by rw [h])
        exact hE_no4 (hB_ne_u hxi).symm (fun h => hij (ht_inj h))
          (hE_u_t i) (hE_u_t j) (hB_E hxi) ((hmem_NT x (t j)).mp hyN)
    rw [h1, card_erase_of_mem ((hmem_NT x (t i)).mpr (hB_E hxi)), hNT_card]
  have hRT_B_le_one : ∀ {w : X}, w ∈ RT → ∀ i : Fin 3, (NF w ∩ B i).card ≤ 1 := by
    intro w hw i
    by_contra hgt
    push Not at hgt
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hgt
    rw [mem_inter] at hx₁ hx₂
    have hw_ne_ti : w ≠ t i := fun h => (mem_sdiff.mp hw).2 (h ▸ ht_mem_T1 i)
    exact hE_no4 hne hw_ne_ti ((hmem_NF x₁ w).mp hx₁.1) (hB_E hx₁.2)
      ((hmem_NF x₂ w).mp hx₂.1) (hB_E hx₂.2)
  let d (w : X) : ℕ := (NF w ∩ F₂).card
  have hdeg_split : ∀ {w : X}, w ∈ RT → d w + (NF w ∩ RF).card = 3 := by
    intro w hw
    have hu_not_NF : u ∉ NF w := fun huw =>
      (mem_sdiff.mp hw).2 ((hmem_NT u w).mpr ((hmem_NF u w).mp huw))
    have hpart : NF w = (NF w ∩ F₂) ∪ (NF w ∩ RF) := by
      ext x
      simp only [mem_union, mem_inter, RF, mem_sdiff, mem_univ, true_and, mem_insert]
      constructor
      · intro hx
        by_cases hxF2 : x ∈ F₂
        · exact Or.inl ⟨hx, hxF2⟩
        · exact Or.inr ⟨hx, fun h => h.elim (fun heq => hu_not_NF (heq ▸ hx)) hxF2⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint (NF w ∩ F₂) (NF w ∩ RF) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_insert_of_mem (mem_inter.mp h1).2)
    have hc := card_union_of_disjoint hdisj
    rw [← hpart, hNF_card w] at hc
    exact hc.symm
  have h8_obstruct : ∀ {i j k : Fin 3} {x y z w₁ w₂ : X},
      i ≠ j → i ≠ k → j ≠ k →
      x ∈ B i → y ∈ B j → z ∈ B k →
      w₁ ∈ RT → w₂ ∈ RT → w₁ ≠ w₂ →
      E x w₁ → E x w₂ → E y w₁ → E z w₂ → False := by
    intro i j k x y z w₁ w₂ hij hik hjk hx hy hz hw₁ hw₂ hwne hxw1 hxw2 hyw1 hzw2
    apply hno8
    rw [show (8 : ℕ) = 2 * 4 by norm_num]
    let F : Fin 4 → X := fun idx =>
      match idx.val with | 0 => u | 1 => y | 2 => x | _ => z
    let T : Fin 4 → X := fun idx =>
      match idx.val with | 0 => t j | 1 => w₁ | 2 => w₂ | _ => t k
    have hF : Function.Injective F := injective_of_lt fun p q hpq heq => by
      fin_cases p <;> fin_cases q <;> simp only [F, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
      all_goals try exact absurd hpq (by decide)
      · exact (hB_ne_u hy) heq.symm
      · exact (hB_ne_u hx) heq.symm
      · exact (hB_ne_u hz) heq.symm
      · exact (Finset.disjoint_left.mp (hB_disj hij.symm) hy) (heq ▸ hx)
      · exact (Finset.disjoint_left.mp (hB_disj hjk) hy) (heq ▸ hz)
      · exact (Finset.disjoint_left.mp (hB_disj hik) hx) (heq ▸ hz)
    have hT : Function.Injective T := injective_of_lt fun p q hpq heq => by
      fin_cases p <;> fin_cases q <;> simp only [T, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
      all_goals try exact absurd hpq (by decide)
      · exact (mem_sdiff.mp hw₁).2 (heq ▸ ht_mem_T1 j)
      · exact (mem_sdiff.mp hw₂).2 (heq ▸ ht_mem_T1 j)
      · exact hjk (ht_inj heq)
      · exact hwne heq
      · exact (mem_sdiff.mp hw₁).2 (heq.symm ▸ ht_mem_T1 k)
      · exact (mem_sdiff.mp hw₂).2 (heq.symm ▸ ht_mem_T1 k)
    refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
    · intro p; fin_cases p <;> apply cosetGraph_adj_ft
      · exact hE_u_t j
      · exact hyw1
      · exact hxw2
      · exact hB_E hz
    · intro p; fin_cases p <;> apply cosetGraph_adj_tf
      · exact hB_E hy
      · exact hxw1
      · exact hzw2
      · exact hE_u_t k
  exact small_bipartite_counting_contradiction E NT NF B F₂ RF RT d
    hmem_NT hmem_NF hE_no4 hB_card hB_disj hF2_mem hF2_card (by omega) (by omega)
    hB_NT_RT_card hRT_B_le_one (fun _ => rfl) hdeg_split h8_obstruct

end SmallIndexEightCycle

/- ### Section 3: Prime-Index Sylow Obstruction (`P.index = 11, 13, ...`) -/

section PrimeIndexSylow

private lemma not_normal_sylow_of_prime_index {A : Type*} [Group A] [Fintype A]
    {P : Sylow 2 A} {a b : A}
    (hgen : Subgroup.closure ({a, b} : Set A) = ⊤)
    (hnotNorm : ¬ (P : Subgroup A).Normal)
    (hsep : ∀ x : A ⧸ (P : Subgroup A), a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hidx : P.index = p)
    (Q : Sylow p A) : ¬ (Q : Subgroup A).Normal := by
  classical
  intro hQnorm
  have hp_prime : p.Prime := Fact.out
  have hcardA : Nat.card A = p * Nat.card P := by
    have := Subgroup.index_mul_card (P : Subgroup A)
    rw [hidx] at this
    exact this.symm
  have hP2 : IsPGroup 2 (P : Subgroup A) := P.isPGroup'
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP2
  have hcop_p2 : Nat.Coprime p (2 ^ k) :=
    (hp_prime.coprime_iff_not_dvd.mpr (fun hd => by
      have hp2 := hp_prime.two_le
      have hle := Nat.le_of_dvd (by omega) hd
      obtain ⟨m, hm⟩ := hp_odd
      omega)).pow_right k
  have hcardQ : Nat.card Q = p := by
    have hQcard := Q.card_eq_multiplicity
    rw [hcardA, hk] at hQcard
    have hfac : (p * 2 ^ k).factorization p = 1 := by
      rw [Nat.factorization_mul hp_prime.ne_zero (by positivity),
        Finsupp.add_apply, hp_prime.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (fun hd => by
          have hp2 := hp_prime.two_le
          have hle := Nat.le_of_dvd (by omega) (hp_prime.dvd_of_dvd_pow hd)
          obtain ⟨m, hm⟩ := hp_odd; omega)]
    rw [hQcard, hfac, pow_one]
  -- Q ∩ P = ⊥
  have hdisj : Disjoint (Q : Subgroup A) (P : Subgroup A) := by
    rw [Subgroup.disjoint_def]
    intro x hxQ hxP
    have h1 : orderOf x ∣ p := by
      have heq : orderOf x = orderOf (⟨x, hxQ⟩ : Q) := Subgroup.orderOf_coe (⟨x, hxQ⟩ : Q)
      rw [← hcardQ, heq]
      exact orderOf_dvd_natCard _
    have h2 : orderOf x ∣ 2 ^ k := by
      have heq : orderOf x = orderOf (⟨x, hxP⟩ : P) := Subgroup.orderOf_coe (⟨x, hxP⟩ : P)
      rw [← hk, heq]
      exact orderOf_dvd_natCard _
    have h3 : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop_p2 h1 h2
    exact orderOf_eq_one_iff.mp h3
  -- Q * P = ⊤ (every g : A decomposes as q * h with q ∈ Q, h ∈ P)
  have hmul_top : ∀ g : A, ∃ q ∈ (Q : Subgroup A), ∃ h ∈ (P : Subgroup A), g = q * h := by
    let mfun : Q × P → A := fun qp => qp.1.1 * qp.2.1
    have hminj : Function.Injective mfun := by
      rintro ⟨⟨q₁, hq₁⟩, ⟨h₁, hh₁⟩⟩ ⟨⟨q₂, hq₂⟩, ⟨h₂, hh₂⟩⟩ heq
      dsimp only [mfun] at heq
      have hcomm : q₂⁻¹ * q₁ = h₂ * h₁⁻¹ := by
        calc q₂⁻¹ * q₁ = q₂⁻¹ * (q₁ * h₁) * h₁⁻¹ := by group
          _ = q₂⁻¹ * (q₂ * h₂) * h₁⁻¹ := by rw [heq]
          _ = h₂ * h₁⁻¹ := by group
      have hmem : q₂⁻¹ * q₁ ∈ (Q : Subgroup A) ⊓ (P : Subgroup A) :=
        ⟨Q.mul_mem (Q.inv_mem hq₂) hq₁, hcomm ▸ P.mul_mem hh₂ (P.inv_mem hh₁)⟩
      rw [disjoint_iff.mp hdisj, Subgroup.mem_bot] at hmem
      have hqeq : q₁ = q₂ := (inv_mul_eq_one.mp hmem).symm
      have hheq : h₁ = h₂ := by
        have : h₂ * h₁⁻¹ = 1 := hcomm.symm.trans hmem
        exact (mul_inv_eq_one.mp this).symm
      exact Prod.ext (Subtype.ext hqeq) (Subtype.ext hheq)
    have hcard_eq : Fintype.card (Q × P) = Fintype.card A := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hcardQ, hcardA]
    have hmsurj : Function.Surjective mfun :=
      (Fintype.bijective_iff_injective_and_card mfun).mpr ⟨hminj, hcard_eq⟩ |>.2
    intro g
    obtain ⟨⟨⟨q, hq⟩, ⟨h, hh⟩⟩, heq⟩ := hmsurj g
    exact ⟨q, hq, h, hh, heq.symm⟩
  -- Q is abelian (cyclic of prime order p)
  have hQ_ab : ∀ x ∈ (Q : Subgroup A), ∀ y ∈ (Q : Subgroup A), x * y = y * x := by
    haveI : IsCyclic Q := isCyclic_of_prime_card hcardQ
    obtain ⟨g, hg⟩ := ‹IsCyclic Q›
    intro x hx y hy
    obtain ⟨m, hm⟩ := hg ⟨x, hx⟩
    obtain ⟨n, hn⟩ := hg ⟨y, hy⟩
    have hcomm : (⟨x, hx⟩ : Q) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨x, hx⟩ := by
      rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]
    exact congrArg Subtype.val hcomm
  -- Centralizer of Q in A: if both a, b centralize Q, then Q ≤ Z(A) => P normal!
  let C : Subgroup A := Subgroup.centralizer (Q : Set A)
  have hnot_both : ¬ (a ∈ C ∧ b ∈ C) := by
    rintro ⟨haC, hbC⟩
    have hC_top : C = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | rfl) <;> assumption
    apply hnotNorm
    constructor
    intro u hu g
    obtain ⟨q, hq, h, hh, rfl⟩ := hmul_top g
    have hqu : q * (h * u * h⁻¹) = (h * u * h⁻¹) * q := by
      have : h * u * h⁻¹ ∈ C := by rw [hC_top]; trivial
      exact this q hq
    have heq : q * h * u * (q * h)⁻¹ = h * u * h⁻¹ := by
      calc q * h * u * (q * h)⁻¹
          = q * (h * u * h⁻¹) * q⁻¹ := by group
        _ = (h * u * h⁻¹) * q * q⁻¹ := by rw [hqu]
        _ = h * u * h⁻¹ := by group
    rw [heq]
    exact P.mul_mem (P.mul_mem hh hu) (P.inv_mem hh)
  -- Pick g ∈ {a, b} with g ∉ C, so g fixes no coset in A ⧸ P
  have hex_g : ∃ g : A, g ∉ C ∧ ∀ x : A ⧸ (P : Subgroup A), g • x ≠ x := by
    by_cases haC : a ∈ C
    · exact ⟨b, fun hbC => hnot_both ⟨haC, hbC⟩, fun x => (hsep x).2.1⟩
    · exact ⟨a, haC, fun x => (hsep x).1⟩
  obtain ⟨g, hgC, hg_nofix⟩ := hex_g
  obtain ⟨q₀, hq₀, h₀, hh₀, rfl⟩ := hmul_top g
  have hh₀C : h₀ ∉ C := fun hhC => hgC (C.mul_mem (fun q hq => (hQ_ab q₀ hq₀ q hq).symm) hhC)
  -- Conjugation-commutator endomorphism f : Q →* Q, q ↦ h₀ * q * h₀⁻¹ * q⁻¹
  let f : Q →* Q :=
    { toFun := fun q => ⟨h₀ * q.1 * h₀⁻¹ * q.1⁻¹,
        Q.mul_mem (hQnorm.conj_mem q.1 q.2 h₀) (Q.inv_mem q.2)⟩
      map_one' := by ext; simp
      map_mul' := fun q₁ q₂ => by
        ext
        simp only [Subgroup.coe_mul, Subtype.coe_mk]
        have h1 : h₀ * q₁.1 * h₀⁻¹ ∈ (Q : Subgroup A) := hQnorm.conj_mem q₁.1 q₁.2 h₀
        have h2 : h₀ * q₂.1 * h₀⁻¹ ∈ (Q : Subgroup A) := hQnorm.conj_mem q₂.1 q₂.2 h₀
        have h1i : q₁.1⁻¹ ∈ (Q : Subgroup A) := Q.inv_mem q₁.2
        have h2i : q₂.1⁻¹ ∈ (Q : Subgroup A) := Q.inv_mem q₂.2
        calc h₀ * (q₁.1 * q₂.1) * h₀⁻¹ * (q₁.1 * q₂.1)⁻¹
            = (h₀ * q₁.1 * h₀⁻¹) * ((h₀ * q₂.1 * h₀⁻¹) * (q₂.1⁻¹ * q₁.1⁻¹)) := by group
          _ = (h₀ * q₁.1 * h₀⁻¹) * ((q₁.1⁻¹ * (h₀ * q₂.1 * h₀⁻¹)) * q₂.1⁻¹) := by
              congr 1
              calc (h₀ * q₂.1 * h₀⁻¹) * (q₂.1⁻¹ * q₁.1⁻¹)
                  = ((h₀ * q₂.1 * h₀⁻¹) * q₂.1⁻¹) * q₁.1⁻¹ := by group
                _ = q₁.1⁻¹ * ((h₀ * q₂.1 * h₀⁻¹) * q₂.1⁻¹) :=
                    hQ_ab _ (Q.mul_mem h2 h2i) _ h1i
                _ = (q₁.1⁻¹ * (h₀ * q₂.1 * h₀⁻¹)) * q₂.1⁻¹ := by group
          _ = h₀ * q₁.1 * h₀⁻¹ * q₁.1⁻¹ * (h₀ * q₂.1 * h₀⁻¹ * q₂.1⁻¹) := by group }
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    have hdvd : Nat.card f.ker ∣ p := by
      have h := Subgroup.card_subgroup_dvd_card f.ker
      rwa [hcardQ] at h
    rcases hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact Subgroup.eq_bot_of_card_eq _ (by simpa [Nat.card_eq_fintype_card] using h1)
    · exfalso
      have hker_top : f.ker = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [hcardQ]; exact hp_eq)
      apply hh₀C
      intro q hq
      have hmem : (⟨q, hq⟩ : Q) ∈ f.ker := by rw [hker_top]; trivial
      rw [MonoidHom.mem_ker] at hmem
      have hval : h₀ * q * h₀⁻¹ * q⁻¹ = 1 := congrArg Subtype.val hmem
      have h1 : h₀ * q = q * h₀ := by
        calc h₀ * q = (h₀ * q * h₀⁻¹ * q⁻¹) * (q * h₀) := by group
          _ = 1 * (q * h₀) := by rw [hval]
          _ = q * h₀ := one_mul _
      exact h1.symm
  have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
  obtain ⟨⟨q, hq⟩, hfq⟩ := hf_surj ⟨q₀⁻¹, Q.inv_mem hq₀⟩
  have hfq_val : h₀ * q * h₀⁻¹ * q⁻¹ = q₀⁻¹ := congrArg Subtype.val hfq
  -- Then (q₀ * h₀) fixes the coset (q : A ⧸ P)!
  have hfix : (q₀ * h₀) • (q : A ⧸ (P : Subgroup A)) = (q : A ⧸ (P : Subgroup A)) := by
    change ((q₀ * h₀ * q : A) : A ⧸ (P : Subgroup A)) = (q : A ⧸ (P : Subgroup A))
    rw [QuotientGroup.eq]
    have hcomm : q⁻¹ * q₀ * (h₀ * q * h₀⁻¹) = q₀ * (h₀ * q * h₀⁻¹ * q⁻¹) := by
      have h1 : h₀ * q * h₀⁻¹ ∈ (Q : Subgroup A) := hQnorm.conj_mem q hq h₀
      have hqi : q⁻¹ ∈ (Q : Subgroup A) := Q.inv_mem hq
      calc q⁻¹ * q₀ * (h₀ * q * h₀⁻¹)
          = q₀ * q⁻¹ * (h₀ * q * h₀⁻¹) := by rw [hQ_ab q⁻¹ hqi q₀ hq₀]
        _ = q₀ * (q⁻¹ * (h₀ * q * h₀⁻¹)) := by group
        _ = q₀ * ((h₀ * q * h₀⁻¹) * q⁻¹) := by rw [hQ_ab q⁻¹ hqi _ h1]
        _ = q₀ * (h₀ * q * h₀⁻¹ * q⁻¹) := by group
    have heq : (q₀ * h₀ * q)⁻¹ * q = h₀⁻¹ := by
      have h1 : q⁻¹ * (q₀ * h₀ * q) = h₀ := by
        calc q⁻¹ * (q₀ * h₀ * q)
            = (q⁻¹ * q₀ * (h₀ * q * h₀⁻¹)) * h₀ := by group
          _ = (q₀ * (h₀ * q * h₀⁻¹ * q⁻¹)) * h₀ := by rw [hcomm]
          _ = (q₀ * q₀⁻¹) * h₀ := by rw [hfq_val]
          _ = h₀ := by group
      have := congrArg Inv.inv h1
      simpa [mul_assoc] using this
    rw [heq]
    exact P.inv_mem hh₀
  exact hg_nofix (q : A ⧸ (P : Subgroup A)) hfix

private lemma prime_index_sylow_obstruction {A : Type*} [Group A] [Fintype A]
    {P : Sylow 2 A} {a b : A}
    (hgen : Subgroup.closure ({a, b} : Set A) = ⊤)
    (hnotNorm : ¬ (P : Subgroup A).Normal)
    (hsep : ∀ x : A ⧸ (P : Subgroup A), a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hidx : P.index = p) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 ^ r ∣ p.factorial ∧ 2 ^ r % p = 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  -- Quotient by N = ker (MulAction.toPermHom A (A ⧸ P)), which is normal and ≤ P
  let φ : A →* Equiv.Perm (A ⧸ (P : Subgroup A)) := MulAction.toPermHom A (A ⧸ (P : Subgroup A))
  let N : Subgroup A := φ.ker
  haveI : N.Normal := MonoidHom.normal_ker φ
  have hN_le : N ≤ (P : Subgroup A) := by
    intro g hg
    have hfix : g • ((1 : A) : A ⧸ (P : Subgroup A)) = ((1 : A) : A ⧸ (P : Subgroup A)) := by
      have := Equiv.ext_iff.mp hg ((1 : A) : A ⧸ (P : Subgroup A))
      simpa [φ, MulAction.toPermHom_apply] using this
    change ((g * 1 : A) : A ⧸ (P : Subgroup A)) = ((1 : A) : A ⧸ (P : Subgroup A)) at hfix
    rw [mul_one, QuotientGroup.eq] at hfix
    simpa using P.inv_mem hfix
  let G := A ⧸ N
  letI : Fintype G := Fintype.ofFinite G
  let π : A →* G := QuotientGroup.mk' N
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  -- Image P̄ of P in G is a Sylow 2-subgroup of G of index p
  let Pbar_sub : Subgroup G := (P : Subgroup A).map π
  have hPbar_2 : IsPGroup 2 Pbar_sub := P.isPGroup'.map π
  have hPbar_idx : Pbar_sub.index = p := by
    have h1 := Subgroup.index_map_eq (P : Subgroup A) hπ_surj
    have hker : π.ker ≤ (P : Subgroup A) := by
      rw [QuotientGroup.ker_mk']; exact hN_le
    rw [h1 hker, hidx]
  have hcardG : Nat.card G = p * Nat.card Pbar_sub := by
    have := Subgroup.index_mul_card Pbar_sub
    rw [hPbar_idx] at this
    exact this.symm
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp hPbar_2
  have hPbar_max : ∀ H : Subgroup G, IsPGroup 2 H → Pbar_sub ≤ H → Pbar_sub = H := by
    intro H hH hle
    obtain ⟨t, ht⟩ := IsPGroup.iff_card.mp hH
    have hdvd : 2 ^ t ∣ p * 2 ^ s := by
      rw [← ht, ← hs, ← hcardG]
      exact Subgroup.card_subgroup_dvd_card H
    have hcop : Nat.Coprime (2 ^ t) p :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
        obtain ⟨m, hm⟩ := hp_odd
        have := Nat.dvd_iff_mod_eq_zero.mp h
        omega)).pow_left t)
    have hdvd2 : 2 ^ t ∣ 2 ^ s := hcop.dvd_of_dvd_mul_left hdvd
    have hts : t ≤ s := (Nat.pow_dvd_pow_iff_le_right (by omega)).mp hdvd2
    have hcard_le : Nat.card H ≤ Nat.card Pbar_sub := by
      rw [ht, hs]; exact Nat.pow_le_pow_right (by omega) hts
    exact Subgroup.eq_of_le_of_card_ge hle (by simpa [Nat.card_eq_fintype_card] using hcard_le)
  let Pbar : Sylow 2 G :=
    { toSubgroup := Pbar_sub
      isPGroup' := hPbar_2
      is_maximal' := fun {H} hH hle => (hPbar_max H hH hle).symm }
  -- G acts faithfully on A ⧸ P (so Nat.card G ∣ p!)
  have hG_dvd_fact : Nat.card G ∣ p.factorial := by
    let ψ : G →* Equiv.Perm (A ⧸ (P : Subgroup A)) :=
      QuotientGroup.lift N φ (fun _ hg => hg)
    have hψ_inj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff]
      ext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        rw [MonoidHom.mem_ker, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
        rfl
    have hcard_perm : Nat.card (Equiv.Perm (A ⧸ (P : Subgroup A))) = p.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
      have hX : Fintype.card (A ⧸ (P : Subgroup A)) = p := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
      rw [hX]
    rw [← hcard_perm]
    have hrange := Subgroup.card_subgroup_dvd_card ψ.range
    let eRange : G ≃ ψ.range :=
      Equiv.ofBijective (fun g => ⟨ψ g, ⟨g, rfl⟩⟩)
        ⟨fun x y h => hψ_inj (congrArg Subtype.val h), fun y => ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩⟩
    have heq : Nat.card ψ.range = Nat.card G := Nat.card_congr eRange.symm
    rw [heq] at hrange
    exact hrange
  -- Transfer hypotheses to (G, Pbar, π a, π b)
  have hG_gen : Subgroup.closure ({π a, π b} : Set G) = ⊤ := by
    rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _ hπ_surj]
  have hPbar_notNorm : ¬ (Pbar : Subgroup G).Normal := by
    intro hnorm
    apply hnotNorm
    have hcomap : (Pbar : Subgroup G).comap π = (P : Subgroup A) := by
      ext g
      simp only [Subgroup.mem_comap, Pbar, Pbar_sub, Subgroup.mem_map]
      constructor
      · rintro ⟨x, hx, hgx⟩
        have hdiffN : x⁻¹ * g ∈ N := by
          have : π (x⁻¹ * g) = 1 := by rw [map_mul, map_inv, hgx, inv_mul_cancel]
          exact (QuotientGroup.ker_mk' N ▸ this)
        have hgeq : g = x * (x⁻¹ * g) := by group
        rw [hgeq]
        exact P.mul_mem hx (hN_le hdiffN)
      · intro hg; exact ⟨g, hg, rfl⟩
    rw [← hcomap]
    exact hnorm.comap π
  have hG_sep : ∀ x : G ⧸ (Pbar : Subgroup G),
      π a • x ≠ x ∧ π b • x ≠ x ∧ π a • x ≠ π b • x := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H q =>
      induction q using QuotientGroup.induction_on with
      | H g =>
        have hlift : ∀ u v : A,
            (π u • ((g : G) : G ⧸ (Pbar : Subgroup G)) = π v • ((g : G) : G ⧸ (Pbar : Subgroup G))) →
            u • (g : A ⧸ (P : Subgroup A)) = v • (g : A ⧸ (P : Subgroup A)) := by
          intro u v huv
          change ((π (u * g) : G) : G ⧸ (Pbar : Subgroup G)) =
            ((π (v * g) : G) : G ⧸ (Pbar : Subgroup G)) at huv
          rw [QuotientGroup.eq] at huv
          change ((u * g : A) : A ⧸ (P : Subgroup A)) = ((v * g : A) : A ⧸ (P : Subgroup A))
          rw [QuotientGroup.eq]
          rw [← map_inv, ← map_mul] at huv
          change π ((u * g)⁻¹ * (v * g)) ∈ Pbar_sub at huv
          rw [Subgroup.mem_map] at huv
          rcases huv with ⟨x, hx, hxeq⟩
          have hmemN : x⁻¹ * ((u * g)⁻¹ * (v * g)) ∈ N := by
            have : π (x⁻¹ * ((u * g)⁻¹ * (v * g))) = 1 := by
              rw [map_mul, map_inv, hxeq, inv_mul_cancel]
            exact QuotientGroup.ker_mk' N ▸ this
          have : (u * g)⁻¹ * (v * g) = x * (x⁻¹ * ((u * g)⁻¹ * (v * g))) := by group
          rw [this]
          exact P.mul_mem hx (hN_le hmemN)
        refine ⟨fun h => (hsep (g : A ⧸ (P : Subgroup A))).1
            (by simpa [one_smul] using hlift a 1 (by simpa [one_smul] using h)),
          fun h => (hsep (g : A ⧸ (P : Subgroup A))).2.1
            (by simpa [one_smul] using hlift b 1 (by simpa [one_smul] using h)),
          fun h => (hsep (g : A ⧸ (P : Subgroup A))).2.2 (hlift a b h)⟩
  -- Pick a Sylow p-subgroup Qbar of G
  obtain ⟨Qbar⟩ := (inferInstance : Nonempty (Sylow p G))
  have hQbar_notNorm : ¬ (Qbar : Subgroup G).Normal :=
    not_normal_sylow_of_prime_index hG_gen hPbar_notNorm hG_sep hp_odd
      (show Pbar.index = p from hPbar_idx) Qbar
  -- Sylow's theorem on Sylow p G
  have hn_ne1 : Nat.card (Sylow p G) ≠ 1 := by
    intro h1
    apply hQbar_notNorm
    haveI : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Sylow.normal_of_subsingleton Qbar
  have hn_mod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hn_dvd_idx : Nat.card (Sylow p G) ∣ Qbar.index := Sylow.card_dvd_index Qbar
  have hQbar_card : Nat.card Qbar = p := by
    have hQcard := Qbar.card_eq_multiplicity
    rw [hcardG, hs] at hQcard
    have hfac : (p * 2 ^ s).factorization p = 1 := by
      rw [Nat.factorization_mul hp.ne_zero (by positivity),
        Finsupp.add_apply, hp.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (fun hd => by
          have hp2 := hp.two_le
          have hle := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hd)
          obtain ⟨m, hm⟩ := hp_odd; omega)]
    rw [hQcard, hfac, pow_one]
  have hQbar_idx : Qbar.index = 2 ^ s := by
    have := Subgroup.index_mul_card (Qbar : Subgroup G)
    rw [hQbar_card, hcardG, hs] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
  rw [hQbar_idx] at hn_dvd_idx
  obtain ⟨r, -, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn_dvd_idx
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr_eq
    exact hn_ne1 hr_eq
  have hr_dvd_fact : 2 ^ r ∣ p.factorial := by
    have h1 : 2 ^ r ∣ 2 ^ s := hr_eq ▸ hn_dvd_idx
    have h2 : 2 ^ s ∣ Nat.card G := by rw [hcardG, hs]; exact dvd_mul_left _ _
    exact (h1.trans h2).trans hG_dvd_fact
  have hr_mod : 2 ^ r % p = 1 := by
    rw [← hr_eq]
    have hlt : 1 < p := hp.one_lt
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hn_mod
  exact ⟨r, hr_pos, hr_dvd_fact, hr_mod⟩

private lemma no_sylow_obstruction_11 :
    ¬ ∃ r : ℕ, 1 ≤ r ∧ 2 ^ r ∣ (11 : ℕ).factorial ∧ 2 ^ r % 11 = 1 := by
  rintro ⟨r, hr1, hdvd, hmod⟩
  have hle : r ≤ 8 := by
    by_contra hgt
    have h9 : 2 ^ 9 ∣ (11 : ℕ).factorial :=
      (Nat.pow_dvd_pow 2 (by omega : 9 ≤ r)).trans hdvd
    exact absurd h9 (by decide)
  interval_cases r <;> omega

private lemma no_sylow_obstruction_13 :
    ¬ ∃ r : ℕ, 1 ≤ r ∧ 2 ^ r ∣ (13 : ℕ).factorial ∧ 2 ^ r % 13 = 1 := by
  rintro ⟨r, hr1, hdvd, hmod⟩
  have hle : r ≤ 10 := by
    by_contra hgt
    have h11 : 2 ^ 11 ∣ (13 : ℕ).factorial :=
      (Nat.pow_dvd_pow 2 (by omega : 11 ≤ r)).trans hdvd
    exact absurd h11 (by decide)
  interval_cases r <;> omega

end PrimeIndexSylow

/- ### Section 4: Universal Odd-Order Abelian Normal Subgroup Elimination -/

section OddAbelianNormal

set_option maxHeartbeats 800000 in
private lemma cycle_of_odd_abelian_normal_left {A : Type*} [Group A] [Fintype A]
    {P : Sylow 2 A} {a b : A}
    (hgen : Subgroup.closure ({a, b} : Set A) = ⊤)
    (hodd_idx : Odd P.index)
    (hsep : ∀ x : A ⧸ (P : Subgroup A), a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    (hnc : a * b ≠ b * a)
    {N : Subgroup A} (hN_norm : N.Normal) (hN_odd : Odd (Nat.card N))
    (hN_ab : ∀ u ∈ N, ∀ v ∈ N, u * v = v * u)
    (haN : a ∈ N) (hb_notNP : b ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ cosetGraph (X := A ⧸ (P : Subgroup A)) a b := by
  classical
  let x₀ : A ⧸ (P : Subgroup A) := (1 : A)
  -- N ∩ P = ⊥ since N has odd order and P is a 2-group
  have hNP_disj : Disjoint N (P : Subgroup A) := by
    rw [Subgroup.disjoint_def]
    intro x hxN hxP
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
    have h1 : orderOf x ∣ Nat.card N := by
      have heq : orderOf x = orderOf (⟨x, hxN⟩ : N) := Subgroup.orderOf_coe (⟨x, hxN⟩ : N)
      rw [heq]; exact orderOf_dvd_natCard _
    have h2 : orderOf x ∣ 2 ^ k := by
      have heq : orderOf x = orderOf (⟨x, hxP⟩ : P) := Subgroup.orderOf_coe (⟨x, hxP⟩ : P)
      rw [← hk, heq]; exact orderOf_dvd_natCard _
    have hcop : Nat.Coprime (Nat.card N) (2 ^ k) :=
      (Nat.coprime_two_right.mpr hN_odd).pow_right k
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)
  -- Membership in N ⊔ P equals product N * P
  have hmem_NP : ∀ g : A, g ∈ (N ⊔ (P : Subgroup A) : Subgroup A) ↔
      ∃ u ∈ N, ∃ h ∈ (P : Subgroup A), g = u * h := by
    let S : Subgroup A :=
      { carrier := {g | ∃ u ∈ N, ∃ h ∈ (P : Subgroup A), g = u * h}
        one_mem' := ⟨1, N.one_mem, 1, P.one_mem, (mul_one 1).symm⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, hu₁, h₁, hh₁, rfl⟩ ⟨u₂, hu₂, h₂, hh₂, rfl⟩
          refine ⟨u₁ * (h₁ * u₂ * h₁⁻¹), N.mul_mem hu₁ (hN_norm.conj_mem u₂ hu₂ h₁),
            h₁ * h₂, P.mul_mem hh₁ hh₂, by group⟩
        inv_mem' := by
          rintro _ ⟨u, hu, h, hh, rfl⟩
          refine ⟨h⁻¹ * u⁻¹ * h, by simpa using hN_norm.conj_mem u⁻¹ (N.inv_mem hu) h⁻¹,
            h⁻¹, P.inv_mem hh, by group⟩ }
    have hNP_eq : (N ⊔ (P : Subgroup A) : Subgroup A) = S := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · intro u hu; exact ⟨u, hu, 1, P.one_mem, (mul_one u).symm⟩
        · intro h hh; exact ⟨1, N.one_mem, h, hh, (one_mul h).symm⟩
      · rintro _ ⟨u, hu, h, hh, rfl⟩
        exact Subgroup.mul_mem _ ((le_sup_left : N ≤ N ⊔ (P : Subgroup A)) hu)
          ((le_sup_right : (P : Subgroup A) ≤ N ⊔ (P : Subgroup A)) hh)
    intro g
    rw [hNP_eq]
    rfl
  -- Injectivity of N on x₀
  have hN_inj : ∀ {u v : A}, u ∈ N → v ∈ N → u • x₀ = v • x₀ → u = v := by
    intro u v hu hv heq
    change ((u * 1 : A) : A ⧸ (P : Subgroup A)) = ((v * 1 : A) : A ⧸ (P : Subgroup A)) at heq
    simp only [mul_one, QuotientGroup.eq] at heq
    have hmem : u⁻¹ * v ∈ N ⊓ (P : Subgroup A) := ⟨N.mul_mem (N.inv_mem hu) hv, heq⟩
    rw [disjoint_iff.mp hNP_disj, Subgroup.mem_bot] at hmem
    exact inv_mul_eq_one.mp hmem
  -- Disjointness of N • x₀ and (b * N) • x₀
  have hdisj_01 : ∀ {u v : A}, u ∈ N → v ∈ N → u • x₀ ≠ (b * v) • x₀ := by
    intro u v hu hv heq
    change ((u * 1 : A) : A ⧸ (P : Subgroup A)) = ((b * v * 1 : A) : A ⧸ (P : Subgroup A)) at heq
    simp only [mul_one, QuotientGroup.eq] at heq
    have hpinv : u⁻¹ * (b * v) ∈ (P : Subgroup A) := heq
    set p := u⁻¹ * (b * v)
    have hb_eq : b = (u * (p * v⁻¹ * p⁻¹)) * p := by simp [p]; group
    apply hb_notNP
    rw [hmem_NP]
    exact ⟨u * (p * v⁻¹ * p⁻¹), N.mul_mem hu (hN_norm.conj_mem v⁻¹ (N.inv_mem hv) p), p, hpinv, hb_eq⟩
  -- Since a ∈ N and A = ⟨a, b⟩, A / N is cyclic generated by bN, so N ⊔ P is normal in A
  -- and [A : N ⊔ P] is odd; hence b² ∉ N ⊔ P as well!
  have hb2_notNP : b ^ 2 ∉ (N ⊔ (P : Subgroup A) : Subgroup A) := by
    intro hb2
    -- In Q := A ⧸ N, Q is cyclic generated by π b
    let π : A →* A ⧸ N := QuotientGroup.mk' N
    have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
    let H : Subgroup (A ⧸ N) := (N ⊔ (P : Subgroup A) : Subgroup A).map π
    have hQ_cyc : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (π b) := by
      have htop : Subgroup.zpowers (π b) = ⊤ := by
        have h1 : Subgroup.closure ({π a, π b} : Set (A ⧸ N)) = ⊤ := by
          rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _ hπ_surj]
        have hπa : π a = 1 := (QuotientGroup.eq_one_iff a).mpr haN
        rw [eq_top_iff, ← h1, Subgroup.closure_le]
        rintro x (rfl | rfl)
        · rw [hπa]; exact Subgroup.one_mem _
        · exact Subgroup.mem_zpowers (π b)
      intro q; rw [htop]; trivial
    have hQ_ab : ∀ x y : A ⧸ N, x * y = y * x := by
      intro x y
      obtain ⟨m, rfl⟩ := hQ_cyc x
      obtain ⟨n, rfl⟩ := hQ_cyc y
      rw [← zpow_add, add_comm, zpow_add]
    haveI : H.Normal := ⟨fun x hx g => by rw [hQ_ab g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
    -- Index of H in A ⧸ N equals (N ⊔ P).index, which divides P.index (odd!)
    have hH_idx_odd : Odd H.index := by
      have hker : π.ker ≤ (N ⊔ (P : Subgroup A) : Subgroup A) := by
        simpa [π, QuotientGroup.ker_mk'] using le_sup_left
      rw [Subgroup.index_map_eq _ hπ_surj hker]
      have hdvd : (N ⊔ (P : Subgroup A) : Subgroup A).index ∣ P.index :=
        Subgroup.index_dvd_of_le le_sup_right
      exact Odd.of_dvd_nat hodd_idx hdvd
    -- Image of π b in (A ⧸ N) ⧸ H has order dividing 2 AND dividing odd H.index!
    let q : (A ⧸ N) ⧸ H := π b
    have hq2 : q ^ 2 = 1 := by
      change ((π b ^ 2 : A ⧸ N) : (A ⧸ N) ⧸ H) = 1
      rw [QuotientGroup.eq_one_iff, ← map_pow]
      exact ⟨b ^ 2, hb2, rfl⟩
    have hord2 : orderOf q ∣ 2 := orderOf_dvd_of_pow_eq_one hq2
    have hord_idx : orderOf q ∣ H.index := by
      rw [Subgroup.index_eq_card]
      exact orderOf_dvd_natCard q
    have hcop : Nat.Coprime 2 H.index := Nat.coprime_two_left.mpr hH_idx_odd
    have hq1 : q = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hord2 hord_idx)
    have hπb_H : π b ∈ H := (QuotientGroup.eq_one_iff (π b)).mp hq1
    rcases hπb_H with ⟨g, hg, hgb⟩
    have hdiff : g⁻¹ * b ∈ N := by
      have : π (g⁻¹ * b) = 1 := by rw [map_mul, map_inv, hgb, inv_mul_cancel]
      exact QuotientGroup.ker_mk' N ▸ this
    have : b = g * (g⁻¹ * b) := by group
    rw [this] at hb_notNP
    exact hb_notNP (Subgroup.mul_mem _ hg ((le_sup_left : N ≤ N ⊔ (P : Subgroup A)) hdiff))
  have hdisj_02 : ∀ {u v : A}, u ∈ N → v ∈ N → u • x₀ ≠ (b ^ 2 * v) • x₀ := by
    intro u v hu hv heq
    change ((u * 1 : A) : A ⧸ (P : Subgroup A)) = ((b ^ 2 * v * 1 : A) : A ⧸ (P : Subgroup A)) at heq
    simp only [mul_one, QuotientGroup.eq] at heq
    have hpinv : u⁻¹ * (b ^ 2 * v) ∈ (P : Subgroup A) := heq
    set p := u⁻¹ * (b ^ 2 * v)
    have hb2_eq : b ^ 2 = (u * (p * v⁻¹ * p⁻¹)) * p := by simp [p]; group
    apply hb2_notNP
    rw [hmem_NP]
    exact ⟨u * (p * v⁻¹ * p⁻¹), N.mul_mem hu (hN_norm.conj_mem v⁻¹ (N.inv_mem hv) p), p, hpinv, hb2_eq⟩
  have hdisj_12 : ∀ {u v : A}, u ∈ N → v ∈ N → (b * u) • x₀ ≠ (b ^ 2 * v) • x₀ := by
    intro u v hu hv heq
    apply hdisj_01 hu hv
    have : b⁻¹ • ((b * u) • x₀) = b⁻¹ • ((b ^ 2 * v) • x₀) := congrArg (b⁻¹ • ·) heq
    simpa [smul_smul, sq, mul_assoc] using this
  -- Basic facts about a and y = b⁻¹ * a * b in odd-order abelian N
  have ha1 : a ≠ 1 := fun h => (hsep x₀).1 (by simp [h])
  have hodd_ord : ∀ u ∈ N, Odd (orderOf u) := fun u hu => by
    have hdvd : orderOf u ∣ Nat.card N := by
      have heq : orderOf u = orderOf (⟨u, hu⟩ : N) := Subgroup.orderOf_coe (⟨u, hu⟩ : N)
      rw [heq]; exact orderOf_dvd_natCard _
    exact Odd.of_dvd_nat hN_odd hdvd
  have hpow_ne1_even : ∀ u ∈ N, u ≠ 1 → u ^ 2 ≠ 1 := fun u hu hu1 h2 => by
    have hdvd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have h1 := Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr (hodd_ord u hu))
      (dvd_refl _) hdvd
    exact hu1 (orderOf_eq_one_iff.mp h1)
  have ha2_ne1 : a ^ 2 ≠ 1 := hpow_ne1_even a haN ha1
  have ha4_ne1 : a ^ 4 ≠ 1 := fun h4 => ha2_ne1 (by
    have hdvd : orderOf a ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hcop : Nat.Coprime (orderOf a) 4 := by
      simpa using (Nat.coprime_two_right.mpr (hodd_ord a haN)).pow_right 2
    have h1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (dvd_refl _) hdvd)
    simp [h1])
  set y : A := b⁻¹ * a * b
  have hyN : y ∈ N := by
    have := hN_norm.conj_mem a haN b⁻¹
    simpa [y, mul_assoc] using this
  have hay : a * y = y * a := hN_ab a haN y hyN
  have hy_ne1 : y ≠ 1 := fun h => ha1 (by
    calc a = b * y * b⁻¹ := by simp only [y]; group
      _ = b * 1 * b⁻¹ := by rw [h]
      _ = 1 := by group)
  have hy_nea : y ≠ a := fun h => hnc (by
    calc a * b = b * y := by simp only [y]; group
      _ = b * a := by rw [h])
  have hN_a2i : (a ^ 2)⁻¹ ∈ N := N.inv_mem (N.pow_mem haN 2)
  have hb_inj : ∀ {u v : A}, u ∈ N → v ∈ N → (b * u) • x₀ = (b * v) • x₀ → u = v := by
    intro u v hu hv heq
    apply hN_inj hu hv
    have := congrArg (b⁻¹ • ·) heq
    simpa [smul_smul] using this
  -- Case split on y = a⁻¹, y = a², y = a⁻², or generic!
  by_cases hy_inv : y = a⁻¹
  · -- Subcase A: b⁻¹ * a * b = a⁻¹ (so a * b = b * a⁻¹)
    have hab_inv : a * b = b * a⁻¹ := by
      calc a * b = b * y := by simp only [y]; group
        _ = b * a⁻¹ := by rw [hy_inv]
    by_cases ha3 : a ^ 3 = 1
    · -- Subcase A1: a ^ 3 = 1 => Explicit 8-cycle!
      refine ⟨3, by omega, ?_⟩
      rw [show (2 : ℕ) ^ 3 = 2 * 4 by norm_num]
      let F : Fin 4 → A ⧸ (P : Subgroup A) := fun i =>
        match i.val with
        | 0 => (1 : A) • x₀
        | 1 => a⁻¹ • x₀
        | 2 => a • x₀
        | _ => (b * a) • x₀
      let T : Fin 4 → A ⧸ (P : Subgroup A) := fun i =>
        match i.val with
        | 0 => (1 : A) • x₀
        | 1 => a⁻¹ • x₀
        | 2 => (b * a) • x₀
        | _ => b • x₀
      have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
        fin_cases i <;> fin_cases j <;> simp only [F, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
        all_goals try exact absurd hij (by decide)
        · exact ha1 (inv_eq_one.mp (hN_inj N.one_mem (N.inv_mem haN) heq).symm)
        · exact ha1 (hN_inj N.one_mem haN heq).symm
        · exact hdisj_01 N.one_mem haN heq
        · exact ha2_ne1 (by
            have h := hN_inj (N.inv_mem haN) haN heq
            calc a ^ 2 = a * a := sq a
              _ = a * a⁻¹ := by nth_rw 2 [← h]
              _ = 1 := mul_inv_cancel a)
        · exact hdisj_01 (N.inv_mem haN) haN heq
        · exact hdisj_01 haN haN heq
      have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
        fin_cases i <;> fin_cases j <;> simp only [T, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
        all_goals try exact absurd hij (by decide)
        · exact ha1 (inv_eq_one.mp (hN_inj N.one_mem (N.inv_mem haN) heq).symm)
        · exact hdisj_01 N.one_mem haN heq
        · exact hdisj_01 N.one_mem N.one_mem (by simpa using heq)
        · exact hdisj_01 (N.inv_mem haN) haN heq
        · exact hdisj_01 (N.inv_mem haN) N.one_mem (by simpa using heq)
        · exact ha1 (hb_inj haN N.one_mem (by simpa using heq))
      refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
      · intro i; fin_cases i <;> apply cosetGraph_adj_ft
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp only [F, T]; rw [mul_smul]))
        · exact Or.inr (Or.inl (by
            simp only [F, T]
            rw [← mul_smul, ← mul_assoc, hab_inv]; simp))
      · intro i; fin_cases i <;> apply cosetGraph_adj_tf
        · exact Or.inr (Or.inl (by simp only [F, T]; rw [← mul_smul]; simp))
        · exact Or.inr (Or.inl (by
            simp only [F, T]; rw [← mul_smul]
            congr 1
            calc a⁻¹ = a⁻¹ * 1 := (mul_one _).symm
              _ = a⁻¹ * a ^ 3 := by rw [ha3]
              _ = a * a := by rw [pow_succ, pow_succ, pow_one]; group))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp only [F, T]; simp))
    · -- Subcase A2: a ^ 3 ≠ 1 (so ord(a) ≥ 5) => Explicit 16-cycle in 3 disjoint layers!
      refine ⟨4, by omega, ?_⟩
      rw [show (2 : ℕ) ^ 4 = 2 * 8 by norm_num]
      let F : Fin 8 → A ⧸ (P : Subgroup A) := fun i =>
        match i.val with
        | 0 => (1 : A) • x₀
        | 1 => a⁻¹ • x₀
        | 2 => (a ^ 2)⁻¹ • x₀
        | 3 => (a ^ 3)⁻¹ • x₀
        | 4 => (b * (a ^ 2)⁻¹) • x₀
        | 5 => (b * a⁻¹) • x₀
        | 6 => (b ^ 2 * a⁻¹) • x₀
        | _ => b • x₀
      let T : Fin 8 → A ⧸ (P : Subgroup A) := fun i =>
        match i.val with
        | 0 => (1 : A) • x₀
        | 1 => a⁻¹ • x₀
        | 2 => (a ^ 2)⁻¹ • x₀
        | 3 => (b * (a ^ 3)⁻¹) • x₀
        | 4 => (b * (a ^ 2)⁻¹) • x₀
        | 5 => (b ^ 2 * a⁻¹) • x₀
        | 6 => (b ^ 2 * (1 : A)) • x₀
        | _ => b • x₀
      have hN_a1i : a⁻¹ ∈ N := N.inv_mem haN
      have hN_a3i : (a ^ 3)⁻¹ ∈ N := N.inv_mem (N.pow_mem haN 3)
      have ha_pow_ne : ∀ {r s : ℕ}, r < s → s ≤ 3 → (a ^ r)⁻¹ ≠ (a ^ s)⁻¹ := by
        intro r s hrs hs heq
        have h1 : a ^ (s - r) = 1 := by
          have : a ^ r = a ^ s := inv_injective heq
          have hadd : a ^ r * a ^ (s - r) = a ^ r * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hrs), mul_one, ← this]
          exact mul_left_cancel hadd
        have hdiff : s - r = 1 ∨ s - r = 2 ∨ s - r = 3 := by omega
        rcases hdiff with h | h | h
        · rw [h, pow_one] at h1; exact ha1 h1
        · rw [h] at h1; exact ha2_ne1 h1
        · rw [h] at h1; exact ha3 h1
      have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
        fin_cases i <;> fin_cases j <;> simp only [F, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
        all_goals try exact absurd hij (by decide)
        -- Layer 0 vs 0
        · exact ha_pow_ne (by omega : 0 < 1) (by omega) (by simpa using hN_inj N.one_mem hN_a1i heq)
        · exact ha_pow_ne (by omega : 0 < 2) (by omega) (by simpa using hN_inj N.one_mem hN_a2i heq)
        · exact ha_pow_ne (by omega : 0 < 3) (by omega) (by simpa using hN_inj N.one_mem hN_a3i heq)
        · exact hdisj_01 N.one_mem hN_a2i heq
        · exact hdisj_01 N.one_mem hN_a1i heq
        · exact hdisj_02 N.one_mem hN_a1i heq
        · exact hdisj_01 N.one_mem N.one_mem (by simpa using heq)
        · exact ha_pow_ne (by omega : 1 < 2) (by omega) (by simpa using hN_inj hN_a1i hN_a2i heq)
        · exact ha_pow_ne (by omega : 1 < 3) (by omega) (by simpa using hN_inj hN_a1i hN_a3i heq)
        · exact hdisj_01 hN_a1i hN_a2i heq
        · exact hdisj_01 hN_a1i hN_a1i heq
        · exact hdisj_02 hN_a1i hN_a1i heq
        · exact hdisj_01 hN_a1i N.one_mem (by simpa using heq)
        · exact ha_pow_ne (by omega : 2 < 3) (by omega) (by simpa using hN_inj hN_a2i hN_a3i heq)
        · exact hdisj_01 hN_a2i hN_a2i heq
        · exact hdisj_01 hN_a2i hN_a1i heq
        · exact hdisj_02 hN_a2i hN_a1i heq
        · exact hdisj_01 hN_a2i N.one_mem (by simpa using heq)
        · exact hdisj_01 hN_a3i hN_a2i heq
        · exact hdisj_01 hN_a3i hN_a1i heq
        · exact hdisj_02 hN_a3i hN_a1i heq
        · exact hdisj_01 hN_a3i N.one_mem (by simpa using heq)
        -- Layer 1 vs 1, 2
        · exact ha_pow_ne (by omega : 1 < 2) (by omega) (by simpa using (hb_inj hN_a2i hN_a1i heq).symm)
        · exact hdisj_12 hN_a2i hN_a1i heq
        · exact ha_pow_ne (by omega : 0 < 2) (by omega) (by simpa using (hb_inj hN_a2i N.one_mem (by simpa using heq)).symm)
        · exact hdisj_12 hN_a1i hN_a1i heq
        · exact ha_pow_ne (by omega : 0 < 1) (by omega) (by simpa using (hb_inj hN_a1i N.one_mem (by simpa using heq)).symm)
        -- Layer 2 vs 1
        · exact hdisj_12 N.one_mem hN_a1i (by simpa using heq.symm)
      have hb2_inj : ∀ {u v : A}, u ∈ N → v ∈ N → (b ^ 2 * u) • x₀ = (b ^ 2 * v) • x₀ → u = v := by
        intro u v hu hv heq
        apply hN_inj hu hv
        have := congrArg ((b ^ 2)⁻¹ • ·) heq
        simpa [smul_smul] using this
      have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
        fin_cases i <;> fin_cases j <;> simp only [T, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
        all_goals try exact absurd hij (by decide)
        · exact ha_pow_ne (by omega : 0 < 1) (by omega) (by simpa using hN_inj N.one_mem hN_a1i heq)
        · exact ha_pow_ne (by omega : 0 < 2) (by omega) (by simpa using hN_inj N.one_mem hN_a2i heq)
        · exact hdisj_01 N.one_mem hN_a3i heq
        · exact hdisj_01 N.one_mem hN_a2i heq
        · exact hdisj_02 N.one_mem hN_a1i heq
        · exact hdisj_02 N.one_mem N.one_mem heq
        · exact hdisj_01 N.one_mem N.one_mem (by simpa using heq)
        · exact ha_pow_ne (by omega : 1 < 2) (by omega) (by simpa using hN_inj hN_a1i hN_a2i heq)
        · exact hdisj_01 hN_a1i hN_a3i heq
        · exact hdisj_01 hN_a1i hN_a2i heq
        · exact hdisj_02 hN_a1i hN_a1i heq
        · exact hdisj_02 hN_a1i N.one_mem heq
        · exact hdisj_01 hN_a1i N.one_mem (by simpa using heq)
        · exact hdisj_01 hN_a2i hN_a3i heq
        · exact hdisj_01 hN_a2i hN_a2i heq
        · exact hdisj_02 hN_a2i hN_a1i heq
        · exact hdisj_02 hN_a2i N.one_mem heq
        · exact hdisj_01 hN_a2i N.one_mem (by simpa using heq)
        · exact ha_pow_ne (by omega : 2 < 3) (by omega) (by simpa using (hb_inj hN_a3i hN_a2i heq).symm)
        · exact hdisj_12 hN_a3i hN_a1i heq
        · exact hdisj_12 hN_a3i N.one_mem heq
        · exact ha_pow_ne (by omega : 0 < 3) (by omega) (by simpa using (hb_inj hN_a3i N.one_mem (by simpa using heq)).symm)
        · exact hdisj_12 hN_a2i hN_a1i heq
        · exact hdisj_12 hN_a2i N.one_mem heq
        · exact ha_pow_ne (by omega : 0 < 2) (by omega) (by simpa using (hb_inj hN_a2i N.one_mem (by simpa using heq)).symm)
        · exact ha1 (inv_eq_one.mp (hb2_inj hN_a1i N.one_mem heq))
        · exact hdisj_12 N.one_mem hN_a1i (by simpa using heq.symm)
        · exact hdisj_12 N.one_mem N.one_mem (by simpa using heq.symm)
      have hab2' : a * b ^ 2 = b ^ 2 * a := by
        have hinv : a⁻¹ * b = b * a := by
          have : b = a⁻¹ * b * a⁻¹ := by
            calc b = a⁻¹ * (a * b) := by group
              _ = a⁻¹ * (b * a⁻¹) := by rw [hab_inv]
              _ = a⁻¹ * b * a⁻¹ := by group
          calc a⁻¹ * b = (a⁻¹ * b * a⁻¹) * a := by group
            _ = b * a := by rw [← this]
        calc a * b ^ 2 = (a * b) * b := by rw [sq]; group
          _ = b * (a⁻¹ * b) := by rw [hab_inv]; group
          _ = b * (b * a) := by rw [hinv]
          _ = b ^ 2 * a := by rw [sq]; group
      refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
      · intro i; fin_cases i <;> apply cosetGraph_adj_ft
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp only [F, T]; rw [← mul_smul]))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp only [F, T]; rw [← mul_smul]; congr 1; rw [sq]; group))
        · exact Or.inr (Or.inl (by
            simp only [F, T]; rw [← mul_smul]; congr 1
            calc b ^ 2 * 1 = b ^ 2 * (a * a⁻¹) := by group
              _ = (b ^ 2 * a) * a⁻¹ := by group
              _ = (a * b ^ 2) * a⁻¹ := by rw [← hab2']
              _ = a * (b ^ 2 * a⁻¹) := by group))
        · exact Or.inl rfl
      · intro i; fin_cases i <;> apply cosetGraph_adj_tf
        · exact Or.inr (Or.inl (by simp only [F, T]; rw [← mul_smul]; simp))
        · exact Or.inr (Or.inl (by simp only [F, T]; rw [← mul_smul]; congr 1; group))
        · exact Or.inr (Or.inl (by simp only [F, T]; rw [← mul_smul]; congr 1; group))
        · exact Or.inr (Or.inl (by
            simp only [F, T]; rw [← mul_smul]; congr 1
            calc b * (a ^ 3)⁻¹ = (b * a⁻¹) * (a ^ 2)⁻¹ := by group
              _ = (a * b) * (a ^ 2)⁻¹ := by rw [← hab_inv]
              _ = a * (b * (a ^ 2)⁻¹) := by group))
        · exact Or.inr (Or.inl (by
            simp only [F, T]; rw [← mul_smul]; congr 1
            calc b * (a ^ 2)⁻¹ = (b * a⁻¹) * a⁻¹ := by group
              _ = (a * b) * a⁻¹ := by rw [← hab_inv]
              _ = a * (b * a⁻¹) := by group))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp only [F, T]; rw [← mul_smul]; congr 1; rw [sq]; group))
        · exact Or.inr (Or.inr (by simp only [F, T]; simp))
  · -- Subcase B: y ≠ a⁻¹ (exact lift of Batch 48 Cases 2a, 2b, 2c!)
    by_cases hy2 : y = a ^ 2
    · -- Case 2a: y = a^2 => Explicit 8-cycle!
      refine ⟨3, by omega, ?_⟩
      rw [show (2 : ℕ) ^ 3 = 2 * 4 by norm_num]
      let F : Fin 4 → A ⧸ (P : Subgroup A) := fun i =>
        match i.val with
        | 0 => (1 : A) • x₀
        | 1 => a⁻¹ • x₀
        | 2 => (a ^ 2)⁻¹ • x₀
        | _ => (b * (a ^ 2)⁻¹) • x₀
      let T : Fin 4 → A ⧸ (P : Subgroup A) := fun i =>
        match i.val with
        | 0 => (1 : A) • x₀
        | 1 => a⁻¹ • x₀
        | 2 => (b * (a ^ 2)⁻¹) • x₀
        | _ => (a * b * (a ^ 2)⁻¹) • x₀
      have hT3_eq : a * b * (a ^ 2)⁻¹ = b * (y * (a ^ 2)⁻¹) := by simp only [y]; group
      have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
        fin_cases i <;> fin_cases j <;> simp only [F, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
        all_goals try exact absurd hij (by decide)
        · exact ha1 (inv_eq_one.mp (hN_inj N.one_mem (N.inv_mem haN) heq).symm)
        · exact ha2_ne1 (inv_eq_one.mp (hN_inj N.one_mem hN_a2i heq).symm)
        · exact hdisj_01 N.one_mem hN_a2i heq
        · exact ha1 (by
            have h := hN_inj (N.inv_mem haN) hN_a2i heq
            have : a ^ 2 * a⁻¹ = a ^ 2 * (a ^ 2)⁻¹ := congrArg (a ^ 2 * ·) h
            simpa [sq, mul_assoc] using this)
        · exact hdisj_01 (N.inv_mem haN) hN_a2i heq
        · exact hdisj_01 hN_a2i hN_a2i heq
      have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
        fin_cases i <;> fin_cases j <;> simp only [T, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
        all_goals try exact absurd hij (by decide)
        · exact ha1 (inv_eq_one.mp (hN_inj N.one_mem (N.inv_mem haN) heq).symm)
        · exact hdisj_01 N.one_mem hN_a2i heq
        · exact hdisj_01 N.one_mem (N.mul_mem hyN hN_a2i) (by rwa [hT3_eq] at heq)
        · exact hdisj_01 (N.inv_mem haN) hN_a2i heq
        · exact hdisj_01 (N.inv_mem haN) (N.mul_mem hyN hN_a2i) (by rwa [hT3_eq] at heq)
        · exact hy_ne1 (by
            rw [hT3_eq] at heq
            have h := hb_inj hN_a2i (N.mul_mem hyN hN_a2i) heq
            calc y = (y * (a ^ 2)⁻¹) * a ^ 2 := by group
              _ = (a ^ 2)⁻¹ * a ^ 2 := by rw [← h]
              _ = 1 := inv_mul_cancel _)
      refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
      · intro i; fin_cases i <;> apply cosetGraph_adj_ft
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp only [F, T]; rw [← mul_smul]))
        · exact Or.inr (Or.inl (by simp only [F, T]; rw [← mul_smul]; congr 1; group))
      · intro i; fin_cases i <;> apply cosetGraph_adj_tf
        · exact Or.inr (Or.inl (by simp only [F, T]; rw [← mul_smul]; simp))
        · exact Or.inr (Or.inl (by simp only [F, T]; rw [← mul_smul]; congr 1; group))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by
            simp only [F, T]; rw [← mul_smul]; congr 1
            calc a * b * (a ^ 2)⁻¹ = b * (y * (a ^ 2)⁻¹) := hT3_eq
              _ = b * 1 := by rw [hy2, mul_inv_cancel]
              _ = b * 1 := rfl))
    · by_cases hy2i : y = (a ^ 2)⁻¹
      · -- Case 2b: y = (a^2)⁻¹ => Explicit 8-cycle!
        refine ⟨3, by omega, ?_⟩
        rw [show (2 : ℕ) ^ 3 = 2 * 4 by norm_num]
        let F : Fin 4 → A ⧸ (P : Subgroup A) := fun i =>
          match i.val with
          | 0 => (1 : A) • x₀
          | 1 => b • x₀
          | 2 => y • x₀
          | _ => (a * y) • x₀
        let T : Fin 4 → A ⧸ (P : Subgroup A) := fun i =>
          match i.val with
          | 0 => b • x₀
          | 1 => (a * b) • x₀
          | 2 => (a * y) • x₀
          | _ => (1 : A) • x₀
        have hay_ne1 : a * y ≠ 1 := fun h => ha1 (by
          rw [hy2i] at h
          have : a⁻¹ = 1 := by calc a⁻¹ = a * (a ^ 2)⁻¹ := by group
            _ = 1 := h
          exact inv_eq_one.mp this)
        have hF : Function.Injective F := injective_of_lt fun i j hij heq => by
          fin_cases i <;> fin_cases j <;> simp only [F, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
          all_goals try exact absurd hij (by decide)
          · exact hdisj_01 N.one_mem N.one_mem (by simpa using heq)
          · exact hy_ne1 (hN_inj N.one_mem hyN heq).symm
          · exact hay_ne1 (hN_inj N.one_mem (N.mul_mem haN hyN) heq).symm
          · exact hdisj_01 hyN N.one_mem (by simpa using heq.symm)
          · exact hdisj_01 (N.mul_mem haN hyN) N.one_mem (by simpa using heq.symm)
          · exact ha1 (by
              have h := hN_inj hyN (N.mul_mem haN hyN) heq
              have : 1 * y = a * y := by simpa using h
              exact (mul_right_cancel this).symm)
        have hT : Function.Injective T := injective_of_lt fun i j hij heq => by
          have hab_eq : a * b = b * y := by simp only [y]; group
          fin_cases i <;> fin_cases j <;> simp only [T, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
          all_goals try exact absurd hij (by decide)
          · exact hy_ne1 (by
              rw [hab_eq] at heq
              exact (hb_inj N.one_mem hyN (by simpa using heq)).symm)
          · exact hdisj_01 (N.mul_mem haN hyN) N.one_mem (by simpa using heq.symm)
          · exact hdisj_01 N.one_mem N.one_mem (by simpa using heq.symm)
          · exact hdisj_01 (N.mul_mem haN hyN) hyN (by rw [hab_eq] at heq; exact heq.symm)
          · exact hdisj_01 N.one_mem hyN (by rw [hab_eq] at heq; exact heq.symm)
          · exact hay_ne1 (hN_inj (N.mul_mem haN hyN) N.one_mem heq)
        refine cycleGraph_copy_of_bipartite (by omega) F T hF hT ?_ ?_
        · intro i; fin_cases i <;> apply cosetGraph_adj_ft
          · exact Or.inr (Or.inr (by simp only [F, T]; simp))
          · exact Or.inr (Or.inl (by simp only [F, T]; rw [← mul_smul]))
          · exact Or.inr (Or.inl (by simp only [F, T]; rw [← mul_smul]))
          · exact Or.inr (Or.inl (by
              simp only [F, T]; rw [← mul_smul]; congr 1
              rw [hy2i]; group))
        · intro i; fin_cases i <;> apply cosetGraph_adj_tf
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by simp only [F, T]; rw [← mul_smul]; congr 1; simp only [y]; group))
          · exact Or.inl rfl
          · exact Or.inl rfl
      · -- Case 2c: Generic y ∉ {1, a, a⁻¹, a², a⁻²} => Explicit 16-cycle!
        refine ⟨4, by omega, ?_⟩
        rw [show (2 : ℕ) ^ 4 = 2 * 8 by norm_num]
        let Fc : Fin 8 → A ⧸ (P : Subgroup A) := fun i =>
          match i.val with
          | 0 => (1 : A) • x₀
          | 1 => a⁻¹ • x₀
          | 2 => (a ^ 2)⁻¹ • x₀
          | 3 => (b * (a ^ 2)⁻¹) • x₀
          | 4 => ((a ^ 2)⁻¹ * y) • x₀
          | 5 => (a⁻¹ * y) • x₀
          | 6 => y • x₀
          | _ => b • x₀
        let Tc : Fin 8 → A ⧸ (P : Subgroup A) := fun i =>
          match i.val with
          | 0 => (1 : A) • x₀
          | 1 => a⁻¹ • x₀
          | 2 => (b * (a ^ 2)⁻¹) • x₀
          | 3 => (b * ((a ^ 2)⁻¹ * y)) • x₀
          | 4 => (a⁻¹ * y) • x₀
          | 5 => y • x₀
          | 6 => (b * y) • x₀
          | _ => b • x₀
        have hN_a1i : a⁻¹ ∈ N := N.inv_mem haN
        have hN_a2y : (a ^ 2)⁻¹ * y ∈ N := N.mul_mem hN_a2i hyN
        have hN_a1y : a⁻¹ * y ∈ N := N.mul_mem hN_a1i hyN
        have hy_a1 : a⁻¹ * y ≠ 1 := fun h => hy_nea (by
          calc y = a * (a⁻¹ * y) := by group
            _ = a * 1 := by rw [h]
            _ = a := mul_one a)
        have hy_a2 : (a ^ 2)⁻¹ * y ≠ 1 := fun h => hy2 (by
          calc y = a ^ 2 * ((a ^ 2)⁻¹ * y) := by group
            _ = a ^ 2 * 1 := by rw [h]
            _ = a ^ 2 := mul_one _)
        have hy_a1_a1i : a⁻¹ * y ≠ a⁻¹ := fun h => hy_ne1 (by simpa using h)
        have hy_a2_a1i : (a ^ 2)⁻¹ * y ≠ a⁻¹ := fun h => hy_nea (by
          calc y = a ^ 2 * ((a ^ 2)⁻¹ * y) := by group
            _ = a ^ 2 * a⁻¹ := by rw [h]
            _ = a := by group)
        have hy_a2_a2i : (a ^ 2)⁻¹ * y ≠ (a ^ 2)⁻¹ := fun h => hy_ne1 (by simpa using h)
        have hy_a1_a2i : a⁻¹ * y ≠ (a ^ 2)⁻¹ := fun h => hy_inv (by
          calc y = a * (a⁻¹ * y) := by group
            _ = a * (a ^ 2)⁻¹ := by rw [h]
            _ = a⁻¹ := by group)
        have hy_eq_a1i : y ≠ a⁻¹ := hy_inv
        have hy_eq_a2i : y ≠ (a ^ 2)⁻¹ := hy2i
        have ha1i_ne_a2i : a⁻¹ ≠ (a ^ 2)⁻¹ := fun h => ha1 (by
          calc a = a ^ 2 * a⁻¹ := by group
            _ = a ^ 2 * (a ^ 2)⁻¹ := by rw [h]
            _ = 1 := mul_inv_cancel _)
        have hFc : Function.Injective Fc := injective_of_lt fun i j hij heq => by
          fin_cases i <;> fin_cases j <;> simp only [Fc, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
          all_goals try exact absurd hij (by decide)
          · exact ha1 (inv_eq_one.mp (hN_inj N.one_mem hN_a1i heq).symm)
          · exact ha2_ne1 (inv_eq_one.mp (hN_inj N.one_mem hN_a2i heq).symm)
          · exact hdisj_01 N.one_mem hN_a2i heq
          · exact hy_a2 (hN_inj N.one_mem hN_a2y heq).symm
          · exact hy_a1 (hN_inj N.one_mem hN_a1y heq).symm
          · exact hy_ne1 (hN_inj N.one_mem hyN heq).symm
          · exact hdisj_01 N.one_mem N.one_mem (by simpa using heq)
          · exact ha1i_ne_a2i (hN_inj hN_a1i hN_a2i heq)
          · exact hdisj_01 hN_a1i hN_a2i heq
          · exact hy_a2_a1i (hN_inj hN_a1i hN_a2y heq).symm
          · exact hy_a1_a1i (hN_inj hN_a1i hN_a1y heq).symm
          · exact hy_eq_a1i (hN_inj hN_a1i hyN heq).symm
          · exact hdisj_01 hN_a1i N.one_mem (by simpa using heq)
          · exact hdisj_01 hN_a2i hN_a2i heq
          · exact hy_a2_a2i (hN_inj hN_a2i hN_a2y heq).symm
          · exact hy_a1_a2i (hN_inj hN_a2i hN_a1y heq).symm
          · exact hy_eq_a2i (hN_inj hN_a2i hyN heq).symm
          · exact hdisj_01 hN_a2i N.one_mem (by simpa using heq)
          · exact hdisj_01 hN_a2y hN_a2i heq.symm
          · exact hdisj_01 hN_a1y hN_a2i heq.symm
          · exact hdisj_01 hyN hN_a2i heq.symm
          · exact ha2_ne1 (inv_eq_one.mp (hb_inj hN_a2i N.one_mem (by simpa using heq)))
          · exact ha1i_ne_a2i (mul_right_cancel (hN_inj hN_a2y hN_a1y heq)).symm
          · exact ha2_ne1 (by simpa using hN_inj hN_a2y hyN heq)
          · exact hdisj_01 hN_a2y N.one_mem (by simpa using heq)
          · exact ha1 (by simpa using hN_inj hN_a1y hyN heq)
          · exact hdisj_01 hN_a1y N.one_mem (by simpa using heq)
          · exact hdisj_01 hyN N.one_mem (by simpa using heq)
        have hTc : Function.Injective Tc := injective_of_lt fun i j hij heq => by
          fin_cases i <;> fin_cases j <;> simp only [Tc, Fin.val_zero, Fin.val_one, Fin.val_two] at heq
          all_goals try exact absurd hij (by decide)
          · exact ha1 (inv_eq_one.mp (hN_inj N.one_mem hN_a1i heq).symm)
          · exact hdisj_01 N.one_mem hN_a2i heq
          · exact hdisj_01 N.one_mem hN_a2y heq
          · exact hy_a1 (hN_inj N.one_mem hN_a1y heq).symm
          · exact hy_ne1 (hN_inj N.one_mem hyN heq).symm
          · exact hdisj_01 N.one_mem hyN heq
          · exact hdisj_01 N.one_mem N.one_mem (by simpa using heq)
          · exact hdisj_01 hN_a1i hN_a2i heq
          · exact hdisj_01 hN_a1i hN_a2y heq
          · exact hy_a1_a1i (hN_inj hN_a1i hN_a1y heq).symm
          · exact hy_eq_a1i (hN_inj hN_a1i hyN heq).symm
          · exact hdisj_01 hN_a1i hyN heq
          · exact hdisj_01 hN_a1i N.one_mem (by simpa using heq)
          · exact hy_a2_a2i (hb_inj hN_a2i hN_a2y heq).symm
          · exact hdisj_01 hN_a1y hN_a2i heq.symm
          · exact hdisj_01 hyN hN_a2i heq.symm
          · exact hy_eq_a2i (hb_inj hN_a2i hyN heq).symm
          · exact ha2_ne1 (inv_eq_one.mp (hb_inj hN_a2i N.one_mem (by simpa using heq)))
          · exact hdisj_01 hN_a1y hN_a2y heq.symm
          · exact hdisj_01 hyN hN_a2y heq.symm
          · exact ha2_ne1 (by simpa using hb_inj hN_a2y hyN heq)
          · exact hy_a2 (hb_inj hN_a2y N.one_mem (by simpa using heq))
          · exact ha1 (by simpa using hN_inj hN_a1y hyN heq)
          · exact hdisj_01 hN_a1y hyN heq
          · exact hdisj_01 hN_a1y N.one_mem (by simpa using heq)
          · exact hdisj_01 hyN hyN heq
          · exact hdisj_01 hyN N.one_mem (by simpa using heq)
          · exact hy_ne1 (hb_inj hyN N.one_mem (by simpa using heq))
        have hab_y : a * b = b * y := by simp only [y]; group
        refine cycleGraph_copy_of_bipartite (by omega) Fc Tc hFc hTc ?_ ?_
        · intro i; fin_cases i <;> apply cosetGraph_adj_ft
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by simp only [Fc, Tc]; rw [← mul_smul]))
          · exact Or.inr (Or.inl (by
              simp only [Fc, Tc]; rw [← mul_smul]; congr 1
              calc b * ((a ^ 2)⁻¹ * y) = b * (y * (a ^ 2)⁻¹) := by
                    rw [hN_ab (a ^ 2)⁻¹ hN_a2i y hyN]
                _ = (b * y) * (a ^ 2)⁻¹ := by group
                _ = (a * b) * (a ^ 2)⁻¹ := by rw [← hab_y]
                _ = a * (b * (a ^ 2)⁻¹) := by group))
          · exact Or.inr (Or.inl (by simp only [Fc, Tc]; rw [← mul_smul]; congr 1; group))
          · exact Or.inr (Or.inl (by simp only [Fc, Tc]; rw [← mul_smul]; congr 1; group))
          · exact Or.inr (Or.inr (by simp only [Fc, Tc]; rw [← mul_smul]))
          · exact Or.inl rfl
        · intro i; fin_cases i <;> apply cosetGraph_adj_tf
          · exact Or.inr (Or.inl (by simp only [Fc, Tc]; rw [← mul_smul]; simp))
          · exact Or.inr (Or.inl (by simp only [Fc, Tc]; rw [← mul_smul]; congr 1; group))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by simp only [Fc, Tc]; rw [← mul_smul]))
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by simp only [Fc, Tc]; rw [← mul_smul]; congr 1; exact hab_y.symm))
          · exact Or.inr (Or.inr (by simp only [Fc, Tc]; simp))

private lemma cycle_of_odd_abelian_normal {A : Type*} [Group A] [Fintype A]
    {P : Sylow 2 A} {a b : A}
    (hgen : Subgroup.closure ({a, b} : Set A) = ⊤)
    (hodd_idx : Odd P.index)
    (hsep : ∀ x : A ⧸ (P : Subgroup A), a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x)
    (hnc : a * b ≠ b * a)
    {N : Subgroup A} (hN_norm : N.Normal) (hN_odd : Odd (Nat.card N))
    (hN_ab : ∀ u ∈ N, ∀ v ∈ N, u * v = v * u)
    (hmem : (a ∈ N ∧ b ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
            (b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
            (a⁻¹ * b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A))) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ cosetGraph (X := A ⧸ (P : Subgroup A)) a b := by
  rcases hmem with ⟨haN, hb⟩ | ⟨hbN, ha⟩ | ⟨habN, ha⟩
  · exact cycle_of_odd_abelian_normal_left hgen hodd_idx hsep hnc hN_norm hN_odd hN_ab haN hb
  · rw [cosetGraph_symm_swap]
    have hgen' : Subgroup.closure ({b, a} : Set A) = ⊤ := by rwa [Set.pair_comm]
    exact cycle_of_odd_abelian_normal_left hgen' hodd_idx
      (fun x => ⟨(hsep x).2.1, (hsep x).1, (hsep x).2.2.symm⟩) hnc.symm
      hN_norm hN_odd hN_ab hbN ha
  · -- Shift left by a⁻¹: (a, b) ↦ (a⁻¹, a⁻¹ * b), then swap to (a⁻¹ * b, a⁻¹)!
    have hgen' : Subgroup.closure ({a⁻¹ * b, a⁻¹} : Set A) = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro y (hy | hy)
      · rw [hy]
        have : a = (a⁻¹)⁻¹ := (inv_inv a).symm
        rw [this]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [hy]
        have : b = (a⁻¹)⁻¹ * (a⁻¹ * b) := by rw [inv_inv]; group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
          (Subgroup.subset_closure (by simp))
    have hsep' : ∀ x : A ⧸ (P : Subgroup A),
        (a⁻¹ * b) • x ≠ x ∧ a⁻¹ • x ≠ x ∧ (a⁻¹ * b) • x ≠ a⁻¹ • x := by
      intro x
      refine ⟨fun h => (hsep x).2.2 (by
          have h1 := congrArg (a • ·) h
          rw [smul_smul, mul_inv_cancel_left] at h1
          exact h1.symm),
        fun h => (hsep x).1 (by
          have h1 := congrArg (a • ·) h
          rw [smul_smul, mul_inv_cancel, one_smul] at h1
          exact h1.symm),
        fun h => (hsep x).2.1 (by
          have h1 := congrArg (a • ·) h
          rw [smul_smul, mul_inv_cancel_left, smul_smul, mul_inv_cancel, one_smul] at h1
          exact h1)⟩
    have hnc' : (a⁻¹ * b) * a⁻¹ ≠ a⁻¹ * (a⁻¹ * b) := fun h => hnc (by
      have : b = a⁻¹ * b * a := by
        calc b = a * (a⁻¹ * b) * a⁻¹ * a := by group
          _ = a * ((a⁻¹ * b) * a⁻¹) * a := by group
          _ = a * (a⁻¹ * (a⁻¹ * b)) * a := by rw [h]
          _ = a⁻¹ * b * a := by group
      calc a * b = a * (a⁻¹ * b * a) := by rw [← this]
        _ = b * a := by group)
    have ha_inv_notNP : a⁻¹ ∉ (N ⊔ (P : Subgroup A) : Subgroup A) :=
      fun h => ha (by simpa using Subgroup.inv_mem _ h)
    obtain ⟨k, hk, hcopy⟩ := cycle_of_odd_abelian_normal_left hgen' hodd_idx hsep' hnc'
      hN_norm hN_odd hN_ab habN ha_inv_notNP
    rw [cosetGraph_symm_swap] at hcopy
    exact ⟨k, hk, hcopy.trans ⟨(cosetGraph_shift_left a b).symm.toCopy⟩⟩

end OddAbelianNormal

/- ### Strengthened Open Core (`15 ≤ P.index`, Solvable vs Non-Solvable) -/

/-- Solvable non-normal Sylow 2-subgroup open core with `15 ≤ P.index`, prime-index Sylow
obstruction, `C_4`-free action, and no odd-order abelian normal disjoint-coset pair. -/
def H1 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (P : Sylow 2 A) (a b : A),
    Group.IsSolvable A →
    Subgroup.closure ({a, b} : Set A) = ⊤ →
    ¬ (P : Subgroup A).Normal → 3 ≤ Nat.card (Sylow 2 A) →
    Odd P.index → 15 ≤ P.index → P.index < Nat.card A →
    (∀ p : ℕ, p.Prime → P.index = p → ∃ r : ℕ, 1 ≤ r ∧ 2 ^ r ∣ p.factorial ∧ 2 ^ r % p = 1) →
    (∀ x : A ⧸ (P : Subgroup A), a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x ∧
      a • (a • x) ≠ x ∧ b • (b • x) ≠ x ∧ a • (b • x) ≠ x ∧ b • (a • x) ≠ x ∧
      (a⁻¹ * b) • ((a⁻¹ * b) • x) ≠ x) →
    (∃ z : A, z ≠ 1 ∧ z ^ 2 = 1 ∧
      3 ≤ {x : A ⧸ (P : Subgroup A) | z • x = x}.ncard) →
    P.index ≤ 3 * {x : A ⧸ (P : Subgroup A) | a • b • x ≠ b • a • x}.ncard →
    (∀ N : Subgroup A, N.Normal → Odd (Nat.card N) →
      (∀ u ∈ N, ∀ v ∈ N, u * v = v * u) →
      ¬ ((a ∈ N ∧ b ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
         (b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
         (a⁻¹ * b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A)))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel
      (fun u v : Bool × (A ⧸ (P : Subgroup A)) => u.1 = false ∧ v.1 = true ∧
        (v.2 = u.2 ∨ v.2 = a • u.2 ∨ v.2 = b • u.2))

/-- Non-solvable non-normal Sylow 2-subgroup open core (`15 ≤ P.index`, starting at `A_5`). -/
def H2 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (P : Sylow 2 A) (a b : A),
    ¬ Group.IsSolvable A →
    Subgroup.closure ({a, b} : Set A) = ⊤ →
    ¬ (P : Subgroup A).Normal → 3 ≤ Nat.card (Sylow 2 A) →
    Odd P.index → 15 ≤ P.index → P.index < Nat.card A →
    (∀ p : ℕ, p.Prime → P.index = p → ∃ r : ℕ, 1 ≤ r ∧ 2 ^ r ∣ p.factorial ∧ 2 ^ r % p = 1) →
    (∀ x : A ⧸ (P : Subgroup A), a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x ∧
      a • (a • x) ≠ x ∧ b • (b • x) ≠ x ∧ a • (b • x) ≠ x ∧ b • (a • x) ≠ x ∧
      (a⁻¹ * b) • ((a⁻¹ * b) • x) ≠ x) →
    (∃ z : A, z ≠ 1 ∧ z ^ 2 = 1 ∧
      3 ≤ {x : A ⧸ (P : Subgroup A) | z • x = x}.ncard) →
    P.index ≤ 3 * {x : A ⧸ (P : Subgroup A) | a • b • x ≠ b • a • x}.ncard →
    (∀ N : Subgroup A, N.Normal → Odd (Nat.card N) →
      (∀ u ∈ N, ∀ v ∈ N, u * v = v * u) →
      ¬ ((a ∈ N ∧ b ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
         (b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
         (a⁻¹ * b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A)))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel
      (fun u v : Bool × (A ⧸ (P : Subgroup A)) => u.1 = false ∧ v.1 = true ∧
        (v.2 = u.2 ∨ v.2 = a • u.2 ∨ v.2 = b • u.2))

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 A _ _ P a b hgen hnotNorm hsylow3 hodd h7 hlt hsep hz hdef
  letI : Fintype (A ⧸ (P : Subgroup A)) := Fintype.ofFinite _
  -- Step 1: Rule out any C_4 witness
  by_cases hc4 : ∃ x : A ⧸ (P : Subgroup A),
      a • (a • x) = x ∨ b • (b • x) = x ∨ a • (b • x) = x ∨ b • (a • x) = x ∨
      (a⁻¹ * b) • ((a⁻¹ * b) • x) = x
  · obtain ⟨x, hx⟩ := hc4
    refine ⟨2, by omega, ?_⟩
    rcases hx with h | h | h | h | h
    · exact cycle4_of_sq_a hsep h
    · exact cycle4_of_sq_b hsep h
    · exact cycle4_of_ab hsep h
    · exact cycle4_of_ba hsep h
    · exact cycle4_of_sq_ainv_b hsep h
  push Not at hc4
  have hsep_strong : ∀ x : A ⧸ (P : Subgroup A), a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x ∧
      a • (a • x) ≠ x ∧ b • (b • x) ≠ x ∧ a • (b • x) ≠ x ∧ b • (a • x) ≠ x ∧
      (a⁻¹ * b) • ((a⁻¹ * b) • x) ≠ x := fun x =>
    ⟨(hsep x).1, (hsep x).2.1, (hsep x).2.2, (hc4 x).1, (hc4 x).2.1,
      (hc4 x).2.2.1, (hc4 x).2.2.2.1, (hc4 x).2.2.2.2⟩
  -- Step 2: Prime-index Sylow obstruction
  have hprime_obs : ∀ p : ℕ, p.Prime → P.index = p →
      ∃ r : ℕ, 1 ≤ r ∧ 2 ^ r ∣ p.factorial ∧ 2 ^ r % p = 1 :=
    fun p hp hidx => prime_index_sylow_obstruction hgen hnotNorm hsep hp (hidx ▸ hodd) hidx
  -- Step 3: Eliminate P.index ≤ 9 (combinatorial C_4/C_8) and P.index ∈ {11, 13} (Sylow)
  by_cases hle9 : P.index ≤ 9
  · have hcardX : Fintype.card (A ⧸ (P : Subgroup A)) = P.index := by
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    rcases cycle4_or_cycle8_of_card_le_nine hsep (hcardX ▸ h7) (hcardX ▸ hle9) with h4 | h8
    · exact ⟨2, by omega, h4⟩
    · exact ⟨3, by omega, h8⟩
  have h15 : 15 ≤ P.index := by
    by_contra hlt15
    obtain ⟨m, hm⟩ := hodd
    have hcases : P.index = 11 ∨ P.index = 13 := by omega
    rcases hcases with h11 | h13
    · exact no_sylow_obstruction_11 (hprime_obs 11 (by decide) h11)
    · exact no_sylow_obstruction_13 (hprime_obs 13 (by decide) h13)
  -- Step 4: Non-commutativity of a, b (from hdef and h7)
  have hnc : a * b ≠ b * a := by
    intro hcomm
    have hempty : {x : A ⧸ (P : Subgroup A) | a • b • x ≠ b • a • x} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [← mul_smul, ← mul_smul, hcomm]
    rw [hempty, Set.ncard_empty] at hdef
    omega
  -- Step 5: Eliminate odd-order abelian normal subgroup N with disjoint-coset generator
  by_cases hN_ex : ∃ N : Subgroup A, N.Normal ∧ Odd (Nat.card N) ∧
      (∀ u ∈ N, ∀ v ∈ N, u * v = v * u) ∧
      ((a ∈ N ∧ b ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
       (b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
       (a⁻¹ * b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A)))
  · obtain ⟨N, hN_norm, hN_odd, hN_ab, hmem⟩ := hN_ex
    exact cycle_of_odd_abelian_normal hgen hodd hsep hnc hN_norm hN_odd hN_ab hmem
  have hN_none : ∀ N : Subgroup A, N.Normal → Odd (Nat.card N) →
      (∀ u ∈ N, ∀ v ∈ N, u * v = v * u) →
      ¬ ((a ∈ N ∧ b ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
         (b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A)) ∨
         (a⁻¹ * b ∈ N ∧ a ∉ (N ⊔ (P : Subgroup A) : Subgroup A))) :=
    fun N h1 h2 h3 h4 => hN_ex ⟨N, h1, h2, h3, h4⟩
  -- Step 6: Split into solvable (H1) and non-solvable (H2)
  by_cases hsolv : Group.IsSolvable A
  · exact h1 A P a b hsolv hgen hnotNorm hsylow3 hodd h15 hlt hprime_obs hsep_strong hz hdef hN_none
  · exact h2 A P a b hsolv hgen hnotNorm hsylow3 hodd h15 hlt hprime_obs hsep_strong hz hdef hN_none

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
