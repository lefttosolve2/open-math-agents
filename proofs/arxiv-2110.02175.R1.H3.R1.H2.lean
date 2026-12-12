import OMAReductions.R_arxiv_2110_02175_R1_H3_R1
import Mathlib

-- Step arxiv-2110.02175.R1.H3.R1.H2: hypothesis H2 of reduction arxiv-2110.02175.R1.H3.R1
-- Credit: @walterreade

namespace Arxiv211002175H2

open scoped BigOperators Classical
open OMA.S_arxiv_2110_02175

/-! ## Section 1: Polymorphic Perfect Matchings, Single-Cycle Graph, and Factorization -/

/-- A fixed-point-free involution on an arbitrary finite type `α`. -/
def IsPM {α : Type} (σ : Equiv.Perm α) : Prop :=
  σ * σ = 1 ∧ ∀ x : α, σ x ≠ x

/-- The finset of all perfect matchings on `α`. -/
noncomputable def M (α : Type) [Fintype α] [DecidableEq α] : Finset (Equiv.Perm α) :=
  Finset.univ.filter (fun σ : Equiv.Perm α => IsPM σ)

lemma mem_M_iff {α : Type} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α} :
    σ ∈ M α ↔ IsPM σ := by
  simp [M]

lemma pm_invol {α : Type} {σ : Equiv.Perm α} (hσ : IsPM σ) (x : α) : σ (σ x) = x := by
  have hx := Equiv.Perm.ext_iff.mp hσ.1 x
  simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hx

lemma pm_inv {α : Type} {σ : Equiv.Perm α} (hσ : IsPM σ) : σ⁻¹ = σ := by
  ext x
  have h1 := pm_invol hσ (σ⁻¹ x)
  simpa using h1.symm

lemma pm_ne {α : Type} {σ : Equiv.Perm α} (hσ : IsPM σ) (x : α) : σ x ≠ x :=
  hσ.2 x

lemma pm_eq_iff {α : Type} {σ : Equiv.Perm α} (hσ : IsPM σ) {x y : α} :
    σ x = y ↔ σ y = x := by
  constructor
  · intro h; rw [← h, pm_invol hσ]
  · intro h; rw [← h, pm_invol hσ]

lemma pm_conj {α : Type} {σ : Equiv.Perm α} (hσ : IsPM σ) (g : Equiv.Perm α) :
    IsPM (g * σ * g⁻¹) := by
  constructor
  · calc
      (g * σ * g⁻¹) * (g * σ * g⁻¹) = g * (σ * (g⁻¹ * g) * σ) * g⁻¹ := by group
      _ = g * (σ * σ) * g⁻¹ := by simp
      _ = 1 := by simp [hσ.1]
  · intro x hx
    have h1 : σ (g⁻¹ x) = g⁻¹ x := by
      have := congrArg (fun y => g⁻¹ y) hx
      simpa [Equiv.Perm.mul_apply] using this
    exact hσ.2 (g⁻¹ x) h1

lemma pm_conj_swap {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ) (a b : α) :
    IsPM (Equiv.swap a b * σ * Equiv.swap a b) := by
  have h := pm_conj hσ (Equiv.swap a b)
  have hinv : (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.symm_swap a b
  rwa [hinv] at h

/-- The complement subtype `α \ {a, b}`. -/
abbrev Sub2 (α : Type) (a b : α) := {x : α // x ≠ a ∧ x ≠ b}

lemma card_sub2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * (k + 1)) {a b : α} (hab : a ≠ b) :
    Fintype.card (Sub2 α a b) = 2 * k := by
  have hsub : (Finset.univ.filter (fun x : α => x ≠ a ∧ x ≠ b)) =
      (Finset.univ.erase a).erase b := by
    ext x
    simp [and_comm]
  rw [Fintype.card_subtype, hsub,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  omega

/-- Extend a permutation on `Sub2 α a b` to `α` by swapping `a` and `b`. -/
def extend2 {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (ρ : Equiv.Perm (Sub2 α a b)) : Equiv.Perm α where
  toFun x :=
    if hxa : x = a then b
    else if hxb : x = b then a
    else (ρ ⟨x, hxa, hxb⟩).1
  invFun x :=
    if hxa : x = a then b
    else if hxb : x = b then a
    else (ρ⁻¹ ⟨x, hxa, hxb⟩).1
  left_inv x := by
    by_cases hxa : x = a
    · subst hxa; simp [hab.symm]
    · by_cases hxb : x = b
      · subst hxb; simp
      · have hmem := (ρ ⟨x, hxa, hxb⟩).2
        simp [hxa, hxb, hmem.1, hmem.2]
  right_inv x := by
    by_cases hxa : x = a
    · subst hxa; simp [hab.symm]
    · by_cases hxb : x = b
      · subst hxb; simp
      · have hmem := (ρ⁻¹ ⟨x, hxa, hxb⟩).2
        simp only [hxa, hxb, ↓reduceDIte, Equiv.Perm.inv_def] at hmem ⊢
        rw [dif_neg hmem.1, dif_neg hmem.2]
        simp [Equiv.apply_symm_apply]

@[simp] lemma extend2_apply_left {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (ρ : Equiv.Perm (Sub2 α a b)) : extend2 hab ρ a = b := by
  simp [extend2]

@[simp] lemma extend2_apply_right {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (ρ : Equiv.Perm (Sub2 α a b)) : extend2 hab ρ b = a := by
  simp [extend2, hab.symm]

@[simp] lemma extend2_apply_sub {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (ρ : Equiv.Perm (Sub2 α a b)) (u : Sub2 α a b) : extend2 hab ρ u.1 = (ρ u).1 := by
  simp [extend2, u.2.1, u.2.2]

lemma isPM_extend2_iff {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (ρ : Equiv.Perm (Sub2 α a b)) : IsPM (extend2 hab ρ) ↔ IsPM ρ := by
  constructor
  · intro h
    constructor
    · ext u
      have := pm_invol h u.1
      simpa [Equiv.Perm.mul_apply, extend2_apply_sub] using this
    · intro u hu
      have := h.2 u.1
      rw [extend2_apply_sub] at this
      exact this (congrArg Subtype.val hu)
  · intro h
    constructor
    · ext x
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hxa : x = a
      · subst hxa; simp
      · by_cases hxb : x = b
        · subst hxb; simp
        · let u : Sub2 α a b := ⟨x, hxa, hxb⟩
          change extend2 hab ρ (extend2 hab ρ u.1) = u.1
          rw [extend2_apply_sub, extend2_apply_sub, pm_invol h u]
    · intro x
      by_cases hxa : x = a
      · subst hxa; simpa using hab.symm
      · by_cases hxb : x = b
        · subst hxb; simpa using hab
        · let u : Sub2 α a b := ⟨x, hxa, hxb⟩
          change extend2 hab ρ u.1 ≠ u.1
          rw [extend2_apply_sub]
          intro heq
          exact h.2 u (Subtype.ext heq)

/-- Restrict a matching `σ` with `σ a = b` to `Sub2 α a b`. -/
def restrict2 {α : Type} {a b : α} (σ : Equiv.Perm α) (hσ : IsPM σ) (hσa : σ a = b) :
    Equiv.Perm (Sub2 α a b) where
  toFun u := ⟨σ u.1, by
    refine ⟨?_, ?_⟩
    · intro h
      have h1 : σ a = u.1 := (pm_eq_iff hσ).mp h
      exact u.2.2 (h1.symm.trans hσa)
    · intro h
      have h1 : σ b = u.1 := (pm_eq_iff hσ).mp h
      have hσb : σ b = a := (pm_eq_iff hσ).mp hσa
      exact u.2.1 (h1.symm.trans hσb)⟩
  invFun u := ⟨σ u.1, by
    refine ⟨?_, ?_⟩
    · intro h
      have h1 : σ a = u.1 := (pm_eq_iff hσ).mp h
      exact u.2.2 (h1.symm.trans hσa)
    · intro h
      have h1 : σ b = u.1 := (pm_eq_iff hσ).mp h
      have hσb : σ b = a := (pm_eq_iff hσ).mp hσa
      exact u.2.1 (h1.symm.trans hσb)⟩
  left_inv u := Subtype.ext (pm_invol hσ u.1)
  right_inv u := Subtype.ext (pm_invol hσ u.1)

@[simp] lemma restrict2_apply {α : Type} {a b : α} (σ : Equiv.Perm α) (hσ : IsPM σ)
    (hσa : σ a = b) (u : Sub2 α a b) : (restrict2 σ hσ hσa u).1 = σ u.1 := rfl

lemma isPM_restrict2 {α : Type} {a b : α} (σ : Equiv.Perm α) (hσ : IsPM σ)
    (hσa : σ a = b) : IsPM (restrict2 σ hσ hσa) := by
  constructor
  · ext u; exact pm_invol hσ u.1
  · intro u hu; exact hσ.2 u.1 (congrArg Subtype.val hu)

lemma extend2_restrict2 {α : Type} [DecidableEq α] {a b : α} (σ : Equiv.Perm α)
    (hσ : IsPM σ) (hσa : σ a = b) (hab : a ≠ b) :
    extend2 hab (restrict2 σ hσ hσa) = σ := by
  ext x
  by_cases hxa : x = a
  · subst hxa; simp [hσa]
  · by_cases hxb : x = b
    · subst hxb; simp [(pm_eq_iff hσ).mp hσa]
    · let u : Sub2 α a b := ⟨x, hxa, hxb⟩
      change extend2 hab (restrict2 σ hσ hσa) u.1 = σ u.1
      simp

lemma restrict2_extend2 {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (ρ : Equiv.Perm (Sub2 α a b)) (hρ : IsPM ρ) :
    restrict2 (extend2 hab ρ) ((isPM_extend2_iff hab ρ).mpr hρ) (extend2_apply_left hab ρ) = ρ := by
  ext u
  simp

lemma sum_fiber_eq_sum_sub2 {α : Type} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b)
    (f : Equiv.Perm α → ℝ) :
    ∑ σ ∈ (M α).filter (fun σ => σ a = b), f σ =
      ∑ ρ ∈ M (Sub2 α a b), f (extend2 hab ρ) := by
  symm
  refine Finset.sum_nbij (extend2 hab) ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [Finset.mem_filter, mem_M_iff]
    exact ⟨(isPM_extend2_iff hab ρ).mpr (mem_M_iff.mp hρ), extend2_apply_left hab ρ⟩
  · intro ρ₁ _ ρ₂ _ heq
    ext u
    have := congrArg (fun π : Equiv.Perm α => π u.1) heq
    simpa [extend2_apply_sub] using this
  · intro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter, mem_M_iff] at hσ
    refine ⟨restrict2 σ hσ.1 hσ.2, ?_, extend2_restrict2 σ hσ.1 hσ.2 hab⟩
    exact Finset.mem_coe.mpr (mem_M_iff.mpr (isPM_restrict2 σ hσ.1 hσ.2))
  · intro _ _; rfl

/-- Reachability in the union graph of `σ` and `τ`. -/
def Reach {α : Type} (σ τ : Equiv.Perm α) : α → α → Prop :=
  Relation.ReflTransGen (fun u v => σ u = v ∨ τ u = v)

lemma reach_refl {α : Type} (σ τ : Equiv.Perm α) (x : α) : Reach σ τ x x :=
  Relation.ReflTransGen.refl

lemma reach_step_left {α : Type} (σ τ : Equiv.Perm α) (x : α) : Reach σ τ x (σ x) :=
  Relation.ReflTransGen.single (Or.inl rfl)

lemma reach_step_right {α : Type} (σ τ : Equiv.Perm α) (x : α) : Reach σ τ x (τ x) :=
  Relation.ReflTransGen.single (Or.inr rfl)

lemma reach_trans {α : Type} {σ τ : Equiv.Perm α} {x y z : α}
    (h1 : Reach σ τ x y) (h2 : Reach σ τ y z) : Reach σ τ x z :=
  Relation.ReflTransGen.trans h1 h2

lemma reach_symm {α : Type} {σ τ : Equiv.Perm α} (hσ : IsPM σ) (hτ : IsPM τ)
    {x y : α} (h : Reach σ τ x y) : Reach σ τ y x := by
  induction h with
  | refl => exact reach_refl _ _ _
  | tail _ hstep ih =>
    refine reach_trans ?_ ih
    rcases hstep with rfl | rfl
    · simpa [pm_invol hσ] using reach_step_left σ τ (σ _)
    · simpa [pm_invol hτ] using reach_step_right σ τ (τ _)

lemma reach_comm {α : Type} {σ τ : Equiv.Perm α} {x y : α}
    (h : Reach σ τ x y) : Reach τ σ x y := by
  induction h with
  | refl => exact reach_refl _ _ _
  | tail _ hstep ih =>
    refine reach_trans ih ?_
    rcases hstep with rfl | rfl
    · exact reach_step_right _ _ _
    · exact reach_step_left _ _ _

lemma reach_mem_invariant {α : Type} {σ τ : Equiv.Perm α} {S : Finset α}
    (hSσ : ∀ x ∈ S, σ x ∈ S) (hSτ : ∀ x ∈ S, τ x ∈ S)
    {x y : α} (hxy : Reach σ τ x y) (hx : x ∈ S) : y ∈ S := by
  induction hxy with
  | refl => exact hx
  | tail _ hstep ih =>
    rcases hstep with rfl | rfl
    · exact hSσ _ ih
    · exact hSτ _ ih

/-- The union graph of `σ` and `τ` is a single cycle (i.e. connected). -/
def IsSingleCycle {α : Type} (σ τ : Equiv.Perm α) : Prop :=
  ∀ x y : α, Reach σ τ x y

lemma isSingleCycle_comm {α : Type} {σ τ : Equiv.Perm α} :
    IsSingleCycle σ τ ↔ IsSingleCycle τ σ :=
  ⟨fun h x y => reach_comm (h x y), fun h x y => reach_comm (h x y)⟩

lemma not_isSingleCycle_of_invariant {α : Type} [Fintype α] {σ τ : Equiv.Perm α}
    {S : Finset α} (hSpos : 0 < S.card) (hSlt : S.card < Fintype.card α)
    (hSσ : ∀ x ∈ S, σ x ∈ S) (hSτ : ∀ x ∈ S, τ x ∈ S) :
    ¬ IsSingleCycle σ τ := by
  intro hsc
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hSpos
  have hall : S = Finset.univ := by
    ext y
    simp only [Finset.mem_univ, iff_true]
    exact reach_mem_invariant hSσ hSτ (hsc x y) hx
  rw [hall, Finset.card_univ] at hSlt
  exact lt_irrefl _ hSlt

lemma not_isSingleCycle_of_common_edge {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k)
    {σ τ : Equiv.Perm α} (hσ : IsPM σ) (hτ : IsPM τ) {v : α} (hv : σ v = τ v) :
    ¬ IsSingleCycle σ τ := by
  let S : Finset α := {v, σ v}
  have hne : v ≠ σ v := (hσ.2 v).symm
  have hScard : S.card = 2 := Finset.card_pair hne
  refine not_isSingleCycle_of_invariant (S := S) (by omega) (by omega) ?_ ?_
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (pm_invol hσ v)
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr hv.symm
    · exact Or.inl (by rw [hv, pm_invol hτ v])

/-- Swap step at vertex `v` sending `σ v` to `b`: conjugates `σ` by `swap (σ v) b`. -/
def swapStep {α : Type} [DecidableEq α] (σ : Equiv.Perm α) (v b : α) : Equiv.Perm α :=
  Equiv.swap (σ v) b * σ * Equiv.swap (σ v) b

lemma isPM_swapStep {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ) (v b : α) :
    IsPM (swapStep σ v b) :=
  pm_conj_swap hσ (σ v) b

lemma swapStep_apply_self {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v b : α} (hbv : b ≠ v) : swapStep σ v b v = b := by
  have hva : v ≠ σ v := (hσ.2 v).symm
  simp only [swapStep, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hva hbv.symm, Equiv.swap_apply_left]

lemma swapStep_apply_target {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v b : α} (hbv : b ≠ v) : swapStep σ v b b = v :=
  (pm_eq_iff (isPM_swapStep hσ v b)).mp (swapStep_apply_self hσ hbv)

lemma swapStep_apply_old {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v b : α} (hbv : b ≠ v) : swapStep σ v b (σ v) = σ b := by
  have h1 : σ b ≠ σ v := fun h => hbv (σ.injective h)
  have h2 : σ b ≠ b := hσ.2 b
  simp only [swapStep, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

lemma swapStep_apply_partner {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v b : α} (hbv : b ≠ v) : swapStep σ v b (σ b) = σ v :=
  (pm_eq_iff (isPM_swapStep hσ v b)).mp (swapStep_apply_old hσ hbv)

lemma swapStep_apply_other {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v b x : α} (hxv : x ≠ v) (hxa : x ≠ σ v) (hxb : x ≠ b) (hxc : x ≠ σ b) :
    swapStep σ v b x = σ x := by
  have h1 : σ x ≠ σ v := fun h => hxv (σ.injective h)
  have h2 : σ x ≠ b := fun h => hxc ((pm_eq_iff hσ).mp h).symm
  simp only [swapStep, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma swapStep_invol {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v b : α} (hbv : b ≠ v) : swapStep (swapStep σ v b) v (σ v) = σ := by
  rw [swapStep, swapStep_apply_self hσ hbv, Equiv.swap_comm]
  simp only [swapStep]
  ext x
  simp [Equiv.Perm.mul_apply]

lemma swapStep_swapStep_partner {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v b : α} (hbv : b ≠ v) (hba : b ≠ σ v) :
    swapStep (swapStep σ v b) v (σ b) = swapStep σ v (σ b) := by
  have hcv : σ b ≠ v := fun h => hba ((pm_eq_iff hσ).mp h).symm
  have hca : σ b ≠ σ v := fun h => hbv (σ.injective h)
  have hcb : σ b ≠ b := hσ.2 b
  let η := swapStep σ v b
  have hη : IsPM η := isPM_swapStep hσ v b
  have hηv : η v = b := swapStep_apply_self hσ hbv
  have hηa : η (σ v) = σ b := swapStep_apply_old hσ hbv
  have hηc : η (σ b) = σ v := swapStep_apply_partner hσ hbv
  ext x
  by_cases hxv : x = v
  · rw [hxv, swapStep_apply_self hη hcv, swapStep_apply_self hσ hcv]
  · by_cases hxc : x = σ b
    · rw [hxc, swapStep_apply_target hη hcv, swapStep_apply_target hσ hcv]
    · by_cases hxa : x = σ v
      · rw [hxa]
        have h1 : swapStep η v (σ b) (σ v) = b := by
          have := swapStep_apply_partner hη hcv
          rwa [hηc, hηv] at this
        rw [h1, swapStep_apply_old hσ hcv, pm_invol hσ]
      · by_cases hxb : x = b
        · rw [hxb]
          have h1 : swapStep η v (σ b) b = σ v := by
            have := swapStep_apply_old hη hcv
            rwa [hηv, hηc] at this
          have h2 : swapStep σ v (σ b) b = σ v := by
            have := swapStep_apply_partner hσ hcv
            rwa [pm_invol hσ] at this
          rw [h1, h2]
        · have hx_b_old : x ≠ η v := by rw [hηv]; exact hxb
          have hx_c_part : x ≠ η (σ b) := by rw [hηc]; exact hxa
          rw [swapStep_apply_other hη hxv hx_b_old hxc hx_c_part,
            swapStep_apply_other hσ hxv hxa hxb hxc,
            swapStep_apply_other hσ hxv hxa hxc (by rw [pm_invol hσ]; exact hxb)]

/-- Core contraction lemma: when `σ v ≠ τ v`, `IsSingleCycle σ τ` holds iff the restricted
matchings `(swapStep σ v (τ v))|_{α \ {v, τ v}}` and `τ|_{α \ {v, τ v}}` form a single cycle. -/
lemma isSingleCycle_iff_restrict_swapStep {α : Type} [DecidableEq α]
    {σ τ : Equiv.Perm α} (hσ : IsPM σ) (hτ : IsPM τ) {v : α} (hne : σ v ≠ τ v) :
    IsSingleCycle σ τ ↔
      IsSingleCycle
        (restrict2 (swapStep σ v (τ v)) (isPM_swapStep hσ v (τ v))
          (swapStep_apply_self hσ (hτ.2 v)))
        (restrict2 τ hτ rfl) := by
  set a := σ v
  set b := τ v
  have hbv : b ≠ v := hτ.2 v
  have hav : a ≠ v := hσ.2 v
  have hba : b ≠ a := hne.symm
  have hcv : σ b ≠ v := fun h => hba ((pm_eq_iff hσ).mp h).symm
  have hcb : σ b ≠ b := hσ.2 b
  have hca : σ b ≠ a := fun h => hbv (σ.injective h)
  let ρ := swapStep σ v b
  have hρ : IsPM ρ := isPM_swapStep hσ v b
  have hρv : ρ v = b := swapStep_apply_self hσ hbv
  let ρ' : Equiv.Perm (Sub2 α v b) := restrict2 ρ hρ hρv
  let τ' : Equiv.Perm (Sub2 α v b) := restrict2 τ hτ (rfl : τ v = b)
  let aSub : Sub2 α v b := ⟨a, hav, hne⟩
  constructor
  · intro hsc x y
    let proj : α → Sub2 α v b := fun z =>
      if hz : z ≠ v ∧ z ≠ b then ⟨z, hz⟩ else aSub
    have hproj_sub : ∀ u : Sub2 α v b, proj u.1 = u := fun u => by
      simp [proj, u.2.1, u.2.2]
    have hstep : ∀ u w : α, (σ u = w ∨ τ u = w) → Reach ρ' τ' (proj u) (proj w) := by
      intro u w huw
      rcases huw with rfl | rfl
      · by_cases huv : u = v
        · rw [huv]
          have hp1 : proj v = aSub := by simp [proj]
          have hp2 : proj (σ v) = aSub := by simp [proj, hav, hne, aSub, a]
          rw [hp1, hp2]; exact reach_refl _ _ _
        · by_cases hua : u = a
          · rw [hua]
            have hp1 : proj a = aSub := by simp [proj, hav, hne, aSub]
            have hp2 : proj (σ a) = aSub := by simp [proj, a, pm_invol hσ v]
            rw [hp1, hp2]; exact reach_refl _ _ _
          · by_cases hub : u = b
            · rw [hub]
              have hp1 : proj b = aSub := by simp [proj]
              have hp2 : proj (σ b) = ⟨σ b, hcv, hcb⟩ := by simp [proj, hcv, hcb]
              rw [hp1, hp2]
              have hρa : ρ' aSub = ⟨σ b, hcv, hcb⟩ := by
                ext; exact swapStep_apply_old hσ hbv
              rw [← hρa]
              exact reach_step_left ρ' τ' aSub
            · by_cases huc : u = σ b
              · rw [huc]
                have hp1 : proj (σ b) = ⟨σ b, hcv, hcb⟩ := by simp [proj, hcv, hcb]
                have hp2 : proj (σ (σ b)) = aSub := by simp [proj, pm_invol hσ]
                rw [hp1, hp2]
                have hρc : ρ' ⟨σ b, hcv, hcb⟩ = aSub := by
                  ext; exact swapStep_apply_partner hσ hbv
                rw [← hρc]
                exact reach_step_left ρ' τ' _
              · have hσu_ne_v : σ u ≠ v := fun h => hua ((pm_eq_iff hσ).mp h).symm
                have hσu_ne_b : σ u ≠ b := fun h => huc ((pm_eq_iff hσ).mp h).symm
                have hp1 : proj u = ⟨u, huv, hub⟩ := by simp [proj, huv, hub]
                have hp2 : proj (σ u) = ⟨σ u, hσu_ne_v, hσu_ne_b⟩ := by
                  simp [proj, hσu_ne_v, hσu_ne_b]
                rw [hp1, hp2]
                have hρu : ρ' ⟨u, huv, hub⟩ = ⟨σ u, hσu_ne_v, hσu_ne_b⟩ := by
                  ext; exact swapStep_apply_other hσ huv hua hub huc
                rw [← hρu]
                exact reach_step_left ρ' τ' _
      · by_cases huv : u = v
        · rw [huv]
          have hp1 : proj v = aSub := by simp [proj]
          have hp2 : proj (τ v) = aSub := by simp [proj, b]
          rw [hp1, hp2]; exact reach_refl _ _ _
        · by_cases hub : u = b
          · rw [hub]
            have hp1 : proj b = aSub := by simp [proj]
            have hp2 : proj (τ b) = aSub := by simp [proj, b, pm_invol hτ v]
            rw [hp1, hp2]; exact reach_refl _ _ _
          · have hτu_ne_v : τ u ≠ v := fun h => hub ((pm_eq_iff hτ).mp h).symm
            have hτu_ne_b : τ u ≠ b := fun h => huv (τ.injective h)
            have hp1 : proj u = ⟨u, huv, hub⟩ := by simp [proj, huv, hub]
            have hp2 : proj (τ u) = ⟨τ u, hτu_ne_v, hτu_ne_b⟩ := by
              simp [proj, hτu_ne_v, hτu_ne_b]
            rw [hp1, hp2]
            have hτu : τ' ⟨u, huv, hub⟩ = ⟨τ u, hτu_ne_v, hτu_ne_b⟩ := by ext; rfl
            rw [← hτu]
            exact reach_step_right ρ' τ' _
    have hlift : ∀ u w : α, Reach σ τ u w → Reach ρ' τ' (proj u) (proj w) := by
      intro u w h
      induction h with
      | refl => exact reach_refl _ _ _
      | tail _ hs ih => exact reach_trans ih (hstep _ _ hs)
    simpa [hproj_sub] using hlift x.1 y.1 (hsc x.1 y.1)
  · intro hsc
    have hlift : ∀ u w : Sub2 α v b, Reach ρ' τ' u w → Reach σ τ u.1 w.1 := by
      intro u w h
      induction h with
      | refl => exact reach_refl _ _ _
      | @tail z w' _ hs ih =>
        refine reach_trans ih ?_
        rcases hs with rfl | rfl
        · change Reach σ τ z.1 (ρ z.1)
          by_cases hza : z.1 = a
          · rw [hza, show ρ a = σ b from swapStep_apply_old hσ hbv]
            have h1 : Reach σ τ a v := by
              simpa [a, pm_invol hσ v] using reach_step_left σ τ a
            have h2 : Reach σ τ v b := reach_step_right σ τ v
            have h3 : Reach σ τ b (σ b) := reach_step_left σ τ b
            exact reach_trans (reach_trans h1 h2) h3
          · by_cases hzc : z.1 = σ b
            · rw [hzc, show ρ (σ b) = a from swapStep_apply_partner hσ hbv]
              have h1 : Reach σ τ (σ b) b := by
                simpa [pm_invol hσ b] using reach_step_left σ τ (σ b)
              have h2 : Reach σ τ b v := by
                simpa [b, pm_invol hτ v] using reach_step_right σ τ b
              have h3 : Reach σ τ v a := reach_step_left σ τ v
              exact reach_trans (reach_trans h1 h2) h3
            · rw [show ρ z.1 = σ z.1 from swapStep_apply_other hσ z.2.1 hza z.2.2 hzc]
              exact reach_step_left σ τ z.1
        · exact reach_step_right σ τ _
    have hto_a : ∀ z : α, Reach σ τ z a := by
      intro z
      by_cases hzv : z = v
      · rw [hzv]; exact reach_step_left σ τ v
      · by_cases hzb : z = b
        · rw [hzb]
          have h1 : Reach σ τ b v := by
            simpa [b, pm_invol hτ v] using reach_step_right σ τ b
          exact reach_trans h1 (reach_step_left σ τ v)
        · exact hlift ⟨z, hzv, hzb⟩ aSub (hsc ⟨z, hzv, hzb⟩ aSub)
    intro x y
    exact reach_trans (hto_a x) (reach_symm hσ hτ (hto_a y))

/-! ## Core Kernel Operators -/

/-- Full single-cycle adjacency kernel `A_(k)`. -/
noncomputable def A_full {α : Type} (σ τ : Equiv.Perm α) : ℝ :=
  if IsSingleCycle σ τ then 1 else 0

/-- Vertex-local single-cycle kernel `A_{k-1}^(v)`. -/
noncomputable def A_sub {α : Type} (v : α) (σ τ : Equiv.Perm α) : ℝ :=
  if h : IsPM σ ∧ IsPM τ ∧ σ v = τ v then
    if IsSingleCycle (restrict2 σ h.1 rfl) (restrict2 τ h.2.1 h.2.2.symm) then 1 else 0
  else 0

/-- One-fixed-edge single-cycle kernel `A_(k-1,1) = (1/2) * ∑_v A_{k-1}^(v)`. -/
noncomputable def A_k1 {α : Type} [Fintype α] (σ τ : Equiv.Perm α) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : α, A_sub v σ τ

/-- Vertex-local 4-cycle swap kernel `T_v`. -/
noncomputable def T_v {α : Type} [DecidableEq α] (v : α) (σ τ : Equiv.Perm α) : ℝ :=
  if σ v ≠ τ v ∧ τ = swapStep σ v (τ v) then 1 else 0

/-- The Hoffman kernel `W_k = A_(k) + (2(k-3)/k) A_(k-1,1)`. -/
noncomputable def W_ker {α : Type} [Fintype α] (k : ℕ) (σ τ : Equiv.Perm α) : ℝ :=
  A_full σ τ + (2 * ((k : ℝ) - 3) / (k : ℝ)) * A_k1 σ τ

lemma A_full_symm {α : Type} (σ τ : Equiv.Perm α) : A_full σ τ = A_full τ σ := by
  simp only [A_full, isSingleCycle_comm]

lemma isSingleCycle_restrict2_eq {α : Type} {v b₁ b₂ : α} {σ τ : Equiv.Perm α}
    (hσ : IsPM σ) (hτ : IsPM τ) (h1 : σ v = b₁) (h2 : τ v = b₁)
    (h1' : σ v = b₂) (h2' : τ v = b₂) :
    IsSingleCycle (restrict2 σ hσ h1) (restrict2 τ hτ h2) ↔
      IsSingleCycle (restrict2 σ hσ h1') (restrict2 τ hτ h2') := by
  have hb : b₁ = b₂ := h1.symm.trans h1'
  subst hb
  rfl

lemma A_sub_symm {α : Type} (v : α) (σ τ : Equiv.Perm α) : A_sub v σ τ = A_sub v τ σ := by
  unfold A_sub
  by_cases h : IsPM σ ∧ IsPM τ ∧ σ v = τ v
  · have h' : IsPM τ ∧ IsPM σ ∧ τ v = σ v := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [dif_pos h, dif_pos h']
    have hiff : IsSingleCycle (restrict2 σ h.1 rfl) (restrict2 τ h.2.1 h.2.2.symm) ↔
        IsSingleCycle (restrict2 τ h'.1 rfl) (restrict2 σ h'.2.1 h'.2.2.symm) := by
      rw [isSingleCycle_restrict2_eq h.1 h.2.1 rfl h.2.2.symm h.2.2 rfl, isSingleCycle_comm]
    simp [hiff]
  · have h' : ¬ (IsPM τ ∧ IsPM σ ∧ τ v = σ v) := fun hh => h ⟨hh.2.1, hh.1, hh.2.2.symm⟩
    rw [dif_neg h, dif_neg h']

lemma A_k1_symm {α : Type} [Fintype α] (σ τ : Equiv.Perm α) : A_k1 σ τ = A_k1 τ σ := by
  unfold A_k1
  congr 1
  exact Finset.sum_congr rfl fun v _ => A_sub_symm v σ τ

lemma W_ker_symm {α : Type} [Fintype α] (k : ℕ) (σ τ : Equiv.Perm α) :
    W_ker k σ τ = W_ker k τ σ := by
  simp only [W_ker, A_full_symm, A_k1_symm]

lemma T_v_symm {α : Type} [DecidableEq α] (v : α) {σ τ : Equiv.Perm α}
    (hσ : IsPM σ) (hτ : IsPM τ) : T_v v σ τ = T_v v τ σ := by
  unfold T_v
  have hiff : (σ v ≠ τ v ∧ τ = swapStep σ v (τ v)) ↔ (τ v ≠ σ v ∧ σ = swapStep τ v (σ v)) := by
    constructor
    · rintro ⟨hne, hτeq⟩
      refine ⟨hne.symm, ?_⟩
      have := swapStep_invol hσ (hτ.2 v)
      rw [← hτeq] at this
      exact this.symm
    · rintro ⟨hne, hσeq⟩
      refine ⟨hne.symm, ?_⟩
      have := swapStep_invol hτ (hσ.2 v)
      rw [← hσeq] at this
      exact this.symm
  simp [hiff]

lemma A_sub_extend2 {α : Type} [DecidableEq α] {v b : α} (hbv : v ≠ b)
    {ρ₁ ρ₂ : Equiv.Perm (Sub2 α v b)} (hρ₁ : IsPM ρ₁) (hρ₂ : IsPM ρ₂) :
    A_sub v (extend2 hbv ρ₁) (extend2 hbv ρ₂) = A_full ρ₁ ρ₂ := by
  have h1 : IsPM (extend2 hbv ρ₁) := (isPM_extend2_iff hbv ρ₁).mpr hρ₁
  have h2 : IsPM (extend2 hbv ρ₂) := (isPM_extend2_iff hbv ρ₂).mpr hρ₂
  have hv1 : extend2 hbv ρ₁ v = b := extend2_apply_left hbv ρ₁
  have hv2 : extend2 hbv ρ₂ v = b := extend2_apply_left hbv ρ₂
  unfold A_sub A_full
  rw [dif_pos ⟨h1, h2, hv1.trans hv2.symm⟩]
  have hiff :
      IsSingleCycle
        (restrict2 (extend2 hbv ρ₁) h1 rfl)
        (restrict2 (extend2 hbv ρ₂) h2 (hv1.trans hv2.symm).symm) ↔
      IsSingleCycle ρ₁ ρ₂ := by
    rw [isSingleCycle_restrict2_eq h1 h2 rfl (hv1.trans hv2.symm).symm hv1 hv2,
      restrict2_extend2 hbv ρ₁ hρ₁, restrict2_extend2 hbv ρ₂ hρ₂]
  simp [hiff]

/-- Exact factorization `A_(k) = T_v * A_{k-1}^(v)` for `k ≥ 2`. -/
lemma A_full_eq_T_v_mul_A_sub {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) (v : α)
    {σ τ : Equiv.Perm α} (hσ : σ ∈ M α) (hτ : τ ∈ M α) :
    A_full σ τ = ∑ η ∈ M α, T_v v σ η * A_sub v η τ := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hτPM : IsPM τ := mem_M_iff.mp hτ
  by_cases heq : σ v = τ v
  · have hL : A_full σ τ = 0 := by
      simp [A_full, not_isSingleCycle_of_common_edge hk hcard hσPM hτPM heq]
    rw [hL]
    symm
    refine Finset.sum_eq_zero fun η _ => ?_
    by_cases hη : η v = τ v
    · have : T_v v σ η = 0 := by simp [T_v, heq, hη]
      simp [this]
    · have : A_sub v η τ = 0 := by simp [A_sub, hη]
      simp [this]
  · let ρ := swapStep σ v (τ v)
    have hρM : ρ ∈ M α := mem_M_iff.mpr (isPM_swapStep hσPM v (τ v))
    have hρv : ρ v = τ v := swapStep_apply_self hσPM (hτPM.2 v)
    have hsum : ∑ η ∈ M α, T_v v σ η * A_sub v η τ = T_v v σ ρ * A_sub v ρ τ := by
      refine Finset.sum_eq_single ρ ?_ (fun h => (h hρM).elim)
      intro η _ hηρ
      by_cases hηv : η v = τ v
      · have : T_v v σ η = 0 := by
          simp only [T_v, hηv, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
          intro _; exact hηρ
        simp [this]
      · have : A_sub v η τ = 0 := by simp [A_sub, hηv]
        simp [this]
    rw [hsum]
    have hT : T_v v σ ρ = 1 := by simp [T_v, hρv, heq, ρ]
    rw [hT, one_mul]
    unfold A_full A_sub
    rw [dif_pos ⟨mem_M_iff.mp hρM, hτPM, hρv⟩]
    have hiff := isSingleCycle_iff_restrict_swapStep hσPM hτPM heq
    have hiff2 :
        IsSingleCycle (restrict2 ρ (mem_M_iff.mp hρM) rfl) (restrict2 τ hτPM hρv.symm) ↔
        IsSingleCycle (restrict2 ρ (mem_M_iff.mp hρM) hρv) (restrict2 τ hτPM rfl) :=
      isSingleCycle_restrict2_eq (mem_M_iff.mp hρM) hτPM rfl hρv.symm hρv rfl
    rw [hiff2, ← hiff]

/-- Exact factorization `A_(k) = A_{k-1}^(v) * T_v` for `k ≥ 2`. -/
lemma A_full_eq_A_sub_mul_T_v {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) (v : α)
    {σ τ : Equiv.Perm α} (hσ : σ ∈ M α) (hτ : τ ∈ M α) :
    A_full σ τ = ∑ η ∈ M α, A_sub v σ η * T_v v η τ := by
  rw [A_full_symm, A_full_eq_T_v_mul_A_sub hk hcard v hτ hσ]
  refine Finset.sum_congr rfl fun η hη => ?_
  rw [T_v_symm v (mem_M_iff.mp hτ) (mem_M_iff.mp hη), A_sub_symm v η σ, mul_comm]

/-- Action of `T_v` on any vector `u`. -/
lemma sum_T_v_mul {α : Type} [Fintype α] [DecidableEq α] (v : α)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) (u : Equiv.Perm α → ℝ) :
    ∑ τ ∈ M α, T_v v σ τ * u τ =
      ∑ b ∈ (Finset.univ.erase v).erase (σ v), u (swapStep σ v b) := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hL : ∑ τ ∈ M α, T_v v σ τ * u τ =
      ∑ τ ∈ (M α).filter (fun τ => σ v ≠ τ v ∧ τ = swapStep σ v (τ v)), u τ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => by simp [T_v]
  rw [hL]
  symm
  refine Finset.sum_nbij (fun b => swapStep σ v b) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
    rw [Finset.mem_filter, mem_M_iff]
    have hbv : swapStep σ v b v = b := swapStep_apply_self hσPM hb.2
    exact ⟨isPM_swapStep hσPM v b, by rw [hbv]; exact hb.1.symm, by rw [hbv]⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hb₁ hb₂
    have := congrArg (fun π : Equiv.Perm α => π v) heq
    rwa [swapStep_apply_self hσPM hb₁.2.1, swapStep_apply_self hσPM hb₂.2.1] at this
  · intro τ hτ
    rw [Finset.mem_coe, Finset.mem_filter, mem_M_iff] at hτ
    refine ⟨τ v, ?_, hτ.2.2.symm⟩
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase]
    exact ⟨hτ.2.1.symm, hτ.1.2 v, Finset.mem_univ _⟩
  · intro _ _; rfl

/-- Row sum of `T_v` is `2k - 2`. -/
lemma sum_T_v {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k) (hk : 1 ≤ k) (v : α)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    ∑ τ ∈ M α, T_v v σ τ = (2 * k - 2 : ℕ) := by
  have h1 := sum_T_v_mul v hσ (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
  rw [h1]
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hmem : σ v ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, hcard]
  have hnat : 2 * k - 1 - 1 = 2 * k - 2 := by omega
  rw [hnat]

/-- Row sum of `A_full` is `(2k - 2)!!` for `k ≥ 1`. -/
lemma sum_A_full :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (α : Type) [Fintype α] [DecidableEq α],
        Fintype.card α = 2 * k →
        ∀ σ ∈ M α, ∑ τ ∈ M α, A_full σ τ = (Nat.doubleFactorial (2 * k - 2) : ℝ)
  | 0, hk, _, _, _, _, _, _ => by omega
  | 1, _, α, _, _, hcard, σ, hσ => by
    have hMcard : (M α).card = 1 := by
      have h := OMA.R_arxiv_2110_02175_R1_H3_R1.card_fpf_inv 1 α hcard
      have hset : M α = Finset.univ.filter (fun σ : Equiv.Perm α => σ * σ = 1 ∧ ∀ x, σ x ≠ x) := by
        ext π; rw [mem_M_iff, Finset.mem_filter]; simp [IsPM]
      rw [hset, h]
      rfl
    have hMsing : M α = {σ} := Finset.card_eq_one.mp hMcard |>.elim fun τ hτ => by
      have : σ = τ := Finset.mem_singleton.mp (hτ ▸ hσ)
      rw [this, hτ]
    rw [hMsing, Finset.sum_singleton]
    have hsc : IsSingleCycle σ σ := by
      intro x y
      have hσPM : IsPM σ := mem_M_iff.mp hσ
      have hall : ({x, σ x} : Finset α) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair (hσPM.2 x).symm, hcard]
      have hy : y ∈ ({x, σ x} : Finset α) := hall ▸ Finset.mem_univ y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact reach_refl _ _ _
      · exact reach_step_left _ _ _
    simp [A_full, hsc]
  | k + 2, _, α, _, _, hcard, σ, hσ => by
    obtain ⟨v⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    calc
      ∑ τ ∈ M α, A_full σ τ
          = ∑ τ ∈ M α, ∑ η ∈ M α, T_v v σ η * A_sub v η τ :=
            Finset.sum_congr rfl fun τ hτ => A_full_eq_T_v_mul_A_sub (by omega) hcard v hσ hτ
      _ = ∑ η ∈ M α, T_v v σ η * ∑ τ ∈ M α, A_sub v η τ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun η _ => (Finset.mul_sum ..).symm
      _ = ∑ η ∈ M α, T_v v σ η * (Nat.doubleFactorial (2 * (k + 1) - 2) : ℝ) := by
            refine Finset.sum_congr rfl fun η hη => ?_
            congr 1
            have hηPM : IsPM η := mem_M_iff.mp hη
            set b := η v with hb
            have hvb : v ≠ b := (hηPM.2 v).symm
            have hfilt : ∑ τ ∈ M α, A_sub v η τ =
                ∑ τ ∈ (M α).filter (fun τ => τ v = b), A_sub v η τ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun τ _ => ?_
              by_cases h : τ v = b
              · simp [h]
              · have : A_sub v η τ = 0 := by simp [A_sub, hb.symm, Ne.symm h]
                simp [h, this]
            rw [hfilt, sum_fiber_eq_sum_sub2 hvb]
            have hηext : η = extend2 hvb (restrict2 η hηPM hb.symm) :=
              (extend2_restrict2 η hηPM hb.symm hvb).symm
            have hcongr : ∑ ρ ∈ M (Sub2 α v b), A_sub v η (extend2 hvb ρ) =
                ∑ ρ ∈ M (Sub2 α v b), A_full (restrict2 η hηPM hb.symm) ρ := by
              refine Finset.sum_congr rfl fun ρ hρ => ?_
              conv_lhs => rw [hηext]
              exact A_sub_extend2 hvb (isPM_restrict2 η hηPM hb.symm) (mem_M_iff.mp hρ)
            rw [hcongr]
            exact sum_A_full (k + 1) (by omega) (Sub2 α v b)
              (card_sub2 (k := k + 1) hcard hvb) _ (mem_M_iff.mpr (isPM_restrict2 η hηPM hb.symm))
      _ = (∑ η ∈ M α, T_v v σ η) * (Nat.doubleFactorial (2 * (k + 1) - 2) : ℝ) :=
            (Finset.sum_mul ..).symm
      _ = ((2 * (k + 2) - 2 : ℕ) : ℝ) * (Nat.doubleFactorial (2 * (k + 1) - 2) : ℝ) := by
            rw [sum_T_v hcard (by omega) v hσ]
      _ = (Nat.doubleFactorial (2 * (k + 2) - 2) : ℝ) := by
            have hnat : (2 * (k + 2) - 2) * Nat.doubleFactorial (2 * (k + 1) - 2) =
                Nat.doubleFactorial (2 * (k + 2) - 2) := by
              have h1 : 2 * (k + 2) - 2 = (2 * k) + 2 := by omega
              have h2 : 2 * (k + 1) - 2 = 2 * k := by omega
              rw [h1, h2, Nat.doubleFactorial_add_two]
            exact_mod_cast hnat

lemma sum_A_sub {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) (v : α)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    ∑ τ ∈ M α, A_sub v σ τ = (Nat.doubleFactorial (2 * k - 4) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  set b := σ v with hb
  have hvb : v ≠ b := (hσPM.2 v).symm
  have hfilt : ∑ τ ∈ M α, A_sub v σ τ =
      ∑ τ ∈ (M α).filter (fun τ => τ v = b), A_sub v σ τ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : τ v = b
    · simp [h]
    · have : A_sub v σ τ = 0 := by simp [A_sub, hb.symm, Ne.symm h]
      simp [h, this]
  rw [hfilt, sum_fiber_eq_sum_sub2 hvb]
  have hσext : σ = extend2 hvb (restrict2 σ hσPM hb.symm) :=
    (extend2_restrict2 σ hσPM hb.symm hvb).symm
  have hcongr : ∑ ρ ∈ M (Sub2 α v b), A_sub v σ (extend2 hvb ρ) =
      ∑ ρ ∈ M (Sub2 α v b), A_full (restrict2 σ hσPM hb.symm) ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    conv_lhs => rw [hσext]
    exact A_sub_extend2 hvb (isPM_restrict2 σ hσPM hb.symm) (mem_M_iff.mp hρ)
  rw [hcongr]
  have hres := sum_A_full m (by omega) (Sub2 α v b)
    (card_sub2 (k := m) hcard hvb) _ (mem_M_iff.mpr (isPM_restrict2 σ hσPM hb.symm))
  have hidx : 2 * m - 2 = 2 * (m + 1) - 4 := by omega
  rwa [hidx] at hres

lemma sum_A_k1 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    ∑ τ ∈ M α, A_k1 σ τ = (k : ℝ) * (Nat.doubleFactorial (2 * k - 4) : ℝ) := by
  unfold A_k1
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ v : α, ∑ τ ∈ M α, A_sub v σ τ = (Nat.doubleFactorial (2 * k - 4) : ℝ) :=
    fun v => sum_A_sub hk hcard v hσ
  simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

lemma sum_W_ker {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    ∑ τ ∈ M α, W_ker k σ τ = 4 * ((k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 4) : ℝ) := by
  unfold W_ker
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_A_full k (by omega) α hcard σ hσ,
    sum_A_k1 (by omega) hcard hσ]
  have hdf : (Nat.doubleFactorial (2 * k - 2) : ℝ) =
      (2 * (k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 4) : ℝ) := by
    have hnat : Nat.doubleFactorial (2 * k - 2) =
        (2 * k - 2) * Nat.doubleFactorial (2 * k - 4) := by
      have h1 : 2 * k - 2 = (2 * k - 4) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
    have hsub : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hnat, Nat.cast_mul, hsub]
  rw [hdf]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]
  ring

/-- Vanishing of `W_ker` on `SetwiseIntersecting 2 σ τ` for `k ≥ 4`. -/
lemma W_ker_eq_zero_of_setwise {k : ℕ} (hk : 4 ≤ k)
    {σ τ : Equiv.Perm (Fin (2 * k))} (hσ : σ ∈ M (Fin (2 * k))) (hτ : τ ∈ M (Fin (2 * k)))
    (hint : SetwiseIntersecting 2 σ τ) :
    W_ker k σ τ = 0 := by
  obtain ⟨S, hScard, hSσ, hSτ⟩ := hint
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hτPM : IsPM τ := mem_M_iff.mp hτ
  have hAfull : A_full σ τ = 0 := by
    simp only [A_full, ite_eq_right_iff, one_ne_zero, imp_false]
    exact not_isSingleCycle_of_invariant (by omega) (by rw [Fintype.card_fin]; omega) hSσ hSτ
  have hAsub : ∀ v : Fin (2 * k), A_sub v σ τ = 0 := by
    intro v
    unfold A_sub
    split_ifs with h hsc
    · exfalso
      have hvb : v ≠ σ v := (hσPM.2 v).symm
      let S' : Finset (Sub2 (Fin (2 * k)) v (σ v)) :=
        Finset.univ.filter (fun u => u.1 ∈ S)
      have hS'card : S'.card = 2 ∨ S'.card = 4 := by
        have hbij : S'.card = (S.filter (fun x => x ≠ v ∧ x ≠ σ v)).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact Finset.mem_filter.mpr ⟨hu, u.2⟩
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
          · intro x hx
            rw [Finset.mem_filter] at hx
            exact ⟨⟨x, hx.2⟩, by simp [S', hx.1], rfl⟩
        rw [hbij]
        have hfilt_eq : S.filter (fun x => x ≠ v ∧ x ≠ σ v) = (S.erase v).erase (σ v) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [hfilt_eq]
        by_cases hvS : v ∈ S
        · have hσvS : σ v ∈ S := hSσ v hvS
          have hσv_er : σ v ∈ S.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, hσvS⟩
          rw [Finset.card_erase_of_mem hσv_er, Finset.card_erase_of_mem hvS, hScard]
          left; omega
        · have hσvS : σ v ∉ S := fun hmem => hvS (by simpa [pm_invol hσPM v] using hSσ (σ v) hmem)
          rw [Finset.erase_eq_of_notMem (fun hm => hσvS (Finset.mem_of_mem_erase hm)),
            Finset.erase_eq_of_notMem hvS, hScard]
          right; omega
      have hcard_sub : Fintype.card (Sub2 (Fin (2 * k)) v (σ v)) = 2 * (k - 1) := by
        have hcard : Fintype.card (Fin (2 * k)) = 2 * ((k - 1) + 1) := by
          rw [Fintype.card_fin]; omega
        exact card_sub2 hcard hvb
      refine not_isSingleCycle_of_invariant (S := S') ?_ ?_ ?_ ?_ hsc
      · omega
      · omega
      · intro u hu
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hSσ u.1 hu
      · intro u hu
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hSτ u.1 hu
    · rfl
    · rfl
  simp [W_ker, A_k1, hAfull, hAsub]

/-! ## Section 2: Quadratic Forms, Triangle SOS, `Q_ker`, and Fiber-Sum Identities -/

/-- Inner product on `M α`. -/
noncomputable def innerM {α : Type} [Fintype α] [DecidableEq α]
    (u w : Equiv.Perm α → ℝ) : ℝ :=
  ∑ σ ∈ M α, u σ * w σ

/-- Squared Euclidean norm on `M α`. -/
noncomputable def normSqM {α : Type} [Fintype α] [DecidableEq α]
    (u : Equiv.Perm α → ℝ) : ℝ :=
  ∑ σ ∈ M α, (u σ) ^ 2

/-- Kernel application `(K u) σ = ∑ τ ∈ M α, K σ τ * u τ`. -/
noncomputable def applyK {α : Type} [Fintype α] [DecidableEq α]
    (K : Equiv.Perm α → Equiv.Perm α → ℝ) (u : Equiv.Perm α → ℝ) (σ : Equiv.Perm α) : ℝ :=
  ∑ τ ∈ M α, K σ τ * u τ

/-- Quadratic form `u^T K u` on `M α`. -/
noncomputable def quadM {α : Type} [Fintype α] [DecidableEq α]
    (K : Equiv.Perm α → Equiv.Perm α → ℝ) (u : Equiv.Perm α → ℝ) : ℝ :=
  ∑ σ ∈ M α, ∑ τ ∈ M α, u σ * K σ τ * u τ

/-- Sum of vertex-local swap operators `T_sum = ∑_v T_v` (`= 4 * A_{(2,1^{k-2})}`). -/
noncomputable def T_sum {α : Type} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) : ℝ :=
  ∑ v : α, T_v v σ τ

/-- Vertex-local 6-cycle triple-count kernel `B_v`. -/
noncomputable def B_v {α : Type} [Fintype α] [DecidableEq α] (v : α) (σ τ : Equiv.Perm α) : ℝ :=
  ∑ x ∈ (Finset.univ.erase v).erase (σ v),
    ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
      if τ = swapStep (swapStep σ v x) v y then (1 : ℝ) else 0

/-- Sum of `B_v` over all vertices (`= 6 * A_{(3,1^{k-3})}`). -/
noncomputable def B_sum {α : Type} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) : ℝ :=
  ∑ v : α, B_v v σ τ

/-- Squared swap-operator sum `Q_ker = ∑_v T_v^2`. -/
noncomputable def Q_ker {α : Type} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) : ℝ :=
  ∑ v : α, ∑ η ∈ M α, T_v v σ η * T_v v η τ

/-- Restriction of a vector `u` on `M α` to the fiber `σ a = b`, viewed on `M (Sub2 α a b)`. -/
def resVec {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b) (u : Equiv.Perm α → ℝ) :
    Equiv.Perm (Sub2 α a b) → ℝ :=
  fun ρ => u (extend2 hab ρ)

lemma quadM_eq_innerM_applyK {α : Type} [Fintype α] [DecidableEq α]
    (K : Equiv.Perm α → Equiv.Perm α → ℝ) (u : Equiv.Perm α → ℝ) :
    quadM K u = innerM u (applyK K u) := by
  unfold quadM innerM applyK
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => by ring

lemma quadM_Q_ker_eq_sum_normSqM {α : Type} [Fintype α] [DecidableEq α]
    (u : Equiv.Perm α → ℝ) :
    quadM Q_ker u = ∑ v : α, normSqM (applyK (T_v v) u) := by
  unfold quadM Q_ker normSqM applyK
  have h1 : ∀ v : α,
      ∑ η ∈ M α, (∑ σ ∈ M α, T_v v η σ * u σ) ^ 2 =
        ∑ σ ∈ M α, ∑ τ ∈ M α, u σ * (∑ η ∈ M α, T_v v σ η * T_v v η τ) * u τ := by
    intro v
    calc
      ∑ η ∈ M α, (∑ σ ∈ M α, T_v v η σ * u σ) ^ 2
          = ∑ η ∈ M α, ∑ σ ∈ M α, ∑ τ ∈ M α, (T_v v η σ * u σ) * (T_v v η τ * u τ) := by
            refine Finset.sum_congr rfl fun η _ => ?_
            rw [sq, Finset.sum_mul_sum]
      _ = ∑ σ ∈ M α, ∑ τ ∈ M α, ∑ η ∈ M α, u σ * (T_v v σ η * T_v v η τ) * u τ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ hσ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => ?_
            refine Finset.sum_congr rfl fun η hη => ?_
            rw [T_v_symm v (mem_M_iff.mp hη) (mem_M_iff.mp hσ)]
            ring
      _ = ∑ σ ∈ M α, ∑ τ ∈ M α, u σ * (∑ η ∈ M α, T_v v σ η * T_v v η τ) * u τ := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ σ ∈ M α, ∑ τ ∈ M α, u σ * (∑ v : α, ∑ η ∈ M α, T_v v σ η * T_v v η τ) * u τ
        = ∑ σ ∈ M α, ∑ τ ∈ M α, ∑ v : α, u σ * (∑ η ∈ M α, T_v v σ η * T_v v η τ) * u τ := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ v : α, ∑ σ ∈ M α, ∑ τ ∈ M α, u σ * (∑ η ∈ M α, T_v v σ η * T_v v η τ) * u τ := by
          trans (∑ σ ∈ M α, ∑ v : α, ∑ τ ∈ M α, u σ * (∑ η ∈ M α, T_v v σ η * T_v v η τ) * u τ)
          · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ v : α, ∑ η ∈ M α, (∑ σ ∈ M α, T_v v η σ * u σ) ^ 2 :=
          Finset.sum_congr rfl fun v _ => (h1 v).symm

/-- Involution `b ↦ σ b` on `(univ.erase v).erase (σ v)`. -/
lemma sum_partner_involution {α : Type} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (hσ : IsPM σ) (v : α) (f : α → ℝ) :
    ∑ b ∈ (Finset.univ.erase v).erase (σ v), f (σ b) =
      ∑ b ∈ (Finset.univ.erase v).erase (σ v), f b := by
  refine Finset.sum_nbij (fun b => σ b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_erase, Finset.mem_erase] at hb ⊢
    refine ⟨fun h => hb.2.1 (σ.injective h), fun h => hb.1 ((pm_eq_iff hσ).mp h).symm, Finset.mem_univ _⟩
  · intro b₁ _ b₂ _ h; exact σ.injective h
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hb
    refine ⟨σ b, ?_, pm_invol hσ b⟩
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun h => hb.2.1 (σ.injective h), fun h => hb.1 ((pm_eq_iff hσ).mp h).symm, Finset.mem_univ _⟩
  · intro _ _; rfl

/-- Involution `(σ, b) ↦ (swapStep σ v b, σ v)` on `P_v`. -/
lemma sum_swapStep_involution {α : Type} [Fintype α] [DecidableEq α] (v : α)
    (F : Equiv.Perm α → α → ℝ) :
    ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v), F (swapStep σ v b) (σ v) =
      ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v), F σ b := by
  rw [← Finset.sum_sigma (M α) (fun σ => (Finset.univ.erase v).erase (σ v))
      (fun p => F (swapStep p.1 v p.2) (p.1 v)),
    ← Finset.sum_sigma (M α) (fun σ => (Finset.univ.erase v).erase (σ v)) (fun p => F p.1 p.2)]
  refine Finset.sum_nbij (fun p => ⟨swapStep p.1 v p.2, p.1 v⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, mem_M_iff, Finset.mem_erase, Finset.mem_erase] at hp ⊢
    refine ⟨isPM_swapStep hp.1 v p.2, ?_, hp.1.2 v, Finset.mem_univ _⟩
    rw [swapStep_apply_self hp.1 hp.2.2.1]
    exact hp.2.1.symm
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma, mem_M_iff, Finset.mem_erase, Finset.mem_erase] at hp₁ hp₂
    have h1 : swapStep p₁.1 v p₁.2 = swapStep p₂.1 v p₂.2 := congrArg Sigma.fst heq
    have h2 : p₁.1 v = p₂.1 v := by
      have := congrArg Sigma.snd heq
      simpa using this
    have hb : p₁.2 = p₂.2 := by
      have := congrArg (fun π : Equiv.Perm α => π v) h1
      rwa [swapStep_apply_self hp₁.1 hp₁.2.2.1, swapStep_apply_self hp₂.1 hp₂.2.2.1] at this
    have hσ : p₁.1 = p₂.1 := by
      have := congrArg (fun π => swapStep π v (p₁.1 v)) h1
      rw [swapStep_invol hp₁.1 hp₁.2.2.1, h2, swapStep_invol hp₂.1 hp₂.2.2.1] at this
      exact this
    exact Sigma.ext hσ (heq_of_eq hb)
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_sigma, mem_M_iff, Finset.mem_erase, Finset.mem_erase] at hq
    refine ⟨⟨swapStep q.1 v q.2, q.1 v⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_sigma, mem_M_iff, Finset.mem_erase, Finset.mem_erase]
      refine ⟨isPM_swapStep hq.1 v q.2, ?_, hq.1.2 v, Finset.mem_univ _⟩
      rw [swapStep_apply_self hq.1 hq.2.2.1]
      exact hq.2.1.symm
    · exact Sigma.ext (swapStep_invol hq.1 hq.2.2.1) (heq_of_eq (swapStep_apply_self hq.1 hq.2.2.1))
  · intro _ _; rfl

/-- Three-line triangle SOS lower bound: `u^T T_v u ≥ -(k - 1) ‖u‖²`. -/
lemma quadM_T_v_ge {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) (v : α) (u : Equiv.Perm α → ℝ) :
    -(((k : ℝ) - 1) * normSqM u) ≤ quadM (T_v v) u := by
  have hQ : quadM (T_v v) u =
      ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v), u σ * u (swapStep σ v b) := by
    rw [quadM_eq_innerM_applyK]
    unfold innerM applyK
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [sum_T_v_mul v hσ u, Finset.mul_sum]
  have h1 : ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v), (u σ) ^ 2 =
      (2 * (k : ℝ) - 2) * normSqM u := by
    unfold normSqM
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_er : (((Finset.univ.erase v).erase (σ v)).card : ℝ) = 2 * (k : ℝ) - 2 := by
      have hσPM : IsPM σ := mem_M_iff.mp hσ
      have hmem : σ v ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hcard]
      have hnat : 2 * k - 1 - 1 = 2 * k - 2 := by omega
      rw [hnat, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hcard_er]
  have h2 : ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v), (u (swapStep σ v b)) ^ 2 =
      (2 * (k : ℝ) - 2) * normSqM u := by
    rw [← h1]
    exact sum_swapStep_involution v (fun σ _ => (u σ) ^ 2)
  have h3 : ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v), (u (swapStep σ v (σ b))) ^ 2 =
      (2 * (k : ℝ) - 2) * normSqM u := by
    rw [← h2]
    refine Finset.sum_congr rfl fun σ hσ =>
      sum_partner_involution (mem_M_iff.mp hσ) v (fun b => (u (swapStep σ v b)) ^ 2)
  have h4 : ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v), u σ * u (swapStep σ v (σ b)) =
      quadM (T_v v) u := by
    rw [hQ]
    refine Finset.sum_congr rfl fun σ hσ =>
      sum_partner_involution (mem_M_iff.mp hσ) v (fun b => u σ * u (swapStep σ v b))
  have h5 : ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v),
      u (swapStep σ v b) * u (swapStep σ v (σ b)) = quadM (T_v v) u := by
    have hinv := sum_swapStep_involution v (fun σ b => u σ * u (swapStep σ v (σ b)))
    rw [h4] at hinv
    rw [← hinv]
    refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hb
    have hσPM : IsPM σ := mem_M_iff.mp hσ
    rw [swapStep_apply_old hσPM hb.2.1, swapStep_swapStep_partner hσPM hb.2.1 hb.1]
  have hnonneg : (0 : ℝ) ≤
      ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v),
        (u σ + u (swapStep σ v b) + u (swapStep σ v (σ b))) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v),
        (u σ + u (swapStep σ v b) + u (swapStep σ v (σ b))) ^ 2 =
      3 * ((2 * (k : ℝ) - 2) * normSqM u) + 6 * quadM (T_v v) u := by
    have hpt : ∀ σ b,
        (u σ + u (swapStep σ v b) + u (swapStep σ v (σ b))) ^ 2 =
          (u σ) ^ 2 + (u (swapStep σ v b)) ^ 2 + (u (swapStep σ v (σ b))) ^ 2 +
            2 * (u σ * u (swapStep σ v b)) + 2 * (u σ * u (swapStep σ v (σ b))) +
            2 * (u (swapStep σ v b) * u (swapStep σ v (σ b))) := fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hm1 : ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v), 2 * (u σ * u (swapStep σ v b)) =
        2 * quadM (T_v v) u := by
      rw [hQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => (Finset.mul_sum ..).symm
    have hm2 : ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v), 2 * (u σ * u (swapStep σ v (σ b))) =
        2 * quadM (T_v v) u := by
      rw [← h4, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => (Finset.mul_sum ..).symm
    have hm3 : ∑ σ ∈ M α, ∑ b ∈ (Finset.univ.erase v).erase (σ v),
        2 * (u (swapStep σ v b) * u (swapStep σ v (σ b))) = 2 * quadM (T_v v) u := by
      rw [← h5, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => (Finset.mul_sum ..).symm
    rw [h1, h2, h3, hm1, hm2, hm3]
    ring
  linarith

/-- SOS lower bound for `T_sum`: `u^T T_sum u ≥ -2k(k-1) ‖u‖²`. -/
lemma quadM_T_sum_ge {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) (u : Equiv.Perm α → ℝ) :
    -(2 * (k : ℝ) * ((k : ℝ) - 1) * normSqM u) ≤ quadM T_sum u := by
  have hsplit : quadM T_sum u = ∑ v : α, quadM (T_v v) u := by
    unfold quadM T_sum
    have h1 : ∀ σ τ, u σ * (∑ v : α, T_v v σ τ) * u τ = ∑ v : α, u σ * T_v v σ τ * u τ :=
      fun σ τ => by rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [h1]
    trans (∑ σ ∈ M α, ∑ v : α, ∑ τ ∈ M α, u σ * T_v v σ τ * u τ)
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hsplit]
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => quadM_T_v_ge hk hcard v u
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_mul,
    Nat.cast_ofNat] at hsum
  linarith

/-- Pointwise expansion of `T_v^2` into diagonal `(2k-2)I`, `T_v`, and `B_v`. -/
lemma T_v_sq_eq {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) (v : α)
    {σ τ : Equiv.Perm α} (hσ : σ ∈ M α) (hτ : τ ∈ M α) :
    ∑ η ∈ M α, T_v v σ η * T_v v η τ =
      (2 * (k : ℝ) - 2) * (if σ = τ then 1 else 0) + T_v v σ τ + B_v v σ τ := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hτPM : IsPM τ := mem_M_iff.mp hτ
  rw [sum_T_v_mul v hσ (fun η => T_v v η τ)]
  have hinner : ∀ x ∈ (Finset.univ.erase v).erase (σ v),
      T_v v (swapStep σ v x) τ =
        (if σ = τ then (1 : ℝ) else 0) +
        (if τ = swapStep σ v (σ x) then (1 : ℝ) else 0) +
        ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          if τ = swapStep (swapStep σ v x) v y then (1 : ℝ) else 0 := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    let η := swapStep σ v x
    have hηM : η ∈ M α := mem_M_iff.mpr (isPM_swapStep hσPM v x)
    have hηv : η v = x := swapStep_apply_self hσPM hx.2.1
    have hT_as_sum : T_v v η τ =
        ∑ y ∈ (Finset.univ.erase v).erase x, if τ = swapStep η v y then (1 : ℝ) else 0 := by
      have h1 := sum_T_v_mul v hηM (fun ζ => if τ = ζ then (1 : ℝ) else 0)
      rw [hηv] at h1
      rw [← h1]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro ζ _ hζ; simp [Ne.symm hζ]
      · intro h; exact (h hτ).elim
    rw [hT_as_sum]
    have ha_mem : σ v ∈ (Finset.univ.erase v).erase x := by
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨hx.1.symm, hσPM.2 v, Finset.mem_univ _⟩
    have hc_mem : σ x ∈ ((Finset.univ.erase v).erase x).erase (σ v) := by
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => hx.2.1 (σ.injective h), hσPM.2 x,
        fun h => hx.1 ((pm_eq_iff hσPM).mp h).symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hc_mem]
    have hset : (((Finset.univ.erase v).erase x).erase (σ v)).erase (σ x) =
        (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x) := by
      ext z; simp only [Finset.mem_erase]; tauto
    rw [hset]
    have h_a : swapStep η v (σ v) = σ := swapStep_invol hσPM hx.2.1
    have h_c : swapStep η v (σ x) = swapStep σ v (σ x) := swapStep_swapStep_partner hσPM hx.2.1 hx.1
    rw [h_a, h_c]
    have hcomm : (if τ = σ then (1 : ℝ) else 0) = (if σ = τ then 1 else 0) := by
      by_cases h : σ = τ <;> simp [h, eq_comm]
    rw [hcomm]; ring
  rw [Finset.sum_congr rfl hinner]
  simp_rw [Finset.sum_add_distrib]
  have hdiag : ∑ _x ∈ (Finset.univ.erase v).erase (σ v), (if σ = τ then (1 : ℝ) else 0) =
      (2 * (k : ℝ) - 2) * (if σ = τ then 1 else 0) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hmem : σ v ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard]
    have hnat : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rw [hnat, Nat.cast_sub (by omega)]
    push_cast; ring
  have hlin : ∑ x ∈ (Finset.univ.erase v).erase (σ v), (if τ = swapStep σ v (σ x) then (1 : ℝ) else 0) =
      T_v v σ τ := by
    rw [sum_partner_involution hσPM v (fun z => if τ = swapStep σ v z then (1 : ℝ) else 0)]
    have h1 := sum_T_v_mul v hσ (fun ζ => if τ = ζ then (1 : ℝ) else 0)
    rw [← h1, Finset.sum_eq_single τ]
    · simp
    · intro ζ _ hζ; simp [Ne.symm hζ]
    · intro h; exact (h hτ).elim
  rw [hdiag, hlin]
  rfl

/-- Exact expansion `Q_ker = 4k(k-1)I + T_sum + B_sum` on `M α`. -/
lemma Q_ker_eq {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k)
    {σ τ : Equiv.Perm α} (hσ : σ ∈ M α) (hτ : τ ∈ M α) :
    Q_ker σ τ =
      (4 * (k : ℝ) * ((k : ℝ) - 1)) * (if σ = τ then 1 else 0) + T_sum σ τ + B_sum σ τ := by
  unfold Q_ker T_sum B_sum
  have hcongr : ∑ v : α, ∑ η ∈ M α, T_v v σ η * T_v v η τ =
      ∑ v : α, ((2 * (k : ℝ) - 2) * (if σ = τ then 1 else 0) + T_v v σ τ + B_v v σ τ) :=
    Finset.sum_congr rfl fun v _ => T_v_sq_eq hk hcard v hσ hτ
  rw [hcongr]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  push_cast
  ring

lemma quadM_Q_ker_eq {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) (u : Equiv.Perm α → ℝ) :
    quadM Q_ker u =
      4 * (k : ℝ) * ((k : ℝ) - 1) * normSqM u + quadM T_sum u + quadM B_sum u := by
  unfold quadM normSqM
  have hcongr : ∀ σ ∈ M α, ∀ τ ∈ M α,
      u σ * Q_ker σ τ * u τ =
        4 * (k : ℝ) * ((k : ℝ) - 1) * (if σ = τ then (u σ) ^ 2 else 0) +
        u σ * T_sum σ τ * u τ + u σ * B_sum σ τ * u τ := by
    intro σ hσ τ hτ
    rw [Q_ker_eq hk hcard hσ hτ]
    by_cases h : σ = τ
    · subst h; simp; ring
    · simp [h]; ring
  calc
    ∑ σ ∈ M α, ∑ τ ∈ M α, u σ * Q_ker σ τ * u τ
        = ∑ σ ∈ M α, ∑ τ ∈ M α,
            (4 * (k : ℝ) * ((k : ℝ) - 1) * (if σ = τ then (u σ) ^ 2 else 0) +
              u σ * T_sum σ τ * u τ + u σ * B_sum σ τ * u τ) :=
          Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun τ hτ => hcongr σ hσ τ hτ
    _ = 4 * (k : ℝ) * ((k : ℝ) - 1) * (∑ σ ∈ M α, (u σ) ^ 2) +
        (∑ σ ∈ M α, ∑ τ ∈ M α, u σ * T_sum σ τ * u τ) +
        (∑ σ ∈ M α, ∑ τ ∈ M α, u σ * B_sum σ τ * u τ) := by
          simp_rw [Finset.sum_add_distrib]
          congr 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos hσ]

/-- Sum of fiber squared norms over all ordered pairs `a ≠ b`: equals `2k ‖u‖²`. -/
lemma sum_fiber_normSqM {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k) (u : Equiv.Perm α → ℝ) :
    ∑ a : α, ∑ b ∈ Finset.univ.erase a,
      (if h : a ≠ b then normSqM (resVec h u) else 0) =
      2 * (k : ℝ) * normSqM u := by
  have h_a : ∀ a : α,
      ∑ b ∈ Finset.univ.erase a, (if h : a ≠ b then normSqM (resVec h u) else 0) = normSqM u := by
    intro a
    have h1 : ∀ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then normSqM (resVec h u) else 0) =
          ∑ σ ∈ (M α).filter (fun σ => σ a = b), (u σ) ^ 2 := by
      intro b hb
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      rw [dif_pos hab, sum_fiber_eq_sum_sub2 hab]
      rfl
    rw [Finset.sum_congr rfl h1]
    have hpart : M α = (Finset.univ.erase a).biUnion (fun b => (M α).filter (fun σ => σ a = b)) := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter]
      constructor
      · intro hσ
        exact ⟨σ a, (mem_M_iff.mp hσ).2 a, hσ, rfl⟩
      · rintro ⟨_, _, hσ, _⟩; exact hσ
    have hdisj : ((Finset.univ.erase a : Finset α) : Set α).PairwiseDisjoint
        (fun b => (M α).filter (fun σ => σ a = b)) := by
      intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun σ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    unfold normSqM
    conv_rhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
  simp_rw [h_a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  push_cast; ring

/-- `extend2` commutes with `swapStep` when `v, x` avoid `{a, b}`. -/
lemma extend2_swapStep {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (ρ : Equiv.Perm (Sub2 α a b)) (v x : Sub2 α a b) :
    extend2 hab (swapStep ρ v x) = swapStep (extend2 hab ρ) v.1 x.1 := by
  have h1 : (extend2 hab ρ) v.1 = (ρ v).1 := extend2_apply_sub hab ρ v
  ext z
  by_cases hza : z = a
  · subst hza
    rw [extend2_apply_left]
    simp only [swapStep, Equiv.Perm.mul_apply, h1]
    rw [Equiv.swap_apply_of_ne_of_ne (ρ v).2.1.symm x.2.1.symm, extend2_apply_left,
      Equiv.swap_apply_of_ne_of_ne (ρ v).2.2.symm x.2.2.symm]
  · by_cases hzb : z = b
    · subst hzb
      rw [extend2_apply_right]
      simp only [swapStep, Equiv.Perm.mul_apply, h1]
      rw [Equiv.swap_apply_of_ne_of_ne (ρ v).2.2.symm x.2.2.symm, extend2_apply_right,
        Equiv.swap_apply_of_ne_of_ne (ρ v).2.1.symm x.2.1.symm]
    · let u : Sub2 α a b := ⟨z, hza, hzb⟩
      change extend2 hab (swapStep ρ v x) u.1 = swapStep (extend2 hab ρ) v.1 x.1 u.1
      rw [extend2_apply_sub]
      simp only [swapStep, Equiv.Perm.mul_apply, h1]
      have hsw : ∀ w : Sub2 α a b,
          Equiv.swap (ρ v).1 x.1 w.1 = (Equiv.swap (ρ v) x w).1 := by
        intro w
        by_cases hw1 : w = ρ v
        · subst hw1; simp
        · by_cases hw2 : w = x
          · subst hw2; simp
          · have h1' : w.1 ≠ (ρ v).1 := fun h => hw1 (Subtype.ext h)
            have h2' : w.1 ≠ x.1 := fun h => hw2 (Subtype.ext h)
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne hw1 hw2]
      rw [hsw u, extend2_apply_sub, hsw]

/-- Fiber-sum identity for `T_sum`: `∑_{a ≠ b} quadM T_sum (resVec u) = (2k - 4) quadM T_sum u`. -/
lemma sum_fiber_quadM_T_sum {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) (u : Equiv.Perm α → ℝ) :
    ∑ a : α, ∑ b ∈ Finset.univ.erase a,
      (if h : a ≠ b then quadM T_sum (resVec h u) else 0) =
      (2 * (k : ℝ) - 4) * quadM T_sum u := by
  have hQ_T : ∀ (β : Type) [Fintype β] [DecidableEq β] (w : Equiv.Perm β → ℝ),
      quadM T_sum w =
        ∑ σ ∈ M β, ∑ v : β, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          w σ * w (swapStep σ v x) := by
    intro β _ _ w
    unfold quadM T_sum
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have h1 : ∀ τ, w σ * (∑ v : β, T_v v σ τ) * w τ = ∑ v : β, w σ * (T_v v σ τ * w τ) :=
      fun τ => by rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, sum_T_v_mul v hσ w, Finset.mul_sum]
  have h_a : ∀ a : α,
      ∑ b ∈ Finset.univ.erase a, (if h : a ≠ b then quadM T_sum (resVec h u) else 0) =
        ∑ σ ∈ M α, ∑ v ∈ (Finset.univ.erase a).erase (σ a),
          ∑ x ∈ (((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v),
            u σ * u (swapStep σ v x) := by
    intro a
    have h1 : ∀ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then quadM T_sum (resVec h u) else 0) =
          ∑ σ ∈ (M α).filter (fun σ => σ a = b),
            ∑ v ∈ (Finset.univ.erase a).erase (σ a),
              ∑ x ∈ (((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v),
                u σ * u (swapStep σ v x) := by
      intro b hb
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      rw [dif_pos hab, hQ_T, sum_fiber_eq_sum_sub2 hab]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [extend2_apply_left]
      refine Finset.sum_nbij (fun v : Sub2 α a b => v.1) ?_ ?_ ?_ ?_
      · intro v _
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨v.2.2, v.2.1, Finset.mem_univ _⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hv
        exact ⟨⟨v, hv.2.1, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro v _
        refine Finset.sum_nbij (fun x : Sub2 α a b => x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
            extend2_apply_sub]
          exact ⟨fun h => hx.1 (Subtype.ext h), fun h => hx.2.1 (Subtype.ext h),
            x.2.2, x.2.1, Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
            Finset.mem_erase, extend2_apply_sub] at hx
          refine ⟨⟨x, hx.2.2.2.1, hx.2.2.1⟩, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun h => hx.1 (congrArg Subtype.val h), fun h => hx.2.1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩
        · intro x _
          simp only [resVec, extend2_swapStep]
    rw [Finset.sum_congr rfl h1]
    have hpart : M α = (Finset.univ.erase a).biUnion (fun b => (M α).filter (fun σ => σ a = b)) := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter]
      exact ⟨fun hσ => ⟨σ a, (mem_M_iff.mp hσ).2 a, hσ, rfl⟩, fun ⟨_, _, hσ, _⟩ => hσ⟩
    have hdisj : ((Finset.univ.erase a : Finset α) : Set α).PairwiseDisjoint
        (fun b => (M α).filter (fun σ => σ a = b)) := by
      intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun σ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_rhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
  simp_rw [h_a]
  rw [Finset.sum_comm, hQ_T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hstep1 :
      ∑ a : α, ∑ v ∈ (Finset.univ.erase a).erase (σ a),
        ∑ x ∈ (((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v),
          u σ * u (swapStep σ v x) =
      ∑ a : α, ∑ v : α, ∑ x : α,
        if (v ≠ σ a ∧ v ≠ a ∧ x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a) then
          u σ * u (swapStep σ v x)
        else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ v ∈ (Finset.univ.erase a).erase (σ a),
        ∑ x ∈ (((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v), u σ * u (swapStep σ v x) =
          ∑ x : α, if (x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a) then u σ * u (swapStep σ v x) else 0 := by
      intro v _
      rw [← Finset.sum_filter]
      congr 1; ext x; simp [Finset.mem_erase]
    rw [Finset.sum_congr rfl hinner]
    have hf : Finset.univ.filter (fun v : α => v ≠ σ a ∧ v ≠ a) = (Finset.univ.erase a).erase (σ a) := by
      ext v; simp [Finset.mem_erase]
    rw [← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ≠ σ a ∧ v ≠ a
    · rw [if_pos hv]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [hv]
    · rw [if_neg hv]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      have : ¬ (v ≠ σ a ∧ v ≠ a ∧ x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a) := fun h => hv ⟨h.1, h.2.1⟩
      rw [if_neg this]
  rw [hstep1]
  rw [Finset.sum_comm]
  have hstep2 : ∀ v : α,
      ∑ a : α, ∑ x : α,
        (if v ≠ σ a ∧ v ≠ a ∧ x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a then u σ * u (swapStep σ v x) else 0) =
      ∑ x ∈ (Finset.univ.erase v).erase (σ v),
        ∑ a ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          u σ * u (swapStep σ v x) := by
    intro v
    rw [Finset.sum_comm]
    have hiff : ∀ x a : α,
        (v ≠ σ a ∧ v ≠ a ∧ x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a) ↔
        (x ≠ σ v ∧ x ≠ v) ∧ (a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v) := by
      intro x a
      have e1 : v ≠ σ a ↔ a ≠ σ v := by
        rw [ne_comm, not_iff_not, eq_comm (a := a)]; exact pm_eq_iff hσPM
      have e2 : x ≠ σ a ↔ a ≠ σ x := by
        rw [ne_comm, not_iff_not, eq_comm (a := a)]; exact pm_eq_iff hσPM
      tauto
    simp_rw [hiff]
    have hf : Finset.univ.filter (fun x : α => x ≠ σ v ∧ x ≠ v) = (Finset.univ.erase v).erase (σ v) := by
      ext x; simp [Finset.mem_erase]
    rw [← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ≠ σ v ∧ x ≠ v
    · rw [if_pos hx]
      have hcongr : ∑ a : α, (if (x ≠ σ v ∧ x ≠ v) ∧ a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v then
          u σ * u (swapStep σ v x) else 0) =
          ∑ a : α, (if a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v then u σ * u (swapStep σ v x) else 0) :=
        Finset.sum_congr rfl fun a _ => by simp [hx]
      rw [hcongr, ← Finset.sum_filter]
      congr 1; ext a; simp [Finset.mem_erase]
    · rw [if_neg hx]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : ¬ ((x ≠ σ v ∧ x ≠ v) ∧ a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v) := fun h => hx h.1
      rw [if_neg this]
  simp_rw [hstep2]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hx
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h1 : σ v ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, Finset.mem_univ _⟩
  have h2 : x ∈ (Finset.univ.erase v).erase (σ v) :=
    Finset.mem_erase.mpr ⟨hx.1, Finset.mem_erase.mpr ⟨hx.2.1, Finset.mem_univ _⟩⟩
  have h3 : σ x ∈ ((Finset.univ.erase v).erase (σ v)).erase x := by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    exact ⟨hσPM.2 x, fun h => hx.2.1 (σ.injective h), fun h => hx.1 ((pm_eq_iff hσPM).mp h).symm,
      Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  have hnat : 2 * k - 1 - 1 - 1 - 1 = 2 * k - 4 := by omega
  rw [hnat, Nat.cast_sub (by omega)]
  push_cast; ring

/-- Fiber-sum identity for `B_sum`: `∑_{a ≠ b} quadM B_sum (resVec u) = (2k - 6) quadM B_sum u`. -/
lemma sum_fiber_quadM_B_sum {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) (u : Equiv.Perm α → ℝ) :
    ∑ a : α, ∑ b ∈ Finset.univ.erase a,
      (if h : a ≠ b then quadM B_sum (resVec h u) else 0) =
      (2 * (k : ℝ) - 6) * quadM B_sum u := by
  have hQ_B : ∀ (β : Type) [Fintype β] [DecidableEq β] (w : Equiv.Perm β → ℝ),
      quadM B_sum w =
        ∑ σ ∈ M β, ∑ v : β,
          ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
              w σ * w (swapStep (swapStep σ v x) v y) := by
    intro β _ _ w
    unfold quadM B_sum B_v
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hσPM : IsPM σ := mem_M_iff.mp hσ
    have h1 : ∀ τ,
        w σ * (∑ v : β, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            if τ = swapStep (swapStep σ v x) v y then (1 : ℝ) else 0) * w τ =
        ∑ v : β, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            if τ = swapStep (swapStep σ v x) v y then w σ * w τ else 0 := by
      intro τ
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq']
    have hmem : swapStep (swapStep σ v x) v y ∈ M β :=
      mem_M_iff.mpr (isPM_swapStep (isPM_swapStep hσPM v x) v y)
    simp [hmem]
  have h_a : ∀ a : α,
      ∑ b ∈ Finset.univ.erase a, (if h : a ≠ b then quadM B_sum (resVec h u) else 0) =
        ∑ σ ∈ M α, ∑ v ∈ (Finset.univ.erase a).erase (σ a),
          ∑ x ∈ (((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v),
            ∑ y ∈ (((((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v)).erase x).erase (σ x),
              u σ * u (swapStep (swapStep σ v x) v y) := by
    intro a
    have h1 : ∀ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then quadM B_sum (resVec h u) else 0) =
          ∑ σ ∈ (M α).filter (fun σ => σ a = b),
            ∑ v ∈ (Finset.univ.erase a).erase (σ a),
              ∑ x ∈ (((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v),
                ∑ y ∈ (((((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v)).erase x).erase (σ x),
                  u σ * u (swapStep (swapStep σ v x) v y) := by
      intro b hb
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      rw [dif_pos hab, hQ_B, sum_fiber_eq_sum_sub2 hab]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [extend2_apply_left]
      refine Finset.sum_nbij (fun v : Sub2 α a b => v.1) ?_ ?_ ?_ ?_
      · intro v _; rw [Finset.mem_erase, Finset.mem_erase]; exact ⟨v.2.2, v.2.1, Finset.mem_univ _⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hv
        exact ⟨⟨v, hv.2.1, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro v _
        refine Finset.sum_nbij (fun x : Sub2 α a b => x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
            extend2_apply_sub]
          exact ⟨fun h => hx.1 (Subtype.ext h), fun h => hx.2.1 (Subtype.ext h),
            x.2.2, x.2.1, Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
            Finset.mem_erase, extend2_apply_sub] at hx
          refine ⟨⟨x, hx.2.2.2.1, hx.2.2.1⟩, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun h => hx.1 (congrArg Subtype.val h), fun h => hx.2.1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩
        · intro x _
          refine Finset.sum_nbij (fun y : Sub2 α a b => y.1) ?_ ?_ ?_ ?_
          · intro y hy
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
              Finset.mem_erase, Finset.mem_erase, extend2_apply_sub, extend2_apply_sub]
            exact ⟨fun h => hy.1 (Subtype.ext h), fun h => hy.2.1 (Subtype.ext h),
              fun h => hy.2.2.1 (Subtype.ext h), fun h => hy.2.2.2.1 (Subtype.ext h),
              y.2.2, y.2.1, Finset.mem_univ _⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro y hy
            rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
              Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, extend2_apply_sub,
              extend2_apply_sub] at hy
            refine ⟨⟨y, hy.2.2.2.2.2.1, hy.2.2.2.2.1⟩, ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
              Finset.mem_erase]
            exact ⟨fun h => hy.1 (congrArg Subtype.val h),
              fun h => hy.2.1 (congrArg Subtype.val h),
              fun h => hy.2.2.1 (congrArg Subtype.val h),
              fun h => hy.2.2.2.1 (congrArg Subtype.val h), Finset.mem_univ _⟩
          · intro y _
            simp only [resVec, extend2_swapStep]
    rw [Finset.sum_congr rfl h1]
    have hpart : M α = (Finset.univ.erase a).biUnion (fun b => (M α).filter (fun σ => σ a = b)) := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter]
      exact ⟨fun hσ => ⟨σ a, (mem_M_iff.mp hσ).2 a, hσ, rfl⟩, fun ⟨_, _, hσ, _⟩ => hσ⟩
    have hdisj : ((Finset.univ.erase a : Finset α) : Set α).PairwiseDisjoint
        (fun b => (M α).filter (fun σ => σ a = b)) := by
      intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun σ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_rhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
  simp_rw [h_a]
  rw [Finset.sum_comm, hQ_B, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  let cond : α → α → α → α → Prop := fun a v x y =>
    (v ≠ σ a ∧ v ≠ a) ∧ (x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a) ∧
    (y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v ∧ y ≠ σ a ∧ y ≠ a)
  have hstep1 :
      ∑ a : α, ∑ v ∈ (Finset.univ.erase a).erase (σ a),
        ∑ x ∈ (((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v),
          ∑ y ∈ (((((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v)).erase x).erase (σ x),
            u σ * u (swapStep (swapStep σ v x) v y) =
      ∑ a : α, ∑ v : α, ∑ x : α, ∑ y : α,
        if cond a v x y then u σ * u (swapStep (swapStep σ v x) v y) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hy_step : ∀ v x,
        ∑ y ∈ (((((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v)).erase x).erase (σ x),
          u σ * u (swapStep (swapStep σ v x) v y) =
        ∑ y : α, if (y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v ∧ y ≠ σ a ∧ y ≠ a) then
          u σ * u (swapStep (swapStep σ v x) v y) else 0 := by
      intro v x
      rw [← Finset.sum_filter]
      congr 1; ext y; simp [Finset.mem_erase]
    simp_rw [hy_step]
    have hx_step : ∀ v,
        ∑ x ∈ (((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v),
          ∑ y : α, (if y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v ∧ y ≠ σ a ∧ y ≠ a then
            u σ * u (swapStep (swapStep σ v x) v y) else 0) =
        ∑ x : α, ∑ y : α,
          if (x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a) ∧
              (y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v ∧ y ≠ σ a ∧ y ≠ a) then
            u σ * u (swapStep (swapStep σ v x) v y) else 0 := by
      intro v
      have hfx : Finset.univ.filter (fun x : α => x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a) =
          (((Finset.univ.erase a).erase (σ a)).erase v).erase (σ v) := by
        ext x; simp [Finset.mem_erase]
      rw [← hfx, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a
      · rw [if_pos hx]
        refine Finset.sum_congr rfl fun y _ => by simp [hx]
      · rw [if_neg hx]
        symm
        refine Finset.sum_eq_zero fun y _ => by
          have : ¬ ((x ≠ σ v ∧ x ≠ v ∧ x ≠ σ a ∧ x ≠ a) ∧
            (y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v ∧ y ≠ σ a ∧ y ≠ a)) := fun h => hx h.1
          rw [if_neg this]
    simp_rw [hx_step]
    have hfv : Finset.univ.filter (fun v : α => v ≠ σ a ∧ v ≠ a) =
        (Finset.univ.erase a).erase (σ a) := by
      ext v; simp [Finset.mem_erase]
    rw [← hfv, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ≠ σ a ∧ v ≠ a
    · rw [if_pos hv]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [cond, hv]
    · rw [if_neg hv]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have : ¬ cond a v x y := fun h => hv h.1
      rw [if_neg this]
  rw [hstep1]
  rw [Finset.sum_comm]
  have hstep2 : ∀ v : α,
      ∑ a : α, ∑ x : α, ∑ y : α,
        (if cond a v x y then u σ * u (swapStep (swapStep σ v x) v y) else 0) =
      ∑ x ∈ (Finset.univ.erase v).erase (σ v),
        ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          ∑ a ∈ (((((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x)).erase y).erase (σ y),
            u σ * u (swapStep (swapStep σ v x) v y) := by
    intro v
    rw [Finset.sum_comm]
    have hiff : ∀ x y a : α,
        cond a v x y ↔
        (x ≠ σ v ∧ x ≠ v) ∧ (y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v) ∧
        (a ≠ σ y ∧ a ≠ y ∧ a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v) := by
      intro x y a
      have e1 : v ≠ σ a ↔ a ≠ σ v := by
        rw [ne_comm, not_iff_not, eq_comm (a := a)]; exact pm_eq_iff hσPM
      have e2 : x ≠ σ a ↔ a ≠ σ x := by
        rw [ne_comm, not_iff_not, eq_comm (a := a)]; exact pm_eq_iff hσPM
      have e3 : y ≠ σ a ↔ a ≠ σ y := by
        rw [ne_comm, not_iff_not, eq_comm (a := a)]; exact pm_eq_iff hσPM
      simp only [cond]; tauto
    have hfx : Finset.univ.filter (fun x : α => x ≠ σ v ∧ x ≠ v) =
        (Finset.univ.erase v).erase (σ v) := by
      ext x; simp [Finset.mem_erase]
    rw [← hfx, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp_rw [hiff]
    by_cases hx : x ≠ σ v ∧ x ≠ v
    · rw [if_pos hx]
      have hcongr1 : ∑ y : α, ∑ a : α,
          (if (x ≠ σ v ∧ x ≠ v) ∧ (y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v) ∧
              a ≠ σ y ∧ a ≠ y ∧ a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v then
            u σ * u (swapStep (swapStep σ v x) v y) else 0) =
          ∑ y : α, ∑ a : α,
          (if (y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v) ∧
              a ≠ σ y ∧ a ≠ y ∧ a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v then
            u σ * u (swapStep (swapStep σ v x) v y) else 0) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by simp [hx]
      rw [hcongr1, hfx]
      have hfy : Finset.univ.filter (fun y : α => y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v) =
          (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x) := by
        ext y; simp [Finset.mem_erase]
      rw [← hfy, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v
      · rw [if_pos hy]
        have hcongr2 : ∑ a : α,
            (if (y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v) ∧
                a ≠ σ y ∧ a ≠ y ∧ a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v then
              u σ * u (swapStep (swapStep σ v x) v y) else 0) =
            ∑ a : α, (if a ≠ σ y ∧ a ≠ y ∧ a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v then
              u σ * u (swapStep (swapStep σ v x) v y) else 0) :=
          Finset.sum_congr rfl fun a _ => by simp [hy]
        rw [hcongr2, hfy, ← Finset.sum_filter]
        congr 1; ext a; simp [Finset.mem_erase]
      · rw [if_neg hy]
        refine Finset.sum_eq_zero fun a _ => ?_
        have : ¬ ((y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v) ∧
          a ≠ σ y ∧ a ≠ y ∧ a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v) := fun h => hy h.1
        rw [if_neg this]
    · rw [if_neg hx]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
      have : ¬ ((x ≠ σ v ∧ x ≠ v) ∧ (y ≠ σ x ∧ y ≠ x ∧ y ≠ σ v ∧ y ≠ v) ∧
        a ≠ σ y ∧ a ≠ y ∧ a ≠ σ x ∧ a ≠ x ∧ a ≠ σ v ∧ a ≠ v) := fun h => hx h.1
      rw [if_neg this]
  simp_rw [hstep2]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hx
  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h1 : σ v ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, Finset.mem_univ _⟩
  have h2 : x ∈ (Finset.univ.erase v).erase (σ v) :=
    Finset.mem_erase.mpr ⟨hx.1, Finset.mem_erase.mpr ⟨hx.2.1, Finset.mem_univ _⟩⟩
  have h3 : σ x ∈ ((Finset.univ.erase v).erase (σ v)).erase x := by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    exact ⟨hσPM.2 x, fun h => hx.2.1 (σ.injective h), fun h => hx.1 ((pm_eq_iff hσPM).mp h).symm,
      Finset.mem_univ _⟩
  have h4 : y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x) := by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, Finset.mem_univ _⟩
  have h5 : σ y ∈ ((((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x)).erase y := by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    exact ⟨hσPM.2 y, fun h => hy.2.1 (σ.injective h),
      fun h => hy.1 ((pm_eq_iff hσPM).mp h).symm,
      fun h => hy.2.2.2.1 (σ.injective h),
      fun h => hy.2.2.1 ((pm_eq_iff hσPM).mp h).symm, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem h5, Finset.card_erase_of_mem h4, Finset.card_erase_of_mem h3,
    Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  have hnat : 2 * k - 1 - 1 - 1 - 1 - 1 - 1 = 2 * k - 6 := by omega
  rw [hnat, Nat.cast_sub (by omega)]
  push_cast; ring

/-- Fiber-sum inequality for `Q_ker` (`k ≥ 4`):
`(2k - 6) * quadM Q_ker u + 4k(k-1) * normSqM u ≤ ∑_{a ≠ b} quadM Q_ker (resVec u)`. -/
lemma sum_fiber_quadM_Q_ker_ge {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) (u : Equiv.Perm α → ℝ) :
    (2 * (k : ℝ) - 6) * quadM Q_ker u + 4 * (k : ℝ) * ((k : ℝ) - 1) * normSqM u ≤
      ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then quadM Q_ker (resVec h u) else 0) := by
  have hsub : ∀ a : α, ∀ b ∈ Finset.univ.erase a,
      (if h : a ≠ b then quadM Q_ker (resVec h u) else 0) =
        4 * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (if h : a ≠ b then normSqM (resVec h u) else 0) +
        (if h : a ≠ b then quadM T_sum (resVec h u) else 0) +
        (if h : a ≠ b then quadM B_sum (resVec h u) else 0) := by
    intro a b hb
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    rw [dif_pos hab, dif_pos hab, dif_pos hab, dif_pos hab]
    have hcard' : Fintype.card (Sub2 α a b) = 2 * (k - 1) := by
      have hcard_eq : Fintype.card α = 2 * ((k - 1) + 1) := by omega
      exact card_sub2 hcard_eq hab
    rw [quadM_Q_ker_eq (k := k - 1) (by omega) hcard']
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hkm1]; ring
  have hexact :
      ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then quadM Q_ker (resVec h u) else 0) =
      (2 * (k : ℝ) - 6) * quadM Q_ker u + 2 * quadM T_sum u +
        8 * (k : ℝ) * ((k : ℝ) - 1) * normSqM u := by
    calc
      ∑ a : α, ∑ b ∈ Finset.univ.erase a,
          (if h : a ≠ b then quadM Q_ker (resVec h u) else 0)
          = ∑ a : α, ∑ b ∈ Finset.univ.erase a,
              (4 * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (if h : a ≠ b then normSqM (resVec h u) else 0) +
                (if h : a ≠ b then quadM T_sum (resVec h u) else 0) +
                (if h : a ≠ b then quadM B_sum (resVec h u) else 0)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hsub a b hb
      _ = 4 * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (2 * (k : ℝ) * normSqM u) +
          (2 * (k : ℝ) - 4) * quadM T_sum u + (2 * (k : ℝ) - 6) * quadM B_sum u := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [sum_fiber_normSqM hcard u, sum_fiber_quadM_T_sum (by omega) hcard u,
              sum_fiber_quadM_B_sum (by omega) hcard u]
      _ = (2 * (k : ℝ) - 6) * quadM Q_ker u + 2 * quadM T_sum u +
          8 * (k : ℝ) * ((k : ℝ) - 1) * normSqM u := by
            rw [quadM_Q_ker_eq (by omega) hcard u]; ring
  rw [hexact]
  have hsos := quadM_T_sum_ge (by omega) hcard u
  linarith

/-! ## Section 3: Degree-≤ 2 Subspaces, Orthogonal Projections, and Exact Eigenvalues -/

/-- Real Euclidean space indexed by the perfect matchings `M α`. -/
abbrev HSpace (α : Type) [Fintype α] [DecidableEq α] :=
  EuclideanSpace ℝ {σ : Equiv.Perm α // σ ∈ M α}

/-- Embed a function on `Equiv.Perm α` into `HSpace α`. -/
noncomputable def toH {α : Type} [Fintype α] [DecidableEq α]
    (u : Equiv.Perm α → ℝ) : HSpace α :=
  (WithLp.equiv 2 ({σ : Equiv.Perm α // σ ∈ M α} → ℝ)).symm (fun s => u s.1)

/-- Extend a vector in `HSpace α` by zero outside `M α`. -/
noncomputable def ofH {α : Type} [Fintype α] [DecidableEq α]
    (x : HSpace α) : Equiv.Perm α → ℝ :=
  fun σ => if h : σ ∈ M α then x.ofLp ⟨σ, h⟩ else 0

@[simp] lemma toH_apply {α : Type} [Fintype α] [DecidableEq α]
    (u : Equiv.Perm α → ℝ) (s : {σ : Equiv.Perm α // σ ∈ M α}) :
    (toH u).ofLp s = u s.1 := rfl

lemma ofH_toH {α : Type} [Fintype α] [DecidableEq α]
    (u : Equiv.Perm α → ℝ) {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    ofH (toH u) σ = u σ := by
  simp [ofH, hσ]

lemma toH_ofH {α : Type} [Fintype α] [DecidableEq α] (x : HSpace α) :
    toH (ofH x) = x := by
  ext s
  simp [ofH, s.2]

lemma toH_eq_iff {α : Type} [Fintype α] [DecidableEq α] {u w : Equiv.Perm α → ℝ} :
    toH u = toH w ↔ ∀ σ ∈ M α, u σ = w σ := by
  constructor
  · intro h σ hσ
    have := congrArg (fun x : HSpace α => x.ofLp ⟨σ, hσ⟩) h
    exact this
  · intro h
    ext s
    exact h s.1 s.2

lemma toH_add {α : Type} [Fintype α] [DecidableEq α] (u w : Equiv.Perm α → ℝ) :
    toH (fun σ => u σ + w σ) = toH u + toH w := by
  ext s; rfl

lemma toH_sub {α : Type} [Fintype α] [DecidableEq α] (u w : Equiv.Perm α → ℝ) :
    toH (fun σ => u σ - w σ) = toH u - toH w := by
  ext s; rfl

lemma toH_smul {α : Type} [Fintype α] [DecidableEq α] (c : ℝ) (u : Equiv.Perm α → ℝ) :
    toH (fun σ => c * u σ) = c • toH u := by
  ext s; rfl

lemma toH_sum {α ι : Type} [Fintype α] [DecidableEq α] (s : Finset ι)
    (f : ι → Equiv.Perm α → ℝ) :
    toH (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, toH (f i) := by
  induction s using Finset.cons_induction with
  | empty => ext x; simp [toH]
  | cons a t ha ih =>
    simp only [Finset.sum_cons]
    rw [toH_add, ih]

lemma inner_eq_innerM {α : Type} [Fintype α] [DecidableEq α] (x y : HSpace α) :
    inner ℝ x y = innerM (ofH x) (ofH y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold innerM dotProduct
  rw [← Finset.sum_attach (M α)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [ofH, s.2, ↓reduceDIte, star_trivial, mul_comm]

lemma inner_toH {α : Type} [Fintype α] [DecidableEq α] (u w : Equiv.Perm α → ℝ) :
    inner ℝ (toH u) (toH w) = innerM u w := by
  rw [inner_eq_innerM]
  unfold innerM
  refine Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH u hσ, ofH_toH w hσ]

lemma normSq_eq_normSqM {α : Type} [Fintype α] [DecidableEq α] (x : HSpace α) :
    ‖x‖ ^ 2 = normSqM (ofH x) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_innerM]
  unfold innerM normSqM
  refine Finset.sum_congr rfl fun σ _ => (sq _).symm

/-- Linear operator on `HSpace α` induced by a kernel `K`. -/
noncomputable def opH {α : Type} [Fintype α] [DecidableEq α]
    (K : Equiv.Perm α → Equiv.Perm α → ℝ) : HSpace α →ₗ[ℝ] HSpace α where
  toFun x := toH (applyK K (ofH x))
  map_add' x y := by
    ext s
    simp only [toH_apply, PiLp.add_apply, applyK, ofH]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    simp [hτ]; ring
  map_smul' c x := by
    ext s
    simp only [toH_apply, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, applyK, ofH]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    simp [hτ]; ring

lemma opH_toH {α : Type} [Fintype α] [DecidableEq α]
    (K : Equiv.Perm α → Equiv.Perm α → ℝ) (u : Equiv.Perm α → ℝ) :
    opH K (toH u) = toH (applyK K u) := by
  ext s
  simp only [opH, LinearMap.coe_mk, AddHom.coe_mk, toH_apply, applyK]
  refine Finset.sum_congr rfl fun τ hτ => by rw [ofH_toH u hτ]

lemma inner_opH_eq_quadM {α : Type} [Fintype α] [DecidableEq α]
    (K : Equiv.Perm α → Equiv.Perm α → ℝ) (x : HSpace α) :
    inner ℝ x (opH K x) = quadM K (ofH x) := by
  rw [quadM_eq_innerM_applyK, inner_eq_innerM]
  unfold innerM
  refine Finset.sum_congr rfl fun σ hσ => ?_
  change ofH x σ * ofH (toH (applyK K (ofH x))) σ = ofH x σ * applyK K (ofH x) σ
  rw [ofH_toH _ hσ]

lemma normSq_opH {α : Type} [Fintype α] [DecidableEq α]
    (K : Equiv.Perm α → Equiv.Perm α → ℝ) (x : HSpace α) :
    ‖opH K x‖ ^ 2 = normSqM (applyK K (ofH x)) := by
  rw [normSq_eq_normSqM]
  unfold normSqM
  refine Finset.sum_congr rfl fun σ hσ => ?_
  change (ofH (toH (applyK K (ofH x))) σ) ^ 2 = (applyK K (ofH x) σ) ^ 2
  rw [ofH_toH _ hσ]

lemma opH_isSymm {α : Type} [Fintype α] [DecidableEq α]
    {K : Equiv.Perm α → Equiv.Perm α → ℝ}
    (hK : ∀ σ ∈ M α, ∀ τ ∈ M α, K σ τ = K τ σ) (x y : HSpace α) :
    inner ℝ (opH K x) y = inner ℝ x (opH K y) := by
  rw [inner_eq_innerM, inner_eq_innerM]
  unfold innerM
  have h1 : ∀ σ ∈ M α, ofH (opH K x) σ * ofH y σ = ∑ τ ∈ M α, K σ τ * ofH x τ * ofH y σ := by
    intro σ hσ
    change ofH (toH (applyK K (ofH x))) σ * ofH y σ = _
    rw [ofH_toH _ hσ, applyK, Finset.sum_mul]
  have h2 : ∀ σ ∈ M α, ofH x σ * ofH (opH K y) σ = ∑ τ ∈ M α, ofH x σ * (K σ τ * ofH y τ) := by
    intro σ hσ
    change ofH x σ * ofH (toH (applyK K (ofH y))) σ = _
    rw [ofH_toH _ hσ, applyK, Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun τ hτ => ?_
  rw [hK τ hτ σ hσ]; ring

/-! ### Indicator Vectors and Degree-≤ 2 Subspaces -/

def ind1 {α : Type} : Equiv.Perm α → ℝ := fun _ => 1

def indEdge {α : Type} [DecidableEq α] (a b : α) : Equiv.Perm α → ℝ :=
  fun σ => if σ a = b then 1 else 0

def indPair {α : Type} [DecidableEq α] (a b c d : α) : Equiv.Perm α → ℝ :=
  fun σ => if σ a = b ∧ σ c = d then 1 else 0

def Distinct4 {α : Type} (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

lemma distinct4_perm2 {α : Type} {a b c d : α} (h : Distinct4 a b c d) :
    Distinct4 a c b d :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

lemma distinct4_perm3 {α : Type} {a b c d : α} (h : Distinct4 a b c d) :
    Distinct4 a d b c :=
  ⟨h.2.2.1, h.1, h.2.1, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm, h.2.2.2.1⟩

lemma indEdge_comm {α : Type} [DecidableEq α] {a b : α} {σ : Equiv.Perm α} (hσ : IsPM σ) :
    indEdge a b σ = indEdge b a σ := by
  simp only [indEdge, pm_eq_iff hσ]

lemma toH_indEdge_comm {α : Type} [Fintype α] [DecidableEq α] (a b : α) :
    toH (indEdge a b) = toH (indEdge b a) :=
  toH_eq_iff.mpr fun _ hσ => indEdge_comm (mem_M_iff.mp hσ)

lemma toH_indPair_swap_pairs {α : Type} [Fintype α] [DecidableEq α] (a b c d : α) :
    toH (indPair a b c d) = toH (indPair c d a b) :=
  toH_eq_iff.mpr fun σ _ => by simp [indPair, and_comm]

lemma toH_indPair_swap_right {α : Type} [Fintype α] [DecidableEq α] (a b c d : α) :
    toH (indPair a b c d) = toH (indPair a b d c) :=
  toH_eq_iff.mpr fun σ hσ => by simp [indPair, pm_eq_iff (mem_M_iff.mp hσ)]

/-- Exact 5-case evaluation formula on 4 distinct vertices `{a, b, c, d}`. -/
def fiveCaseEval {α : Type} [DecidableEq α] (a b c d : α)
    (v_m1 v_m2 v_e1 v_e2 v_0 : ℝ) (σ : Equiv.Perm α) : ℝ :=
  v_0 * ind1 σ +
  (v_e1 - v_0) * (indEdge a b σ + indEdge c d σ) +
  (v_e2 - v_0) * (indEdge a c σ + indEdge b d σ + indEdge a d σ + indEdge b c σ) +
  (v_m1 - 2 * v_e1 + v_0) * indPair a b c d σ +
  (v_m2 - 2 * v_e2 + v_0) * (indPair a c b d σ + indPair a d b c σ)

lemma eq_fiveCaseEval {α : Type} [DecidableEq α] {a b c d : α} (h : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : IsPM σ) {v_m1 v_m2 v_e1 v_e2 v_0 val : ℝ}
    (hm1 : σ a = b ∧ σ c = d → val = v_m1)
    (hm2 : (σ a = c ∧ σ b = d) ∨ (σ a = d ∧ σ b = c) → val = v_m2)
    (he1 : (σ a = b ∧ σ c ≠ d) ∨ (σ c = d ∧ σ a ≠ b) → val = v_e1)
    (he2 : (σ a = c ∧ σ b ≠ d) ∨ (σ b = d ∧ σ a ≠ c) ∨
           (σ a = d ∧ σ b ≠ c) ∨ (σ b = c ∧ σ a ≠ d) → val = v_e2)
    (h0 : σ a ≠ b ∧ σ c ≠ d ∧ σ a ≠ c ∧ σ b ≠ d ∧ σ a ≠ d ∧ σ b ≠ c → val = v_0) :
    val = fiveCaseEval a b c d v_m1 v_m2 v_e1 v_e2 v_0 σ := by
  unfold fiveCaseEval ind1 indEdge indPair
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h
  by_cases h1 : σ a = b
  · have hσb : σ b = a := (pm_eq_iff hσ).mp h1
    have h2 : σ a ≠ c := by rw [h1]; exact hbc
    have h3 : σ b ≠ d := by rw [hσb]; exact had
    have h4 : σ a ≠ d := by rw [h1]; exact hbd
    have h5 : σ b ≠ c := by rw [hσb]; exact hac
    by_cases hcd' : σ c = d
    · rw [hm1 ⟨h1, hcd'⟩, if_pos h1, if_pos hcd', if_neg h2, if_neg h3, if_neg h4, if_neg h5,
        if_pos ⟨h1, hcd'⟩, if_neg (fun p => h2 p.1), if_neg (fun p => h4 p.1)]; ring
    · rw [he1 (Or.inl ⟨h1, hcd'⟩), if_pos h1, if_neg hcd', if_neg h2, if_neg h3, if_neg h4,
        if_neg h5, if_neg (fun p => hcd' p.2), if_neg (fun p => h2 p.1),
        if_neg (fun p => h4 p.1)]; ring
  · by_cases h2 : σ a = c
    · have hσc : σ c = a := (pm_eq_iff hσ).mp h2
      have hcd' : σ c ≠ d := by rw [hσc]; exact had
      have h4 : σ a ≠ d := by rw [h2]; exact hcd
      have h5 : σ b ≠ c := fun h => hab (σ.injective (h2.trans h.symm))
      by_cases hbd' : σ b = d
      · rw [hm2 (Or.inl ⟨h2, hbd'⟩), if_neg h1, if_neg hcd', if_pos h2, if_pos hbd', if_neg h4,
          if_neg h5, if_neg (fun p => h1 p.1), if_pos ⟨h2, hbd'⟩, if_neg (fun p => h4 p.1)]; ring
      · rw [he2 (Or.inl ⟨h2, hbd'⟩), if_neg h1, if_neg hcd', if_pos h2, if_neg hbd', if_neg h4,
          if_neg h5, if_neg (fun p => h1 p.1), if_neg (fun p => hbd' p.2),
          if_neg (fun p => h4 p.1)]; ring
    · by_cases h4 : σ a = d
      · have hcd' : σ c ≠ d := fun h => hac (σ.injective (h4.trans h.symm))
        have h3 : σ b ≠ d := fun h => hab (σ.injective (h4.trans h.symm))
        by_cases hbc' : σ b = c
        · rw [hm2 (Or.inr ⟨h4, hbc'⟩), if_neg h1, if_neg hcd', if_neg h2, if_neg h3, if_pos h4,
            if_pos hbc', if_neg (fun p => h1 p.1), if_neg (fun p => h2 p.1),
            if_pos ⟨h4, hbc'⟩]; ring
        · rw [he2 (Or.inr (Or.inr (Or.inl ⟨h4, hbc'⟩))), if_neg h1, if_neg hcd', if_neg h2,
            if_neg h3, if_pos h4, if_neg hbc', if_neg (fun p => h1 p.1),
            if_neg (fun p => h2 p.1), if_neg (fun p => hbc' p.2)]; ring
      · by_cases hcd' : σ c = d
        · have hσd : σ d = c := (pm_eq_iff hσ).mp hcd'
          have h3 : σ b ≠ d := fun h => hbc (σ.injective (h.trans hcd'.symm))
          have h5 : σ b ≠ c := fun h => hbd (σ.injective (h.trans hσd.symm))
          rw [he1 (Or.inr ⟨hcd', h1⟩), if_neg h1, if_pos hcd', if_neg h2, if_neg h3, if_neg h4,
            if_neg h5, if_neg (fun p => h1 p.1), if_neg (fun p => h2 p.1),
            if_neg (fun p => h4 p.1)]; ring
        · by_cases h3 : σ b = d
          · have h5 : σ b ≠ c := by rw [h3]; exact hcd.symm
            rw [he2 (Or.inr (Or.inl ⟨h3, h2⟩)), if_neg h1, if_neg hcd', if_neg h2, if_pos h3,
              if_neg h4, if_neg h5, if_neg (fun p => h1 p.1), if_neg (fun p => h2 p.1),
              if_neg (fun p => h4 p.1)]; ring
          · by_cases h5 : σ b = c
            · rw [he2 (Or.inr (Or.inr (Or.inr ⟨h5, h4⟩))), if_neg h1, if_neg hcd', if_neg h2,
                if_neg h3, if_neg h4, if_pos h5, if_neg (fun p => h1 p.1),
                if_neg (fun p => h2 p.1), if_neg (fun p => h4 p.1)]; ring
            · rw [h0 ⟨h1, hcd', h2, h3, h4, h5⟩, if_neg h1, if_neg hcd', if_neg h2, if_neg h3,
                if_neg h4, if_neg h5, if_neg (fun p => h1 p.1), if_neg (fun p => h2 p.1),
                if_neg (fun p => h4 p.1)]; ring

/-- Subspace `S_0 = span {1}`. -/
noncomputable def S_0 (α : Type) [Fintype α] [DecidableEq α] : Submodule ℝ (HSpace α) :=
  Submodule.span ℝ {toH ind1}

/-- Subspace `S_le1 = span {1_{a,b} | a ≠ b}`. -/
noncomputable def S_le1 (α : Type) [Fintype α] [DecidableEq α] : Submodule ℝ (HSpace α) :=
  Submodule.span ℝ {v : HSpace α | ∃ a b : α, a ≠ b ∧ v = toH (indEdge a b)}

/-- Subspace `S_le2 = span {1_{a,b;c,d} | Distinct4 a b c d}`. -/
noncomputable def S_le2 (α : Type) [Fintype α] [DecidableEq α] : Submodule ℝ (HSpace α) :=
  Submodule.span ℝ {v : HSpace α | ∃ a b c d : α, Distinct4 a b c d ∧ v = toH (indPair a b c d)}

/-- Degree-1 subspace `S_1 = S_le1 ⊓ S_0ᗮ`. -/
noncomputable def S_1 (α : Type) [Fintype α] [DecidableEq α] : Submodule ℝ (HSpace α) :=
  S_le1 α ⊓ (S_0 α)ᗮ

/-- Degree-2 subspace `S_2 = S_le2 ⊓ S_le1ᗮ`. -/
noncomputable def S_2 (α : Type) [Fintype α] [DecidableEq α] : Submodule ℝ (HSpace α) :=
  S_le2 α ⊓ (S_le1 α)ᗮ

/-- Orthogonal projection onto `(S_le1 α)ᗮ`. -/
noncomputable def P_perp1 (α : Type) [Fintype α] [DecidableEq α] : HSpace α →L[ℝ] HSpace α :=
  ((S_le1 α)ᗮ).starProjection

/-- Subspace `U_minus ⊆ S_2` spanned by `P_perp1 (m1 + m2 + m3)`. -/
noncomputable def U_minus (α : Type) [Fintype α] [DecidableEq α] : Submodule ℝ (HSpace α) :=
  Submodule.span ℝ {v : HSpace α | ∃ a b c d : α, Distinct4 a b c d ∧
    v = P_perp1 α (toH (indPair a b c d) + toH (indPair a c b d) + toH (indPair a d b c))}

/-- Subspace `U_plus ⊆ S_2` spanned by `P_perp1 (m1 - m2)`. -/
noncomputable def U_plus (α : Type) [Fintype α] [DecidableEq α] : Submodule ℝ (HSpace α) :=
  Submodule.span ℝ {v : HSpace α | ∃ a b c d : α, Distinct4 a b c d ∧
    v = P_perp1 α (toH (indPair a b c d) - toH (indPair a c b d))}

lemma mem_S_le1_indEdge {α : Type} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    toH (indEdge a b) ∈ S_le1 α :=
  Submodule.subset_span ⟨a, b, hab, rfl⟩

lemma mem_S_le2_indPair {α : Type} [Fintype α] [DecidableEq α] {a b c d : α}
    (h : Distinct4 a b c d) : toH (indPair a b c d) ∈ S_le2 α :=
  Submodule.subset_span ⟨a, b, c, d, h, rfl⟩

lemma mem_S_le1_ind1 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) :
    toH ind1 ∈ S_le1 α := by
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have heq : toH ind1 = ∑ b ∈ Finset.univ.erase a, toH (indEdge a b) := by
    rw [← toH_sum, toH_eq_iff]
    intro σ hσ
    simp only [ind1, indEdge]
    have hmem : σ a ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨(mem_M_iff.mp hσ).2 a, Finset.mem_univ _⟩
    rw [Finset.sum_ite_eq, if_pos hmem]
  rw [heq]
  exact Submodule.sum_mem _ fun b hb => mem_S_le1_indEdge (Finset.mem_erase.mp hb).1.symm

lemma S_0_le_S_le1 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) : S_0 α ≤ S_le1 α := by
  rw [S_0, Submodule.span_singleton_le_iff_mem]
  exact mem_S_le1_ind1 hk hcard

lemma S_le1_le_S_le2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) : S_le1 α ≤ S_le2 α := by
  rw [S_le1, Submodule.span_le]
  rintro v ⟨a, b, hab, rfl⟩
  have hcard_er : ((Finset.univ.erase a).erase b).card = 2 * k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase a).erase b).card)
  rw [Finset.mem_erase, Finset.mem_erase] at hc
  have heq : toH (indEdge a b) =
      ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, toH (indPair a b c d) := by
    rw [← toH_sum, toH_eq_iff]
    intro σ hσ
    simp only [indEdge, indPair]
    by_cases hσa : σ a = b
    · rw [if_pos hσa]
      have hσPM : IsPM σ := mem_M_iff.mp hσ
      have hmem : σ c ∈ ((Finset.univ.erase a).erase b).erase c := by
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
        refine ⟨hσPM.2 c, ?_, ?_, Finset.mem_univ _⟩
        · intro h; exact hc.2.1 (σ.injective (h.trans hσa.symm))
        · intro h; exact hc.1 (σ.injective (h.trans ((pm_eq_iff hσPM).mp hσa).symm))
      have hcongr : ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
          (if σ a = b ∧ σ c = d then (1 : ℝ) else 0) =
          ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, (if σ c = d then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun d _ => by simp [hσa]
      rw [hcongr, Finset.sum_ite_eq, if_pos hmem]
    · rw [if_neg hσa]
      symm
      exact Finset.sum_eq_zero fun d _ => by simp [hσa]
  rw [heq]
  exact Submodule.sum_mem _ fun d hd => by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hd
    exact mem_S_le2_indPair ⟨hab, hc.2.1.symm, hd.2.2.1.symm, hc.1.symm, hd.2.1.symm, hd.1.symm⟩

lemma mem_S_0_perp_iff {α : Type} [Fintype α] [DecidableEq α] (x : HSpace α) :
    x ∈ (S_0 α)ᗮ ↔ ∑ σ ∈ M α, ofH x σ = 0 := by
  rw [S_0, Submodule.mem_orthogonal]
  constructor
  · intro h
    have h1 := h (toH ind1) (Submodule.subset_span (Set.mem_singleton _))
    rw [inner_eq_innerM] at h1
    unfold innerM at h1
    have h2 : ∑ σ ∈ M α, ofH (toH ind1) σ * ofH x σ = ∑ σ ∈ M α, ofH x σ :=
      Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH _ hσ]; simp [ind1]
    rwa [h2] at h1
  · intro h y hy
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    rw [inner_smul_left, inner_eq_innerM]
    unfold innerM
    have h2 : ∑ σ ∈ M α, ofH (toH ind1) σ * ofH x σ = ∑ σ ∈ M α, ofH x σ :=
      Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH _ hσ]; simp [ind1]
    rw [h2, h, mul_zero]

lemma mem_S_le1_perp_iff {α : Type} [Fintype α] [DecidableEq α] (x : HSpace α) :
    x ∈ (S_le1 α)ᗮ ↔ ∀ a b : α, a ≠ b → ∑ σ ∈ (M α).filter (fun σ => σ a = b), ofH x σ = 0 := by
  rw [S_le1, Submodule.mem_orthogonal]
  constructor
  · intro h a b hab
    have h1 := h (toH (indEdge a b)) (Submodule.subset_span ⟨a, b, hab, rfl⟩)
    rw [inner_eq_innerM] at h1
    unfold innerM at h1
    have h2 : ∑ σ ∈ M α, ofH (toH (indEdge a b)) σ * ofH x σ =
        ∑ σ ∈ (M α).filter (fun σ => σ a = b), ofH x σ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH _ hσ]; simp [indEdge]
    rwa [h2] at h1
  · intro h y hy
    refine Submodule.span_induction (p := fun y _ => inner ℝ y x = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, b, hab, rfl⟩
      rw [inner_eq_innerM]
      unfold innerM
      have h2 : ∑ σ ∈ M α, ofH (toH (indEdge a b)) σ * ofH x σ =
          ∑ σ ∈ (M α).filter (fun σ => σ a = b), ofH x σ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH _ hσ]; simp [indEdge]
      rw [h2, h a b hab]
    · simp
    · intro y₁ y₂ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro c y _ h1; rw [inner_smul_left, h1, mul_zero]

lemma mem_S_le2_perp_iff {α : Type} [Fintype α] [DecidableEq α] (x : HSpace α) :
    x ∈ (S_le2 α)ᗮ ↔
      ∀ a b c d : α, Distinct4 a b c d →
        ∑ σ ∈ (M α).filter (fun σ => σ a = b ∧ σ c = d), ofH x σ = 0 := by
  rw [S_le2, Submodule.mem_orthogonal]
  constructor
  · intro h a b c d h4
    have h1 := h (toH (indPair a b c d)) (Submodule.subset_span ⟨a, b, c, d, h4, rfl⟩)
    rw [inner_eq_innerM] at h1
    unfold innerM at h1
    have h2 : ∑ σ ∈ M α, ofH (toH (indPair a b c d)) σ * ofH x σ =
        ∑ σ ∈ (M α).filter (fun σ => σ a = b ∧ σ c = d), ofH x σ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH _ hσ]; simp [indPair]
    rwa [h2] at h1
  · intro h y hy
    refine Submodule.span_induction (p := fun y _ => inner ℝ y x = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, b, c, d, h4, rfl⟩
      rw [inner_eq_innerM]
      unfold innerM
      have h2 : ∑ σ ∈ M α, ofH (toH (indPair a b c d)) σ * ofH x σ =
          ∑ σ ∈ (M α).filter (fun σ => σ a = b ∧ σ c = d), ofH x σ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH _ hσ]; simp [indPair]
      rw [h2, h a b c d h4]
    · simp
    · intro y₁ y₂ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro c y _ h1; rw [inner_smul_left, h1, mul_zero]

/-- Crucial fiber restriction lemma: if `x ∈ (S_le2 α)ᗮ`, then for every `a ≠ b`,
its restriction `toH (resVec hab (ofH x))` lies in `(S_le1 (Sub2 α a b))ᗮ`. -/
lemma resVec_mem_S_le1_perp {α : Type} [Fintype α] [DecidableEq α]
    {x : HSpace α} (hx : x ∈ (S_le2 α)ᗮ) {a b : α} (hab : a ≠ b) :
    toH (resVec hab (ofH x)) ∈ (S_le1 (Sub2 α a b))ᗮ := by
  rw [mem_S_le1_perp_iff]
  intro c d hcd
  have h4 : Distinct4 a b c.1 d.1 :=
    ⟨hab, c.2.1.symm, d.2.1.symm, c.2.2.symm, d.2.2.symm, fun h => hcd (Subtype.ext h)⟩
  have hsum := (mem_S_le2_perp_iff x).mp hx a b c.1 d.1 h4
  have heq : ∑ ρ ∈ (M (Sub2 α a b)).filter (fun ρ => ρ c = d), ofH (toH (resVec hab (ofH x))) ρ =
      ∑ σ ∈ (M α).filter (fun σ => σ a = b ∧ σ c.1 = d.1), ofH x σ := by
    have hfilt : (M α).filter (fun σ => σ a = b ∧ σ c.1 = d.1) =
        ((M α).filter (fun σ => σ a = b)).filter (fun σ => σ c.1 = d.1) := by
      ext σ; simp [Finset.mem_filter, and_assoc]
    conv_rhs => rw [hfilt, Finset.sum_filter, sum_fiber_eq_sum_sub2 hab]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [ofH_toH _ hρ, resVec, extend2_apply_sub]
    have hiff : (ρ c).1 = d.1 ↔ ρ c = d := Subtype.ext_iff.symm
    simp [hiff]
  rw [heq, hsum]

lemma P_perp1_apply_mem {α : Type} [Fintype α] [DecidableEq α] (x : HSpace α) :
    P_perp1 α x ∈ (S_le1 α)ᗮ :=
  Submodule.starProjection_apply_mem _ x

lemma P_perp1_eq_self {α : Type} [Fintype α] [DecidableEq α] {x : HSpace α}
    (hx : x ∈ (S_le1 α)ᗮ) : P_perp1 α x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

lemma P_perp1_eq_zero {α : Type} [Fintype α] [DecidableEq α] {x : HSpace α}
    (hx : x ∈ S_le1 α) : P_perp1 α x = 0 := by
  have horth : x ∈ ((S_le1 α)ᗮ)ᗮ := (Submodule.le_orthogonal_orthogonal _) hx
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr horth

lemma P_perp1_sub_mem {α : Type} [Fintype α] [DecidableEq α] (x : HSpace α) :
    x - P_perp1 α x ∈ S_le1 α := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := (S_le1 α)ᗮ) x
  rwa [Submodule.orthogonal_orthogonal] at h

lemma U_minus_le_S_2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) : U_minus α ≤ S_2 α := by
  rw [U_minus, Submodule.span_le]
  rintro _ ⟨a, b, c, d, h4, rfl⟩
  refine ⟨?_, P_perp1_apply_mem _⟩
  set w := toH (indPair a b c d) + toH (indPair a c b d) + toH (indPair a d b c)
  have hw : w ∈ S_le2 α :=
    Submodule.add_mem _ (Submodule.add_mem _ (mem_S_le2_indPair h4)
      (mem_S_le2_indPair (distinct4_perm2 h4))) (mem_S_le2_indPair (distinct4_perm3 h4))
  have hsub : w - P_perp1 α w ∈ S_le2 α := S_le1_le_S_le2 hk hcard (P_perp1_sub_mem w)
  have : P_perp1 α w = w - (w - P_perp1 α w) := by abel
  rw [this]
  exact Submodule.sub_mem _ hw hsub

lemma U_plus_le_S_2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) : U_plus α ≤ S_2 α := by
  rw [U_plus, Submodule.span_le]
  rintro _ ⟨a, b, c, d, h4, rfl⟩
  refine ⟨?_, P_perp1_apply_mem _⟩
  set w := toH (indPair a b c d) - toH (indPair a c b d)
  have hw : w ∈ S_le2 α :=
    Submodule.sub_mem _ (mem_S_le2_indPair h4) (mem_S_le2_indPair (distinct4_perm2 h4))
  have hsub : w - P_perp1 α w ∈ S_le2 α := S_le1_le_S_le2 hk hcard (P_perp1_sub_mem w)
  have : P_perp1 α w = w - (w - P_perp1 α w) := by abel
  rw [this]
  exact Submodule.sub_mem _ hw hsub

lemma S_2_eq_U_minus_sup_U_plus {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) :
    S_2 α = U_minus α ⊔ U_plus α := by
  refine le_antisymm ?_ (sup_le (U_minus_le_S_2 hk hcard) (U_plus_le_S_2 hk hcard))
  intro u hu
  rw [← P_perp1_eq_self hu.2]
  refine Submodule.span_induction (p := fun y _ => P_perp1 α y ∈ U_minus α ⊔ U_plus α)
    ?_ ?_ ?_ ?_ hu.1
  · rintro _ ⟨a, b, c, d, h4, rfl⟩
    have hm : P_perp1 α (toH (indPair a b c d) + toH (indPair a c b d) + toH (indPair a d b c)) ∈
        U_minus α ⊔ U_plus α :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨a, b, c, d, h4, rfl⟩)
    have hp1 : P_perp1 α (toH (indPair a b c d) - toH (indPair a c b d)) ∈ U_minus α ⊔ U_plus α :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨a, b, c, d, h4, rfl⟩)
    have hp2 : P_perp1 α (toH (indPair a b c d) - toH (indPair a d b c)) ∈ U_minus α ⊔ U_plus α := by
      have h4' : Distinct4 a b d c := ⟨h4.1, h4.2.2.1, h4.2.1, h4.2.2.2.2.1, h4.2.2.2.1, h4.2.2.2.2.2.symm⟩
      have hgen : P_perp1 α (toH (indPair a b d c) - toH (indPair a d b c)) ∈ U_minus α ⊔ U_plus α :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨a, b, d, c, h4', rfl⟩)
      rwa [← toH_indPair_swap_right a b c d] at hgen
    have hsum : (3 : ℝ) • P_perp1 α (toH (indPair a b c d)) =
        P_perp1 α (toH (indPair a b c d) + toH (indPair a c b d) + toH (indPair a d b c)) +
        P_perp1 α (toH (indPair a b c d) - toH (indPair a c b d)) +
        P_perp1 α (toH (indPair a b c d) - toH (indPair a d b c)) := by
      simp only [map_add, map_sub]; module
    have hmem3 : (3 : ℝ) • P_perp1 α (toH (indPair a b c d)) ∈ U_minus α ⊔ U_plus α := by
      rw [hsum]; exact Submodule.add_mem _ (Submodule.add_mem _ hm hp1) hp2
    have hsmul := Submodule.smul_mem _ ((1 / 3 : ℝ)) hmem3
    simpa [smul_smul] using hsmul
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Master subspace-invariance & degree-2 eigenvalue lemma for any symmetric kernel `K`. -/
lemma opH_degree2_master {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k)
    {K : Equiv.Perm α → Equiv.Perm α → ℝ}
    (hK : ∀ σ ∈ M α, ∀ τ ∈ M α, K σ τ = K τ σ)
    (hK1 : ∀ a b : α, a ≠ b → opH K (toH (indEdge a b)) ∈ S_le1 α)
    {c₁ c₂ : ℝ}
    (hK2 : ∀ a b c d : α, Distinct4 a b c d →
      opH K (toH (indPair a b c d)) -
        (c₁ • toH (indPair a b c d) + c₂ • (toH (indPair a c b d) + toH (indPair a d b c))) ∈ S_le1 α) :
    (∀ x ∈ (S_le1 α)ᗮ, opH K x ∈ (S_le1 α)ᗮ) ∧
    (∀ x ∈ (S_le2 α)ᗮ, opH K x ∈ (S_le2 α)ᗮ) ∧
    (∀ x ∈ U_minus α, opH K x = (c₁ + 2 * c₂) • x) ∧
    (∀ x ∈ U_plus α, opH K x = (c₁ - c₂) • x) := by
  have hS1_inv : ∀ y ∈ S_le1 α, opH K y ∈ S_le1 α := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => opH K y ∈ S_le1 α) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, b, hab, rfl⟩; exact hK1 a b hab
    · simp
    · intro y₁ y₂ _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
    · intro c y _ h1; rw [map_smul]; exact Submodule.smul_mem _ c h1
  have hS1_perp : ∀ x ∈ (S_le1 α)ᗮ, opH K x ∈ (S_le1 α)ᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    rw [← opH_isSymm hK]
    exact hx (opH K y) (hS1_inv y hy)
  have hS2_inv : ∀ y ∈ S_le2 α, opH K y ∈ S_le2 α := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => opH K y ∈ S_le2 α) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, b, c, d, h4, rfl⟩
      have hdiff : opH K (toH (indPair a b c d)) -
          (c₁ • toH (indPair a b c d) + c₂ • (toH (indPair a c b d) + toH (indPair a d b c))) ∈ S_le2 α :=
        S_le1_le_S_le2 hk hcard (hK2 a b c d h4)
      have hlin : c₁ • toH (indPair a b c d) +
          c₂ • (toH (indPair a c b d) + toH (indPair a d b c)) ∈ S_le2 α :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_S_le2_indPair h4))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (mem_S_le2_indPair (distinct4_perm2 h4))
            (mem_S_le2_indPair (distinct4_perm3 h4))))
      have heq := Submodule.add_mem _ hdiff hlin
      simpa using heq
    · simp
    · intro y₁ y₂ _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
    · intro c y _ h1; rw [map_smul]; exact Submodule.smul_mem _ c h1
  have hS2_perp : ∀ x ∈ (S_le2 α)ᗮ, opH K x ∈ (S_le2 α)ᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    rw [← opH_isSymm hK]
    exact hx (opH K y) (hS2_inv y hy)
  have hcomm : ∀ x : HSpace α, opH K (P_perp1 α x) = P_perp1 α (opH K x) := by
    intro x
    have hsplit : x = P_perp1 α x + (x - P_perp1 α x) := by abel
    conv_rhs => rw [hsplit]
    rw [map_add, map_add, P_perp1_eq_self (hS1_perp _ (P_perp1_apply_mem x)),
      P_perp1_eq_zero (hS1_inv _ (P_perp1_sub_mem x)), add_zero]
  have hP_m : ∀ a b c d : α, Distinct4 a b c d →
      opH K (P_perp1 α (toH (indPair a b c d))) =
        c₁ • P_perp1 α (toH (indPair a b c d)) +
        c₂ • (P_perp1 α (toH (indPair a c b d)) + P_perp1 α (toH (indPair a d b c))) := by
    intro a b c d h4
    rw [hcomm]
    have hzero := P_perp1_eq_zero (hK2 a b c d h4)
    simp only [map_sub, map_add, map_smul] at hzero
    exact sub_eq_zero.mp hzero
  have hUm : ∀ x ∈ U_minus α, opH K x = (c₁ + 2 * c₂) • x := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => opH K x = (c₁ + 2 * c₂) • x) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, b, c, d, h4, rfl⟩
      simp only [map_add]
      rw [hP_m a b c d h4, hP_m a c b d (distinct4_perm2 h4), hP_m a d b c (distinct4_perm3 h4)]
      have e1 : toH (indPair a b d c) = toH (indPair a b c d) := toH_indPair_swap_right a b d c
      have e2 : toH (indPair a d c b) = toH (indPair a d b c) := toH_indPair_swap_right a d c b
      have e3 : toH (indPair a c d b) = toH (indPair a c b d) := toH_indPair_swap_right a c d b
      rw [e1, e2, e3]; module
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
    · intro r x _ hx; rw [map_smul, hx, smul_comm]
  have hUp : ∀ x ∈ U_plus α, opH K x = (c₁ - c₂) • x := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => opH K x = (c₁ - c₂) • x) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, b, c, d, h4, rfl⟩
      simp only [map_sub]
      rw [hP_m a b c d h4, hP_m a c b d (distinct4_perm2 h4)]
      have e2 : toH (indPair a d c b) = toH (indPair a d b c) := toH_indPair_swap_right a d c b
      rw [e2]; module
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, smul_add]
    · intro r x _ hx; rw [map_smul, hx, smul_comm]
  exact ⟨hS1_perp, hS2_perp, hUm, hUp⟩

/-- Exact degree-1 formula for `A_full` (`k ≥ 2`). -/
lemma applyK_A_full_indEdge {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) {a b : α} (hab : a ≠ b)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK A_full (indEdge a b) σ =
      (Nat.doubleFactorial (2 * k - 4) : ℝ) * (ind1 σ - indEdge a b σ) := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hfilt : applyK A_full (indEdge a b) σ =
      ∑ τ ∈ (M α).filter (fun τ => τ a = b), A_full σ τ := by
    unfold applyK indEdge
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  rw [hfilt]
  by_cases hσa : σ a = b
  · simp only [ind1, indEdge, hσa, ↓reduceIte, sub_self, mul_zero]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rw [Finset.mem_filter] at hτ
    simp [A_full, not_isSingleCycle_of_common_edge hk hcard hσPM (mem_M_iff.mp hτ.1)
      (hσa.trans hτ.2.symm)]
  · simp only [ind1, indEdge, hσa, ↓reduceIte, sub_zero, mul_one]
    let ρ := swapStep σ a b
    have hρM : ρ ∈ M α := mem_M_iff.mpr (isPM_swapStep hσPM a b)
    have hρa : ρ a = b := swapStep_apply_self hσPM hab.symm
    have hcongr : ∀ τ ∈ (M α).filter (fun τ => τ a = b), A_full σ τ = A_sub a ρ τ := by
      intro τ hτ
      rw [Finset.mem_filter] at hτ
      rw [A_full_eq_T_v_mul_A_sub hk hcard a hσ hτ.1]
      rw [Finset.sum_eq_single ρ]
      · have hT : T_v a σ ρ = 1 := by simp [T_v, hρa, hσa, ρ]
        rw [hT, one_mul]
      · intro η _ hηρ
        by_cases hηa : η a = b
        · have : T_v a σ η = 0 := by
            simp only [T_v, hηa, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
            intro _; exact hηρ
          simp [this]
        · have : A_sub a η τ = 0 := by simp [A_sub, hτ.2, hηa]
          simp [this]
      · intro h; exact (h hρM).elim
    rw [Finset.sum_congr rfl hcongr]
    have hfull : ∑ τ ∈ (M α).filter (fun τ => τ a = b), A_sub a ρ τ = ∑ τ ∈ M α, A_sub a ρ τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : τ a = b
      · simp [h]
      · have : A_sub a ρ τ = 0 := by simp [A_sub, hρa, Ne.symm h]
        simp [h, this]
    rw [hfull]
    exact sum_A_sub hk hcard a hρM

/-- Exact degree-1 formula for `A_k1` (`k ≥ 3`). -/
lemma applyK_A_k1_indEdge {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) {a b : α} (hab : a ≠ b)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK A_k1 (indEdge a b) σ =
      ((k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 6) : ℝ) * ind1 σ +
      (1 / 2 : ℝ) * (Nat.doubleFactorial (2 * k - 4) : ℝ) * indEdge a b σ := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hsplit : applyK A_k1 (indEdge a b) σ =
      (1 / 2 : ℝ) * ∑ v : α, ∑ τ ∈ (M α).filter (fun τ => τ a = b), A_sub v σ τ := by
    unfold applyK A_k1 indEdge
    have h1 : ∀ τ ∈ M α,
        ((1 / 2 : ℝ) * ∑ v : α, A_sub v σ τ) * (if τ a = b then 1 else 0) =
          (1 / 2 : ℝ) * ∑ v : α, if τ a = b then A_sub v σ τ else 0 := by
      intro τ _
      by_cases h : τ a = b <;> simp [h]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter ..).symm
  rw [hsplit]
  have hv_a : ∑ τ ∈ (M α).filter (fun τ => τ a = b), A_sub a σ τ =
      if σ a = b then (Nat.doubleFactorial (2 * k - 4) : ℝ) else 0 := by
    by_cases hσa : σ a = b
    · rw [if_pos hσa]
      have hfull : ∑ τ ∈ (M α).filter (fun τ => τ a = b), A_sub a σ τ = ∑ τ ∈ M α, A_sub a σ τ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases h : τ a = b
        · simp [h]
        · have : A_sub a σ τ = 0 := by simp [A_sub, hσa, Ne.symm h]
          simp [h, this]
      rw [hfull]; exact sum_A_sub (by omega) hcard a hσ
    · rw [if_neg hσa]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      rw [Finset.mem_filter] at hτ
      simp [A_sub, hτ.2, hσa]
  have hv_b : ∑ τ ∈ (M α).filter (fun τ => τ a = b), A_sub b σ τ =
      if σ a = b then (Nat.doubleFactorial (2 * k - 4) : ℝ) else 0 := by
    have hfilt_comm : (M α).filter (fun τ => τ a = b) = (M α).filter (fun τ => τ b = a) := by
      ext τ; simp only [Finset.mem_filter, mem_M_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (pm_eq_iff h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (pm_eq_iff h1).mp h2⟩⟩
    rw [hfilt_comm]
    by_cases hσa : σ a = b
    · have hσb : σ b = a := (pm_eq_iff hσPM).mp hσa
      rw [if_pos hσa]
      have hfull : ∑ τ ∈ (M α).filter (fun τ => τ b = a), A_sub b σ τ = ∑ τ ∈ M α, A_sub b σ τ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases h : τ b = a
        · simp [h]
        · have : A_sub b σ τ = 0 := by simp [A_sub, hσb, Ne.symm h]
          simp [h, this]
      rw [hfull]; exact sum_A_sub (by omega) hcard b hσ
    · have hσb : σ b ≠ a := fun h => hσa ((pm_eq_iff hσPM).mp h)
      rw [if_neg hσa]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      rw [Finset.mem_filter] at hτ
      simp [A_sub, hτ.2, hσb]
  have hv_other : ∀ v ∈ (Finset.univ.erase a).erase b,
      ∑ τ ∈ (M α).filter (fun τ => τ a = b), A_sub v σ τ =
        if σ v ≠ a ∧ σ v ≠ b ∧ σ a ≠ b then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0 := by
    intro v hv
    rw [Finset.mem_erase, Finset.mem_erase] at hv
    set w := σ v with hw
    have hvw : v ≠ w := (hσPM.2 v).symm
    by_cases hwa : w = a
    · have hneg : ¬ (w ≠ a ∧ w ≠ b ∧ σ a ≠ b) := fun h => h.1 hwa
      rw [if_neg hneg]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      rw [Finset.mem_filter] at hτ
      have hne : σ v ≠ τ v := by
        intro heq
        have hτb : τ a = b := hτ.2
        have hτv : τ v = a := heq.symm.trans (hw.symm.trans hwa)
        have h1 : τ a = v := (pm_eq_iff (mem_M_iff.mp hτ.1)).mp hτv
        exact hv.1 (h1.symm.trans hτb)
      simp [A_sub, hne]
    · by_cases hwb : w = b
      · have hneg : ¬ (w ≠ a ∧ w ≠ b ∧ σ a ≠ b) := fun h => h.2.1 hwb
        rw [if_neg hneg]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        rw [Finset.mem_filter] at hτ
        have hne : σ v ≠ τ v := by
          intro heq
          have hτa : τ b = a := (pm_eq_iff (mem_M_iff.mp hτ.1)).mp hτ.2
          have hτv : τ v = b := heq.symm.trans (hw.symm.trans hwb)
          have h1 : τ b = v := (pm_eq_iff (mem_M_iff.mp hτ.1)).mp hτv
          exact hv.2.1 (h1.symm.trans hτa)
        simp [A_sub, hne]
      · have haSub : a ≠ v ∧ a ≠ w := ⟨hv.2.1.symm, Ne.symm hwa⟩
        have hbSub : b ≠ v ∧ b ≠ w := ⟨hv.1.symm, Ne.symm hwb⟩
        let a' : Sub2 α v w := ⟨a, haSub⟩
        let b' : Sub2 α v w := ⟨b, hbSub⟩
        have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
        have hfilt2 : ∑ τ ∈ (M α).filter (fun τ => τ a = b), A_sub v σ τ =
            ∑ τ ∈ (M α).filter (fun τ => τ v = w), (if τ a = b then A_sub v σ τ else 0) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun τ _ => ?_
          by_cases h1 : τ a = b <;> by_cases h2 : τ v = w
          · simp [h1, h2]
          · have : A_sub v σ τ = 0 := by simp [A_sub, hw.symm, Ne.symm h2]
            simp [h1, h2, this]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [hfilt2, sum_fiber_eq_sum_sub2 hvw]
        have hσext : σ = extend2 hvw (restrict2 σ hσPM hw.symm) :=
          (extend2_restrict2 σ hσPM hw.symm hvw).symm
        have hcongr : ∑ ρ ∈ M (Sub2 α v w), (if extend2 hvw ρ a = b then A_sub v σ (extend2 hvw ρ) else 0) =
            applyK A_full (indEdge a' b') (restrict2 σ hσPM hw.symm) := by
          unfold applyK indEdge
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          have hsub_eq : A_sub v σ (extend2 hvw ρ) = A_full (restrict2 σ hσPM hw.symm) ρ := by
            conv_lhs => rw [hσext]
            exact A_sub_extend2 hvw (isPM_restrict2 σ hσPM hw.symm) (mem_M_iff.mp hρ)
          have happ : extend2 hvw ρ a = b ↔ ρ a' = b' := by
            change extend2 hvw ρ a'.1 = b'.1 ↔ ρ a' = b'
            rw [extend2_apply_sub]
            exact Subtype.ext_iff.symm
          rw [hsub_eq]
          by_cases h : ρ a' = b' <;> simp [happ, h]
        rw [hcongr]
        have hcard' : Fintype.card (Sub2 α v w) = 2 * (k - 1) :=
          card_sub2 (by omega) hvw
        rw [applyK_A_full_indEdge (k := k - 1) (by omega) hcard' hab'
          (mem_M_iff.mpr (isPM_restrict2 σ hσPM hw.symm))]
        have hidx : 2 * (k - 1) - 4 = 2 * k - 6 := by omega
        have hσeq : restrict2 σ hσPM hw.symm a' = b' ↔ σ a = b := Subtype.ext_iff
        rw [hidx]
        by_cases hσa : σ a = b
        · simp [ind1, indEdge, hσeq, hσa]
        · simp [ind1, indEdge, hσeq, hσa, hwa, hwb]
  have hb_er : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb_er,
    hv_a, hv_b, Finset.sum_congr rfl hv_other]
  by_cases hσa : σ a = b
  · have hzero_sum : ∑ v ∈ (Finset.univ.erase a).erase b,
        (if σ v ≠ a ∧ σ v ≠ b ∧ σ a ≠ b then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [hσa]
    rw [hzero_sum]
    simp only [hσa, ↓reduceIte, add_zero, ind1, indEdge]
    have hdf : (Nat.doubleFactorial (2 * k - 4) : ℝ) =
        (2 * (k : ℝ) - 4) * (Nat.doubleFactorial (2 * k - 6) : ℝ) := by
      have hnat : Nat.doubleFactorial (2 * k - 4) = (2 * k - 4) * Nat.doubleFactorial (2 * k - 6) := by
        have h1 : 2 * k - 4 = (2 * k - 6) + 2 := by omega
        rw [h1, Nat.doubleFactorial_add_two]
      have hsub : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hnat, Nat.cast_mul, hsub]
    rw [hdf]; ring
  · have hcongr_sum : ∑ v ∈ (Finset.univ.erase a).erase b,
        (if σ v ≠ a ∧ σ v ≠ b ∧ σ a ≠ b then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0) =
        ∑ v ∈ (Finset.univ.erase a).erase b,
          (if σ v ≠ a ∧ σ v ≠ b then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0) :=
      Finset.sum_congr rfl fun v _ => by simp [hσa]
    rw [hcongr_sum]
    simp only [hσa, ↓reduceIte, zero_add, ind1, indEdge, mul_zero, add_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq : ((Finset.univ.erase a).erase b).filter (fun v : α => σ v ≠ a ∧ σ v ≠ b) =
        (((Finset.univ.erase a).erase b).erase (σ a)).erase (σ b) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      have e1 : σ v ≠ a ↔ v ≠ σ a := by
        rw [not_iff_not, eq_comm (a := v)]; exact pm_eq_iff hσPM
      have e2 : σ v ≠ b ↔ v ≠ σ b := by
        rw [not_iff_not, eq_comm (a := v)]; exact pm_eq_iff hσPM
      tauto
    rw [hfilt_eq]
    have h1 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    have h2 : σ a ∈ (Finset.univ.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hσa, Finset.mem_erase.mpr ⟨hσPM.2 a, Finset.mem_univ _⟩⟩
    have h3 : σ b ∈ ((Finset.univ.erase a).erase b).erase (σ a) := by
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => hab (σ.injective h.symm), hσPM.2 b,
        fun h => hσa ((pm_eq_iff hσPM).mp h), Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
    have hnat : 2 * k - 1 - 1 - 1 - 1 = 2 * k - 4 := by omega
    rw [hnat, Nat.cast_sub (by omega)]
    push_cast; ring

/-- Exact degree-2 formula for `A_full` (`k ≥ 3`). -/
lemma applyK_A_full_indPair {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d : α} (h4 : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK A_full (indPair a b c d) σ =
      fiveCaseEval a b c d 0 0 0
        (Nat.doubleFactorial (2 * k - 6) : ℝ) (Nat.doubleFactorial (2 * k - 6) : ℝ) σ := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hfilt : applyK A_full (indPair a b c d) σ =
      ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_full σ τ := by
    unfold applyK indPair
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  have hzero_ab : σ a = b → applyK A_full (indPair a b c d) σ = 0 := by
    intro hσa
    rw [hfilt]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rw [Finset.mem_filter] at hτ
    simp [A_full, not_isSingleCycle_of_common_edge (by omega) hcard hσPM (mem_M_iff.mp hτ.1)
      (hσa.trans hτ.2.1.symm)]
  have hzero_cd : σ c = d → applyK A_full (indPair a b c d) σ = 0 := by
    intro hσc
    rw [hfilt]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rw [Finset.mem_filter] at hτ
    simp [A_full, not_isSingleCycle_of_common_edge (by omega) hcard hσPM (mem_M_iff.mp hτ.1)
      (hσc.trans hτ.2.2.symm)]
  have hmain : σ a ≠ b →
      applyK A_full (indPair a b c d) σ =
        if swapStep σ a b c = d then 0 else (Nat.doubleFactorial (2 * k - 6) : ℝ) := by
    intro hσa
    rw [hfilt]
    let ρ := swapStep σ a b
    have hρM : ρ ∈ M α := mem_M_iff.mpr (isPM_swapStep hσPM a b)
    have hρPM : IsPM ρ := mem_M_iff.mp hρM
    have hρa : ρ a = b := swapStep_apply_self hσPM h4.1.symm
    have hcongr : ∀ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_full σ τ = A_sub a ρ τ := by
      intro τ hτ
      rw [Finset.mem_filter] at hτ
      rw [A_full_eq_T_v_mul_A_sub (by omega) hcard a hσ hτ.1, Finset.sum_eq_single ρ]
      · have hT : T_v a σ ρ = 1 := by simp [T_v, hρa, hσa, ρ]
        rw [hT, one_mul]
      · intro η _ hηρ
        by_cases hηa : η a = b
        · have : T_v a σ η = 0 := by
            simp only [T_v, hηa, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
            intro _; exact hηρ
          simp [this]
        · have : A_sub a η τ = 0 := by simp [A_sub, hτ.2.1, hηa]
          simp [this]
      · intro h; exact (h hρM).elim
    rw [Finset.sum_congr rfl hcongr]
    have hsplit : (M α).filter (fun τ => τ a = b ∧ τ c = d) =
        ((M α).filter (fun τ => τ a = b)).filter (fun τ => τ c = d) := by
      ext τ; simp [Finset.mem_filter, and_assoc]
    rw [hsplit, Finset.sum_filter, sum_fiber_eq_sum_sub2 h4.1]
    let c' : Sub2 α a b := ⟨c, h4.2.1.symm, h4.2.2.2.1.symm⟩
    let d' : Sub2 α a b := ⟨d, h4.2.2.1.symm, h4.2.2.2.2.1.symm⟩
    have hcd' : c' ≠ d' := fun h => h4.2.2.2.2.2 (congrArg Subtype.val h)
    have hρext : ρ = extend2 h4.1 (restrict2 ρ hρPM hρa) :=
      (extend2_restrict2 ρ hρPM hρa h4.1).symm
    have hcongr2 : ∑ π ∈ M (Sub2 α a b),
        (if extend2 h4.1 π c = d then A_sub a ρ (extend2 h4.1 π) else 0) =
        applyK A_full (indEdge c' d') (restrict2 ρ hρPM hρa) := by
      unfold applyK indEdge
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hsub_eq : A_sub a ρ (extend2 h4.1 π) = A_full (restrict2 ρ hρPM hρa) π := by
        conv_lhs => rw [hρext]
        exact A_sub_extend2 h4.1 (isPM_restrict2 ρ hρPM hρa) (mem_M_iff.mp hπ)
      have happ : extend2 h4.1 π c = d ↔ π c' = d' := by
        change extend2 h4.1 π c'.1 = d'.1 ↔ π c' = d'
        rw [extend2_apply_sub]; exact Subtype.ext_iff.symm
      rw [hsub_eq]
      by_cases h : π c' = d' <;> simp [happ, h]
    rw [hcongr2]
    have hcard' : Fintype.card (Sub2 α a b) = 2 * (k - 1) := card_sub2 (by omega) h4.1
    rw [applyK_A_full_indEdge (k := k - 1) (by omega) hcard' hcd'
      (mem_M_iff.mpr (isPM_restrict2 ρ hρPM hρa))]
    have hidx : 2 * (k - 1) - 4 = 2 * k - 6 := by omega
    have hρcd : restrict2 ρ hρPM hρa c' = d' ↔ ρ c = d := Subtype.ext_iff
    rw [hidx]
    by_cases h : ρ c = d <;> simp [ind1, indEdge, hρcd, h, ρ]
  refine eq_fiveCaseEval h4 hσPM ?_ ?_ ?_ ?_ ?_
  · rintro ⟨h1, _⟩; exact hzero_ab h1
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.1.symm
      rw [hmain hσa]
      have hρc : swapStep σ a b c = d := by rw [← h1, swapStep_apply_old hσPM h4.1.symm, h2]
      simp [hρc]
    · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.2.1.symm
      rw [hmain hσa]
      have hρd : swapStep σ a b d = c := by rw [← h1, swapStep_apply_old hσPM h4.1.symm, h2]
      have hρc : swapStep σ a b c = d := (pm_eq_iff (isPM_swapStep hσPM a b)).mp hρd
      simp [hρc]
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hzero_ab h1
    · exact hzero_cd h1
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.1.symm
      rw [hmain hσa]
      have hρc : swapStep σ a b c ≠ d := by rw [← h1, swapStep_apply_old hσPM h4.1.symm]; exact h2
      simp [hρc]
    · have hσa : σ a ≠ b := fun h => h4.2.2.1 ((pm_eq_iff hσPM).mp h |>.symm.trans h1)
      rw [hmain hσa]
      have hρd : swapStep σ a b d ≠ c := by
        rw [← h1, swapStep_apply_partner hσPM h4.1.symm]; exact h2
      have hρc : swapStep σ a b c ≠ d := fun h => hρd ((pm_eq_iff (isPM_swapStep hσPM a b)).mp h)
      simp [hρc]
    · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.2.1.symm
      rw [hmain hσa]
      have hρd : swapStep σ a b d ≠ c := by rw [← h1, swapStep_apply_old hσPM h4.1.symm]; exact h2
      have hρc : swapStep σ a b c ≠ d := fun h => hρd ((pm_eq_iff (isPM_swapStep hσPM a b)).mp h)
      simp [hρc]
    · have hσa : σ a ≠ b := fun h => h4.2.1 ((pm_eq_iff hσPM).mp h |>.symm.trans h1)
      rw [hmain hσa]
      have hρc : swapStep σ a b c ≠ d := by
        rw [← h1, swapStep_apply_partner hσPM h4.1.symm]
        exact fun h => h2 h
      simp [hρc]
  · rintro ⟨h1, h2, h3, h5, h6, h7⟩
    rw [hmain h1]
    have hρc : swapStep σ a b c = σ c :=
      swapStep_apply_other hσPM h4.2.1.symm (Ne.symm h3) h4.2.2.2.1.symm (Ne.symm h7)
    simp [hρc, h2]

/-- `A_sub` depends only on the unordered edge `{a, b}` when `τ a = b`. -/
lemma A_sub_partner {α : Type} {a b : α} {σ τ : Equiv.Perm α}
    (hσ : IsPM σ) (hτ : IsPM τ) (hτa : τ a = b) :
    A_sub b σ τ = A_sub a σ τ := by
  unfold A_sub
  by_cases h1 : σ a = b
  · have h1b : σ b = a := (pm_eq_iff hσ).mp h1
    have hτb : τ b = a := (pm_eq_iff hτ).mp hτa
    rw [dif_pos ⟨hσ, hτ, h1b.trans hτb.symm⟩, dif_pos ⟨hσ, hτ, h1.trans hτa.symm⟩]
    have hiff :
        IsSingleCycle (restrict2 σ hσ rfl) (restrict2 τ hτ (h1b.trans hτb.symm).symm) ↔
        IsSingleCycle (restrict2 σ hσ rfl) (restrict2 τ hτ (h1.trans hτa.symm).symm) := by
      rw [isSingleCycle_restrict2_eq hσ hτ rfl _ h1b hτb,
        isSingleCycle_restrict2_eq hσ hτ rfl _ h1 hτa]
      let e : Sub2 α b a ≃ Sub2 α a b :=
        { toFun := fun u => ⟨u.1, u.2.2, u.2.1⟩
          invFun := fun u => ⟨u.1, u.2.2, u.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      constructor
      · intro hsc x y
        have hlift : ∀ u w : Sub2 α b a,
            Reach (restrict2 σ hσ h1b) (restrict2 τ hτ hτb) u w →
            Reach (restrict2 σ hσ h1) (restrict2 τ hτ hτa) (e u) (e w) := by
          intro u w hr
          induction hr with
          | refl => exact reach_refl _ _ _
          | tail _ hs ih =>
            refine reach_trans ih ?_
            rcases hs with rfl | rfl
            · exact reach_step_left _ _ _
            · exact reach_step_right _ _ _
        simpa using hlift (e.symm x) (e.symm y) (hsc (e.symm x) (e.symm y))
      · intro hsc x y
        have hlift : ∀ u w : Sub2 α a b,
            Reach (restrict2 σ hσ h1) (restrict2 τ hτ hτa) u w →
            Reach (restrict2 σ hσ h1b) (restrict2 τ hτ hτb) (e.symm u) (e.symm w) := by
          intro u w hr
          induction hr with
          | refl => exact reach_refl _ _ _
          | tail _ hs ih =>
            refine reach_trans ih ?_
            rcases hs with rfl | rfl
            · exact reach_step_left _ _ _
            · exact reach_step_right _ _ _
        simpa using hlift (e x) (e y) (hsc (e x) (e y))
    simp [hiff]
  · have h1b : σ b ≠ τ b := by
      rw [(pm_eq_iff hτ).mp hτa]
      exact fun h => h1 ((pm_eq_iff hσ).mp h)
    rw [dif_neg (fun h => h1b h.2.2), dif_neg (fun h => h1 (h.2.2.trans hτa))]

/-- Helper for `A_sub a` summed over `τ a = b ∧ τ c = d`. -/
lemma sum_A_sub_indPair_endpoint {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d : α} (h4 : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub a σ τ =
      if σ a = b ∧ σ c ≠ d then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0 := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  by_cases hσa : σ a = b
  · have hfilt2 : (M α).filter (fun τ => τ a = b ∧ τ c = d) =
        ((M α).filter (fun τ => τ a = b)).filter (fun τ => τ c = d) := by
      ext τ; simp [Finset.mem_filter, and_assoc]
    rw [hfilt2, Finset.sum_filter, sum_fiber_eq_sum_sub2 h4.1]
    let c' : Sub2 α a b := ⟨c, h4.2.1.symm, h4.2.2.2.1.symm⟩
    let d' : Sub2 α a b := ⟨d, h4.2.2.1.symm, h4.2.2.2.2.1.symm⟩
    have hcd' : c' ≠ d' := fun h => h4.2.2.2.2.2 (congrArg Subtype.val h)
    have hσext : σ = extend2 h4.1 (restrict2 σ hσPM hσa) :=
      (extend2_restrict2 σ hσPM hσa h4.1).symm
    have hcongr2 : ∑ π ∈ M (Sub2 α a b),
        (if extend2 h4.1 π c = d then A_sub a σ (extend2 h4.1 π) else 0) =
        applyK A_full (indEdge c' d') (restrict2 σ hσPM hσa) := by
      unfold applyK indEdge
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hsub_eq : A_sub a σ (extend2 h4.1 π) = A_full (restrict2 σ hσPM hσa) π := by
        conv_lhs => rw [hσext]
        exact A_sub_extend2 h4.1 (isPM_restrict2 σ hσPM hσa) (mem_M_iff.mp hπ)
      have happ : extend2 h4.1 π c = d ↔ π c' = d' := by
        change extend2 h4.1 π c'.1 = d'.1 ↔ π c' = d'
        rw [extend2_apply_sub]; exact Subtype.ext_iff.symm
      rw [hsub_eq]
      by_cases h : π c' = d' <;> simp [happ, h]
    rw [hcongr2]
    have hcard' : Fintype.card (Sub2 α a b) = 2 * (k - 1) := card_sub2 (by omega) h4.1
    rw [applyK_A_full_indEdge (k := k - 1) (by omega) hcard' hcd'
      (mem_M_iff.mpr (isPM_restrict2 σ hσPM hσa))]
    have hidx : 2 * (k - 1) - 4 = 2 * k - 6 := by omega
    have hσcd : restrict2 σ hσPM hσa c' = d' ↔ σ c = d := Subtype.ext_iff
    rw [hidx]
    by_cases hσc : σ c = d <;> simp [ind1, indEdge, hσcd, hσa, hσc]
  · simp only [hσa, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rw [Finset.mem_filter] at hτ
    simp [A_sub, hτ.2.1, hσa]

/-- Helper for `A_sub v` summed over `τ a = b ∧ τ c = d` when `v ∉ {a, b, c, d}`. -/
lemma sum_A_sub_indPair_out {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d v : α} (h4 : Distinct4 a b c d)
    (hv : v ∈ (((Finset.univ.erase a).erase b).erase c).erase d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub v σ τ =
      if σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d then
        fiveCaseEval a b c d 0 0 0
          (Nat.doubleFactorial (2 * k - 8) : ℝ) (Nat.doubleFactorial (2 * k - 8) : ℝ) σ
      else 0 := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
  set w := σ v with hw
  have hvw : v ≠ w := (hσPM.2 v).symm
  by_cases hwS : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d
  · rw [if_pos hwS]
    have hfilt2 : ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub v σ τ =
        ∑ τ ∈ (M α).filter (fun τ => τ v = w),
          (if τ a = b ∧ τ c = d then A_sub v σ τ else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h1 : τ a = b ∧ τ c = d <;> by_cases h2 : τ v = w
      · simp [h1, h2]
      · have : A_sub v σ τ = 0 := by simp [A_sub, hw.symm, Ne.symm h2]
        simp [h1, h2, this]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hfilt2, sum_fiber_eq_sum_sub2 hvw]
    let a' : Sub2 α v w := ⟨a, hv.2.2.2.symm, hwS.1.symm⟩
    let b' : Sub2 α v w := ⟨b, hv.2.2.1.symm, hwS.2.1.symm⟩
    let c' : Sub2 α v w := ⟨c, hv.2.1.symm, hwS.2.2.1.symm⟩
    let d' : Sub2 α v w := ⟨d, hv.1.symm, hwS.2.2.2.symm⟩
    have h4' : Distinct4 a' b' c' d' :=
      ⟨fun h => h4.1 (congrArg Subtype.val h), fun h => h4.2.1 (congrArg Subtype.val h),
       fun h => h4.2.2.1 (congrArg Subtype.val h), fun h => h4.2.2.2.1 (congrArg Subtype.val h),
       fun h => h4.2.2.2.2.1 (congrArg Subtype.val h), fun h => h4.2.2.2.2.2 (congrArg Subtype.val h)⟩
    have hσext : σ = extend2 hvw (restrict2 σ hσPM hw.symm) :=
      (extend2_restrict2 σ hσPM hw.symm hvw).symm
    have hcongr2 : ∑ π ∈ M (Sub2 α v w),
        (if extend2 hvw π a = b ∧ extend2 hvw π c = d then A_sub v σ (extend2 hvw π) else 0) =
        applyK A_full (indPair a' b' c' d') (restrict2 σ hσPM hw.symm) := by
      unfold applyK indPair
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hsub_eq : A_sub v σ (extend2 hvw π) = A_full (restrict2 σ hσPM hw.symm) π := by
        conv_lhs => rw [hσext]
        exact A_sub_extend2 hvw (isPM_restrict2 σ hσPM hw.symm) (mem_M_iff.mp hπ)
      have happ1 : extend2 hvw π a = b ↔ π a' = b' := by
        change extend2 hvw π a'.1 = b'.1 ↔ π a' = b'
        rw [extend2_apply_sub]; exact Subtype.ext_iff.symm
      have happ2 : extend2 hvw π c = d ↔ π c' = d' := by
        change extend2 hvw π c'.1 = d'.1 ↔ π c' = d'
        rw [extend2_apply_sub]; exact Subtype.ext_iff.symm
      rw [hsub_eq]
      by_cases h : π a' = b' ∧ π c' = d' <;> simp [happ1, happ2, h]
    rw [hcongr2]
    have hcard' : Fintype.card (Sub2 α v w) = 2 * (k - 1) := card_sub2 (by omega) hvw
    rw [applyK_A_full_indPair (k := k - 1) (by omega) hcard' h4'
      (mem_M_iff.mpr (isPM_restrict2 σ hσPM hw.symm))]
    have hidx : 2 * (k - 1) - 6 = 2 * k - 8 := by omega
    rw [hidx]
    unfold fiveCaseEval ind1 indEdge indPair
    have e_ab : restrict2 σ hσPM hw.symm a' = b' ↔ σ a = b := Subtype.ext_iff
    have e_cd : restrict2 σ hσPM hw.symm c' = d' ↔ σ c = d := Subtype.ext_iff
    have e_ac : restrict2 σ hσPM hw.symm a' = c' ↔ σ a = c := Subtype.ext_iff
    have e_bd : restrict2 σ hσPM hw.symm b' = d' ↔ σ b = d := Subtype.ext_iff
    have e_ad : restrict2 σ hσPM hw.symm a' = d' ↔ σ a = d := Subtype.ext_iff
    have e_bc : restrict2 σ hσPM hw.symm b' = c' ↔ σ b = c := Subtype.ext_iff
    simp only [e_ab, e_cd, e_ac, e_bd, e_ad, e_bc]
  · rw [if_neg hwS]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rw [Finset.mem_filter] at hτ
    have hτPM : IsPM τ := mem_M_iff.mp hτ.1
    have hne : σ v ≠ τ v := by
      intro heq
      have hτv : τ v = w := heq.symm.trans hw.symm
      have hwa_or : w = a ∨ w = b ∨ w = c ∨ w = d := by tauto
      rcases hwa_or with rfl | rfl | rfl | rfl
      · exact hv.2.2.1 (((pm_eq_iff hτPM).mp hτv).symm.trans hτ.2.1)
      · exact hv.2.2.2 (((pm_eq_iff hτPM).mp hτv).symm.trans ((pm_eq_iff hτPM).mp hτ.2.1))
      · exact hv.1 (((pm_eq_iff hτPM).mp hτv).symm.trans hτ.2.2)
      · exact hv.2.1 (((pm_eq_iff hτPM).mp hτv).symm.trans ((pm_eq_iff hτPM).mp hτ.2.2))
    simp [A_sub, hne]

/-- Cardinality of `S_out` avoiding `σ(S)` in the 1-internal-edge case. -/
lemma card_Sout_filter_e2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d p q r s : α}
    (h4 : Distinct4 a b c d) {σ : Equiv.Perm α} (hσPM : IsPM σ)
    (hS : ({p, q, r, s} : Finset α) = {a, b, c, d})
    (hpq : p ≠ q) (hσrs : σ r = s)
    (hσp : σ p ≠ a ∧ σ p ≠ b ∧ σ p ≠ c ∧ σ p ≠ d)
    (hσq : σ q ≠ a ∧ σ q ≠ b ∧ σ q ≠ c ∧ σ q ≠ d) :
    (((((Finset.univ.erase a).erase b).erase c).erase d).filter
      (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d)).card = 2 * k - 6 := by
  let S_out := (((Finset.univ.erase a).erase b).erase c).erase d
  have ha_mem : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h4.1.symm, Finset.mem_univ _⟩
  have hc_mem : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨h4.2.2.2.1.symm, Finset.mem_erase.mpr ⟨h4.2.1.symm, Finset.mem_univ _⟩⟩
  have hd_mem : d ∈ ((Finset.univ.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨h4.2.2.2.2.2.symm, Finset.mem_erase.mpr ⟨h4.2.2.2.2.1.symm,
      Finset.mem_erase.mpr ⟨h4.2.2.1.symm, Finset.mem_univ _⟩⟩⟩
  have hSout_card : S_out.card = 2 * k - 4 := by
    simp only [S_out]
    rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem hc_mem,
      Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
      Finset.card_univ, hcard]
    omega
  have hmem_S : ∀ z : α, z ∈ ({a, b, c, d} : Finset α) ↔ z = p ∨ z = q ∨ z = r ∨ z = s := by
    intro z; rw [← hS]; simp
  have hset : S_out.filter (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d) =
      (S_out.erase (σ p)).erase (σ q) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, h1, h2, h3, h4'⟩
      have hnotS : σ v ∉ ({a, b, c, d} : Finset α) := by simp [h1, h2, h3, h4']
      refine ⟨?_, ?_, hv⟩
      · intro heq; rw [heq, pm_invol hσPM] at hnotS
        exact hnotS ((hmem_S q).mpr (Or.inr (Or.inl rfl)))
      · intro heq; rw [heq, pm_invol hσPM] at hnotS
        exact hnotS ((hmem_S p).mpr (Or.inl rfl))
    · rintro ⟨hvq, hvp, hv⟩
      have hvnotS : v ∉ ({a, b, c, d} : Finset α) := by
        simp only [S_out, Finset.mem_erase, Finset.mem_univ, and_true] at hv
        simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
      have hσv_notS : σ v ∉ ({a, b, c, d} : Finset α) := by
        intro hmem
        rcases (hmem_S (σ v)).mp hmem with hp | hq | hr | hs
        · exact hvp ((pm_eq_iff hσPM).mp hp).symm
        · exact hvq ((pm_eq_iff hσPM).mp hq).symm
        · have hv_eq : v = s := by rw [← hσrs, ← hr, pm_invol hσPM]
          exact hvnotS ((hmem_S v).mpr (Or.inr (Or.inr (Or.inr hv_eq))))
        · have hv_eq : v = r := by rw [← (pm_eq_iff hσPM).mp hσrs, ← hs, pm_invol hσPM]
          exact hvnotS ((hmem_S v).mpr (Or.inr (Or.inr (Or.inl hv_eq))))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσv_notS
      exact ⟨hv, hσv_notS.1, hσv_notS.2.1, hσv_notS.2.2.1, hσv_notS.2.2.2⟩
  change (S_out.filter (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d)).card = 2 * k - 6
  rw [hset]
  have hp_in : σ p ∈ S_out := by
    simp only [S_out, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨hσp.2.2.2, hσp.2.2.1, hσp.2.1, hσp.1⟩
  have hq_in : σ q ∈ S_out.erase (σ p) := by
    rw [Finset.mem_erase]
    refine ⟨fun h => hpq (σ.injective h.symm), ?_⟩
    simp only [S_out, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨hσq.2.2.2, hσq.2.2.1, hσq.2.1, hσq.1⟩
  rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hp_in, hSout_card]
  omega

/-- Cardinality of `S_out` avoiding `σ(S)` in the 0-internal-edge case. -/
lemma card_Sout_filter_v0 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d : α}
    (h4 : Distinct4 a b c d) {σ : Equiv.Perm α} (hσPM : IsPM σ)
    (hall : σ a ≠ b ∧ σ c ≠ d ∧ σ a ≠ c ∧ σ b ≠ d ∧ σ a ≠ d ∧ σ b ≠ c) :
    (((((Finset.univ.erase a).erase b).erase c).erase d).filter
      (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d)).card = 2 * k - 8 := by
  rcases hall with ⟨h1, h2, h3, h5, h6, h7⟩
  let S_out := (((Finset.univ.erase a).erase b).erase c).erase d
  have ha_mem : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h4.1.symm, Finset.mem_univ _⟩
  have hc_mem : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨h4.2.2.2.1.symm, Finset.mem_erase.mpr ⟨h4.2.1.symm, Finset.mem_univ _⟩⟩
  have hd_mem : d ∈ ((Finset.univ.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨h4.2.2.2.2.2.symm, Finset.mem_erase.mpr ⟨h4.2.2.2.2.1.symm,
      Finset.mem_erase.mpr ⟨h4.2.2.1.symm, Finset.mem_univ _⟩⟩⟩
  have hSout_card : S_out.card = 2 * k - 4 := by
    simp only [S_out]
    rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem hc_mem,
      Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
      Finset.card_univ, hcard]
    omega
  have hset : S_out.filter (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d) =
      (((S_out.erase (σ a)).erase (σ b)).erase (σ c)).erase (σ d) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    have ea : σ v ≠ a ↔ v ≠ σ a := by rw [not_iff_not, eq_comm (a := v)]; exact pm_eq_iff hσPM
    have eb : σ v ≠ b ↔ v ≠ σ b := by rw [not_iff_not, eq_comm (a := v)]; exact pm_eq_iff hσPM
    have ec : σ v ≠ c ↔ v ≠ σ c := by rw [not_iff_not, eq_comm (a := v)]; exact pm_eq_iff hσPM
    have ed : σ v ≠ d ↔ v ≠ σ d := by rw [not_iff_not, eq_comm (a := v)]; exact pm_eq_iff hσPM
    rw [ea, eb, ec, ed]
    tauto
  change (S_out.filter (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d)).card = 2 * k - 8
  rw [hset]
  have hσa_in : σ a ∈ S_out := by
    simp only [S_out, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨h6, h3, h1, hσPM.2 a⟩
  have hσb_in : σ b ∈ S_out.erase (σ a) := by
    simp only [S_out, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h4.1 (σ.injective h.symm), h5, h7, hσPM.2 b,
      fun h => h1 ((pm_eq_iff hσPM).mp h)⟩
  have hσc_in : σ c ∈ (S_out.erase (σ a)).erase (σ b) := by
    simp only [S_out, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h4.2.2.2.1 (σ.injective h.symm), fun h => h4.2.1 (σ.injective h.symm),
      h2, hσPM.2 c, fun h => h7 ((pm_eq_iff hσPM).mp h), fun h => h3 ((pm_eq_iff hσPM).mp h)⟩
  have hσd_in : σ d ∈ ((S_out.erase (σ a)).erase (σ b)).erase (σ c) := by
    simp only [S_out, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h4.2.2.2.2.2 (σ.injective h.symm), fun h => h4.2.2.2.2.1 (σ.injective h.symm),
      fun h => h4.2.2.1 (σ.injective h.symm), hσPM.2 d,
      fun h => h2 ((pm_eq_iff hσPM).mp h), fun h => h5 ((pm_eq_iff hσPM).mp h),
      fun h => h6 ((pm_eq_iff hσPM).mp h)⟩
  rw [Finset.card_erase_of_mem hσd_in, Finset.card_erase_of_mem hσc_in,
    Finset.card_erase_of_mem hσb_in, Finset.card_erase_of_mem hσa_in, hSout_card]
  omega

/-- Exact degree-2 formula for `A_k1` (`k ≥ 4`). -/
lemma applyK_A_k1_indPair {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d : α} (h4 : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK A_k1 (indPair a b c d) σ =
      fiveCaseEval a b c d 0 0
        (Nat.doubleFactorial (2 * k - 6) : ℝ)
        (((k : ℝ) - 3) * (Nat.doubleFactorial (2 * k - 8) : ℝ))
        (((k : ℝ) - 4) * (Nat.doubleFactorial (2 * k - 8) : ℝ)) σ := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hsplit : applyK A_k1 (indPair a b c d) σ =
      (1 / 2 : ℝ) * ∑ v : α, ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub v σ τ := by
    unfold applyK A_k1 indPair
    have h1 : ∀ τ ∈ M α,
        ((1 / 2 : ℝ) * ∑ v : α, A_sub v σ τ) * (if τ a = b ∧ τ c = d then 1 else 0) =
          (1 / 2 : ℝ) * ∑ v : α, if τ a = b ∧ τ c = d then A_sub v σ τ else 0 := by
      intro τ _; by_cases h : τ a = b ∧ τ c = d <;> simp [h]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter ..).symm
  have hv_a : ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub a σ τ =
      if σ a = b ∧ σ c ≠ d then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0 :=
    sum_A_sub_indPair_endpoint hk hcard h4 hσ
  have hv_b : ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub b σ τ =
      if σ a = b ∧ σ c ≠ d then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0 := by
    have hcongr : ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub b σ τ =
        ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub a σ τ :=
      Finset.sum_congr rfl fun τ hτ =>
        A_sub_partner hσPM (mem_M_iff.mp (Finset.mem_filter.mp hτ).1) (Finset.mem_filter.mp hτ).2.1
    rw [hcongr, hv_a]
  have h4cd : Distinct4 c d a b :=
    ⟨h4.2.2.2.2.2, h4.2.1.symm, h4.2.2.2.1.symm, h4.2.2.1.symm, h4.2.2.2.2.1.symm, h4.1⟩
  have hfilt_sw : (M α).filter (fun τ => τ a = b ∧ τ c = d) =
      (M α).filter (fun τ => τ c = d ∧ τ a = b) := by
    ext τ; simp [Finset.mem_filter, and_comm]
  have hv_c : ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub c σ τ =
      if σ c = d ∧ σ a ≠ b then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0 := by
    rw [hfilt_sw]; exact sum_A_sub_indPair_endpoint hk hcard h4cd hσ
  have hv_d : ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub d σ τ =
      if σ c = d ∧ σ a ≠ b then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0 := by
    have hcongr : ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub d σ τ =
        ∑ τ ∈ (M α).filter (fun τ => τ a = b ∧ τ c = d), A_sub c σ τ :=
      Finset.sum_congr rfl fun τ hτ =>
        A_sub_partner hσPM (mem_M_iff.mp (Finset.mem_filter.mp hτ).1) (Finset.mem_filter.mp hτ).2.2
    rw [hcongr, hv_c]
  let S_out := (((Finset.univ.erase a).erase b).erase c).erase d
  have ha_mem : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h4.1.symm, Finset.mem_univ _⟩
  have hc_mem : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨h4.2.2.2.1.symm, Finset.mem_erase.mpr ⟨h4.2.1.symm, Finset.mem_univ _⟩⟩
  have hd_mem : d ∈ ((Finset.univ.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨h4.2.2.2.2.2.symm, Finset.mem_erase.mpr ⟨h4.2.2.2.2.1.symm,
      Finset.mem_erase.mpr ⟨h4.2.2.1.symm, Finset.mem_univ _⟩⟩⟩
  set df8 : ℝ := (Nat.doubleFactorial (2 * k - 8) : ℝ)
  set fc := fiveCaseEval a b c d 0 0 0 df8 df8 σ
  have hsum_all :
      applyK A_k1 (indPair a b c d) σ =
        (if σ a = b ∧ σ c ≠ d then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0) +
        (if σ c = d ∧ σ a ≠ b then (Nat.doubleFactorial (2 * k - 6) : ℝ) else 0) +
        (1 / 2 : ℝ) *
          ((S_out.filter (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d)).card : ℝ) * fc := by
    rw [hsplit, ← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hb_mem,
      ← Finset.add_sum_erase _ _ hc_mem, ← Finset.add_sum_erase _ _ hd_mem,
      hv_a, hv_b, hv_c, hv_d]
    change (1 / 2 : ℝ) * (_ + (_ + (_ + (_ + ∑ v ∈ S_out, _)))) = _
    rw [Finset.sum_congr rfl (fun v hv => sum_A_sub_indPair_out hk hcard h4 hv hσ),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hfc_eq : fc = if σ a ≠ b ∧ σ c ≠ d ∧ ¬ (σ a = c ∧ σ b = d) ∧ ¬ (σ a = d ∧ σ b = c)
      then df8 else 0 := by
    symm
    refine eq_fiveCaseEval h4 hσPM ?_ ?_ ?_ ?_ ?_
    · rintro ⟨h1, _⟩; simp [h1]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> simp [h1]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.1.symm
        have hσc : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp h1]; exact h4.2.2.1
        have hσad : σ a ≠ d := by rw [h1]; exact h4.2.2.2.2.2
        simp [hσa, hσc, h2, hσad]
      · have hσa : σ a ≠ b := fun h => h4.2.2.1 (((pm_eq_iff hσPM).mp h).symm.trans h1)
        have hσc : σ c ≠ d := fun h => h4.2.2.2.1 (σ.injective (h1.trans h.symm))
        have hσbc : σ b ≠ c := by rw [h1]; exact h4.2.2.2.2.2.symm
        simp [hσa, hσc, h2, hσbc]
      · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.2.1.symm
        have hσc : σ c ≠ d := fun h => h4.2.1 (σ.injective (h1.trans h.symm))
        have hσac : σ a ≠ c := by rw [h1]; exact h4.2.2.2.2.2.symm
        simp [hσa, hσc, h2, hσac]
      · have hσa : σ a ≠ b := fun h => h4.2.1 (((pm_eq_iff hσPM).mp h).symm.trans h1)
        have hσc : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp h1]; exact h4.2.2.2.2.1
        have hσbd : σ b ≠ d := by rw [h1]; exact h4.2.2.2.2.2
        simp [hσa, hσc, h2, hσbd]
    · rintro ⟨h1, h2, h3, _, h6, _⟩; simp [h1, h2, h3, h6]
  rw [hsum_all, hfc_eq]
  refine eq_fiveCaseEval h4 hσPM ?_ ?_ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩; rw [if_neg (fun p => p.2 h2), if_neg (fun p => p.2 h1), if_neg (fun p => p.1 h1)]; ring
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.1.symm
      have hσc : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp h1]; exact h4.2.2.1
      rw [if_neg (fun p => hσa p.1), if_neg (fun p => hσc p.1), if_neg (fun p => p.2.2.1 ⟨h1, h2⟩)]; ring
    · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.2.1.symm
      have hσc : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp h2]; exact h4.2.2.2.2.1
      rw [if_neg (fun p => hσa p.1), if_neg (fun p => hσc p.1), if_neg (fun p => p.2.2.2 ⟨h1, h2⟩)]; ring
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [if_pos ⟨h1, h2⟩, if_neg (fun p => h2 p.1), if_neg (fun p => p.1 h1)]; ring
    · rw [if_neg (fun p => h2 p.1), if_pos ⟨h1, h2⟩, if_neg (fun p => p.2.1 h1)]; ring
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.1.symm
      have hσc : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp h1]; exact h4.2.2.1
      have hσad : σ a ≠ d := by rw [h1]; exact h4.2.2.2.2.2
      have hcard_e2 : (S_out.filter (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d)).card = 2 * k - 6 :=
        card_Sout_filter_e2 hk hcard h4 hσPM (p := b) (q := d) (r := a) (s := c)
          (by ext x; simp; tauto) h4.2.2.2.2.1 h1
          ⟨fun h => hσa ((pm_eq_iff hσPM).mp h), hσPM.2 b,
           fun h => h4.1 (σ.injective (h1.trans h.symm)), h2⟩
          ⟨fun h => hσad ((pm_eq_iff hσPM).mp h), fun h => h2 ((pm_eq_iff hσPM).mp h),
           fun h => hσc ((pm_eq_iff hσPM).mp h), hσPM.2 d⟩
      rw [hcard_e2, Nat.cast_sub (by omega), if_neg (fun p => hσa p.1), if_neg (fun p => hσc p.1),
        if_pos ⟨hσa, hσc, fun p => h2 p.2, fun p => hσad p.1⟩]
      push_cast; ring
    · have hσa : σ a ≠ b := fun h => h4.2.2.1 (((pm_eq_iff hσPM).mp h).symm.trans h1)
      have hσc : σ c ≠ d := fun h => h4.2.2.2.1 (σ.injective (h1.trans h.symm))
      have hσbc : σ b ≠ c := by rw [h1]; exact h4.2.2.2.2.2.symm
      have hcard_e2 : (S_out.filter (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d)).card = 2 * k - 6 :=
        card_Sout_filter_e2 hk hcard h4 hσPM (p := a) (q := c) (r := b) (s := d)
          (by ext x; simp; tauto) h4.2.1 h1
          ⟨hσPM.2 a, hσa, h2, fun h => h4.1 (σ.injective (h.trans h1.symm))⟩
          ⟨fun h => h2 ((pm_eq_iff hσPM).mp h), fun h => hσbc ((pm_eq_iff hσPM).mp h),
           hσPM.2 c, hσc⟩
      rw [hcard_e2, Nat.cast_sub (by omega), if_neg (fun p => hσa p.1), if_neg (fun p => hσc p.1),
        if_pos ⟨hσa, hσc, fun p => h2 p.1, fun p => hσbc p.2⟩]
      push_cast; ring
    · have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.2.1.symm
      have hσc : σ c ≠ d := fun h => h4.2.1 (σ.injective (h1.trans h.symm))
      have hσac : σ a ≠ c := by rw [h1]; exact h4.2.2.2.2.2.symm
      have hcard_e2 : (S_out.filter (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d)).card = 2 * k - 6 :=
        card_Sout_filter_e2 hk hcard h4 hσPM (p := b) (q := c) (r := a) (s := d)
          (by ext x; simp; tauto) h4.2.2.2.1 h1
          ⟨fun h => hσa ((pm_eq_iff hσPM).mp h), hσPM.2 b, h2,
           fun h => h4.1 (σ.injective (h1.trans h.symm))⟩
          ⟨fun h => hσac ((pm_eq_iff hσPM).mp h), fun h => h2 ((pm_eq_iff hσPM).mp h),
           hσPM.2 c, hσc⟩
      rw [hcard_e2, Nat.cast_sub (by omega), if_neg (fun p => hσa p.1), if_neg (fun p => hσc p.1),
        if_pos ⟨hσa, hσc, fun p => hσac p.1, fun p => h2 p.2⟩]
      push_cast; ring
    · have hσa : σ a ≠ b := fun h => h4.2.1 (((pm_eq_iff hσPM).mp h).symm.trans h1)
      have hσc : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp h1]; exact h4.2.2.2.2.1
      have hσbd : σ b ≠ d := by rw [h1]; exact h4.2.2.2.2.2
      have hcard_e2 : (S_out.filter (fun v : α => σ v ≠ a ∧ σ v ≠ b ∧ σ v ≠ c ∧ σ v ≠ d)).card = 2 * k - 6 :=
        card_Sout_filter_e2 hk hcard h4 hσPM (p := a) (q := d) (r := b) (s := c)
          (by ext x; simp; tauto) h4.2.2.1 h1
          ⟨hσPM.2 a, hσa, fun h => h4.1 (σ.injective (h.trans h1.symm)), h2⟩
          ⟨fun h => h2 ((pm_eq_iff hσPM).mp h), fun h => hσbd ((pm_eq_iff hσPM).mp h),
           fun h => hσc ((pm_eq_iff hσPM).mp h), hσPM.2 d⟩
      rw [hcard_e2, Nat.cast_sub (by omega), if_neg (fun p => hσa p.1), if_neg (fun p => hσc p.1),
        if_pos ⟨hσa, hσc, fun p => hσbd p.2, fun p => h2 p.1⟩]
      push_cast; ring
  · intro hall
    rw [card_Sout_filter_v0 hk hcard h4 hσPM hall, Nat.cast_sub (by omega),
      if_neg (fun p => hall.1 p.1), if_neg (fun p => hall.2.1 p.1),
      if_pos ⟨hall.1, hall.2.1, fun p => hall.2.2.1 p.1, fun p => hall.2.2.2.2.1 p.1⟩]
    push_cast; ring

/-! ### Section 3B: Exact Degree-1 & Degree-2 Formulas for `T_sum` and `B_sum`, and All Eigenvalues -/

lemma T_sum_symm {α : Type} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} (hσ : σ ∈ M α) (hτ : τ ∈ M α) : T_sum σ τ = T_sum τ σ :=
  Finset.sum_congr rfl fun v _ => T_v_symm v (mem_M_iff.mp hσ) (mem_M_iff.mp hτ)

lemma Q_ker_symm {α : Type} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} (hσ : σ ∈ M α) (hτ : τ ∈ M α) : Q_ker σ τ = Q_ker τ σ := by
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun η hη => ?_
  rw [T_v_symm v (mem_M_iff.mp hσ) (mem_M_iff.mp hη),
    T_v_symm v (mem_M_iff.mp hη) (mem_M_iff.mp hτ), mul_comm]

lemma B_sum_symm {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k)
    {σ τ : Equiv.Perm α} (hσ : σ ∈ M α) (hτ : τ ∈ M α) : B_sum σ τ = B_sum τ σ := by
  have h1 := Q_ker_eq hk hcard hσ hτ
  have h2 := Q_ker_eq hk hcard hτ hσ
  have hQ := Q_ker_symm hσ hτ
  have hT := T_sum_symm hσ hτ
  have hdiag : (if σ = τ then (1 : ℝ) else 0) = (if τ = σ then 1 else 0) := by
    by_cases h : σ = τ <;> simp [h, eq_comm]
  rw [hdiag] at h1
  linarith

lemma applyK_T_sum_eq {α : Type} [Fintype α] [DecidableEq α]
    (u : Equiv.Perm α → ℝ) {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK T_sum u σ =
      ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v), u (swapStep σ v x) := by
  unfold applyK T_sum
  have h1 : ∀ τ ∈ M α, (∑ v : α, T_v v σ τ) * u τ = ∑ v : α, T_v v σ τ * u τ :=
    fun τ _ => Finset.sum_mul ..
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => sum_T_v_mul v hσ u

lemma applyK_B_sum_eq {α : Type} [Fintype α] [DecidableEq α]
    (u : Equiv.Perm α → ℝ) {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK B_sum u σ =
      ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
        ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          u (swapStep (swapStep σ v x) v y) := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  unfold applyK B_sum B_v
  have h1 : ∀ τ ∈ M α,
      (∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
        ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          if τ = swapStep (swapStep σ v x) v y then (1 : ℝ) else 0) * u τ =
      ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
        ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          if τ = swapStep (swapStep σ v x) v y then u τ else 0 := by
    intro τ _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq']
  have hmem : swapStep (swapStep σ v x) v y ∈ M α :=
    mem_M_iff.mpr (isPM_swapStep (isPM_swapStep hσPM v x) v y)
  simp [hmem]

lemma swapStep_eq_iff_same {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {a b v x : α} (hσa : σ a = b) (hxv : x ≠ v) (hxa : x ≠ σ v) :
    swapStep σ v x a = b ↔ v ≠ a ∧ v ≠ b ∧ x ≠ a ∧ x ≠ b := by
  have hσb : σ b = a := (pm_eq_iff hσ).mp hσa
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rw [h, swapStep_apply_self hσ (by rwa [← h])] at heq
      exact hxa (heq.trans (by rw [h, hσa]))
    · intro h
      have hxv' : x ≠ b := h ▸ hxv
      have h1 : swapStep σ b x a = σ x := by rw [← hσb]; exact swapStep_apply_old hσ hxv'
      rw [h, h1] at heq
      exact hxa (by rw [h, hσb]; exact σ.injective (heq.trans hσa.symm))
    · intro h
      have hxv' : a ≠ v := h ▸ hxv
      rw [h, swapStep_apply_target hσ hxv'] at heq
      exact hxa (by rw [h, heq, hσb])
    · intro h
      have hxv' : b ≠ v := h ▸ hxv
      have h1 : swapStep σ v b a = σ v := by rw [← hσb]; exact swapStep_apply_partner hσ hxv'
      rw [h, h1] at heq; exact hxa (h.trans heq.symm)
  · rintro ⟨hva, hvb, hxa', hxb⟩
    have ha_ne_σv : a ≠ σ v := fun h => hvb (hσa.symm.trans (by rw [h, pm_invol hσ])).symm
    have ha_ne_σx : a ≠ σ x := fun h => hxb (hσa.symm.trans (by rw [h, pm_invol hσ])).symm
    rw [swapStep_apply_other hσ hva.symm ha_ne_σv hxa'.symm ha_ne_σx, hσa]

lemma swapStep_eq_iff_diff {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {a b v x : α} (hab : a ≠ b) (hσa : σ a ≠ b) (hxv : x ≠ v) (hxa : x ≠ σ v) :
    swapStep σ v x a = b ↔
      (v = a ∧ x = b) ∨ (v = b ∧ x = a) ∨ (v = σ a ∧ x = σ b) ∨ (v = σ b ∧ x = σ a) := by
  constructor
  · intro heq
    by_cases hva : a = v
    · subst hva; rw [swapStep_apply_self hσ hxv] at heq; exact Or.inl ⟨rfl, heq⟩
    · by_cases hax : a = x
      · subst hax; rw [swapStep_apply_target hσ hxv] at heq; exact Or.inr (Or.inl ⟨heq, rfl⟩)
      · by_cases haσv : a = σ v
        · have hv : v = σ a := by rw [haσv, pm_invol hσ]
          rw [haσv, swapStep_apply_old hσ hxv] at heq
          exact Or.inr (Or.inr (Or.inl ⟨hv, ((pm_eq_iff hσ).mp heq).symm⟩))
        · by_cases haσx : a = σ x
          · have hx : x = σ a := by rw [haσx, pm_invol hσ]
            rw [haσx, swapStep_apply_partner hσ hxv] at heq
            exact Or.inr (Or.inr (Or.inr ⟨((pm_eq_iff hσ).mp heq).symm, hx⟩))
          · rw [swapStep_apply_other hσ hva haσv hax haσx] at heq
            exact (hσa heq).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact swapStep_apply_self hσ hab.symm
    · exact swapStep_apply_target hσ hab
    · have h1 := swapStep_apply_old hσ hxv
      rwa [pm_invol hσ, pm_invol hσ] at h1
    · have h1 := swapStep_apply_partner hσ hxv
      rwa [pm_invol hσ, pm_invol hσ] at h1

lemma swapStep_two_diff_imp {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {a b c d v x : α} (h4 : Distinct4 a b c d) (hσa : σ a ≠ b) (hσc : σ c ≠ d)
    (hxv : x ≠ v) (hxa : x ≠ σ v)
    (hab' : swapStep σ v x a = b) (hcd' : swapStep σ v x c = d) :
    (σ a = c ∧ σ b = d) ∨ (σ a = d ∧ σ b = c) := by
  rw [swapStep_eq_iff_diff hσ h4.1 hσa hxv hxa] at hab'
  rw [swapStep_eq_iff_diff hσ h4.2.2.2.2.2 hσc hxv hxa] at hcd'
  rcases h4 with ⟨h_ab, h_ac, h_ad, h_bc, h_bd, h_cd⟩
  rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hcd' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact (h_ac e1).elim
  · exact (h_ad e1).elim
  · exact Or.inl ⟨(pm_eq_iff hσ).mp e1.symm, (pm_eq_iff hσ).mp e2.symm⟩
  · exact Or.inr ⟨(pm_eq_iff hσ).mp e1.symm, (pm_eq_iff hσ).mp e2.symm⟩
  · exact (h_bc e1).elim
  · exact (h_bd e1).elim
  · exact Or.inr ⟨(pm_eq_iff hσ).mp e2.symm, (pm_eq_iff hσ).mp e1.symm⟩
  · exact Or.inl ⟨(pm_eq_iff hσ).mp e2.symm, (pm_eq_iff hσ).mp e1.symm⟩
  · exact Or.inl ⟨e1, e2⟩
  · exact Or.inr ⟨e1, e2⟩
  · exact (h_ac (σ.injective e1)).elim
  · exact (h_ad (σ.injective e1)).elim
  · exact Or.inr ⟨e2, e1⟩
  · exact Or.inl ⟨e2, e1⟩
  · exact (h_bc (σ.injective e1)).elim
  · exact (h_bd (σ.injective e1)).elim

/-- Exact degree-1 formula for `T_sum` (`k ≥ 2`). -/
lemma applyK_T_sum_indEdge {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k) {a b : α} (hab : a ≠ b)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK T_sum (indEdge a b) σ =
      4 * ind1 σ + ((2 * (k : ℝ) - 2) * (2 * (k : ℝ) - 4) - 4) * indEdge a b σ := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  rw [applyK_T_sum_eq _ hσ]
  unfold ind1 indEdge
  by_cases hσa : σ a = b
  · rw [if_pos hσa]
    have hcongr : ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
        (if swapStep σ v x a = b then (1 : ℝ) else 0) =
        ∑ v ∈ (Finset.univ.erase a).erase b,
          ∑ x ∈ (((Finset.univ.erase a).erase b).erase v).erase (σ v), (1 : ℝ) := by
      have hf : Finset.univ.filter (fun v : α => v ≠ a ∧ v ≠ b) = (Finset.univ.erase a).erase b := by
        ext v; simp [Finset.mem_erase, and_comm]
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hinner : ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          (if swapStep σ v x a = b then (1 : ℝ) else 0) =
          ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if v ≠ a ∧ v ≠ b ∧ x ≠ a ∧ x ≠ b then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun x hx => by
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          simp only [swapStep_eq_iff_same hσPM hσa hx.2.1 hx.1]
      rw [hinner]
      by_cases hv : v ≠ a ∧ v ≠ b
      · rw [if_pos hv]
        have hc : ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if v ≠ a ∧ v ≠ b ∧ x ≠ a ∧ x ≠ b then (1 : ℝ) else 0) =
            ∑ x ∈ (Finset.univ.erase v).erase (σ v), (if x ≠ a ∧ x ≠ b then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ => by simp [hv]
        rw [hc, ← Finset.sum_filter]
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      · rw [if_neg hv]
        exact Finset.sum_eq_zero fun x _ => if_neg fun h => hv ⟨h.1, h.2.1⟩
    rw [hcongr]
    have hcard_in : ∀ v ∈ (Finset.univ.erase a).erase b,
        ∑ _x ∈ (((Finset.univ.erase a).erase b).erase v).erase (σ v), (1 : ℝ) = 2 * (k : ℝ) - 4 := by
      intro v hv
      rw [Finset.mem_erase, Finset.mem_erase] at hv
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
      have h2 : v ∈ (Finset.univ.erase a).erase b := Finset.mem_erase.mpr ⟨hv.1, Finset.mem_erase.mpr ⟨hv.2.1, Finset.mem_univ _⟩⟩
      have h3 : σ v ∈ ((Finset.univ.erase a).erase b).erase v := by
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
        exact ⟨hσPM.2 v, fun h => hv.2.1 (σ.injective (h.trans hσa.symm)),
          fun h => hv.1 (σ.injective (h.trans ((pm_eq_iff hσPM).mp hσa).symm)),
          Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
      have hnat : 2 * k - 1 - 1 - 1 - 1 = 2 * k - 4 := by omega
      rw [hnat, Nat.cast_sub (by omega)]; push_cast; ring
    rw [Finset.sum_congr rfl hcard_in, Finset.sum_const, nsmul_eq_mul]
    have h1 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, hcard]
    have hnat : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rw [hnat, Nat.cast_sub (by omega)]; push_cast; ring
  · rw [if_neg hσa]
    have h4 : Distinct4 a b (σ a) (σ b) :=
      ⟨hab, (hσPM.2 a).symm, fun h => hσa ((pm_eq_iff hσPM).mp h.symm),
       Ne.symm hσa, (hσPM.2 b).symm, fun h => hab (σ.injective h)⟩
    have hv_sum : ∀ v : α,
        ∑ x ∈ (Finset.univ.erase v).erase (σ v), (if swapStep σ v x a = b then (1 : ℝ) else 0) =
          if v = a ∨ v = b ∨ v = σ a ∨ v = σ b then 1 else 0 := by
      intro v
      have hcongr : ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          (if swapStep σ v x a = b then (1 : ℝ) else 0) =
          ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if (v = a ∧ x = b) ∨ (v = b ∧ x = a) ∨ (v = σ a ∧ x = σ b) ∨ (v = σ b ∧ x = σ a)
              then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun x hx => by
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          simp only [swapStep_eq_iff_diff hσPM hab hσa hx.2.1 hx.1]
      rw [hcongr]
      rcases h4 with ⟨h_ab, h_aσa, h_aσb, h_bσa, h_bσb, h_σaσb⟩
      by_cases hva : v = a
      · rw [hva, if_pos (Or.inl rfl)]
        have hmem : b ∈ (Finset.univ.erase a).erase (σ a) :=
          Finset.mem_erase.mpr ⟨h_bσa, Finset.mem_erase.mpr ⟨h_ab.symm, Finset.mem_univ _⟩⟩
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hxb; simp [hxb, h_ab, h_aσa, h_aσb]
        · intro h; exact (h hmem).elim
      · by_cases hvb : v = b
        · rw [hvb, if_pos (Or.inr (Or.inl rfl))]
          have hmem : a ∈ (Finset.univ.erase b).erase (σ b) :=
            Finset.mem_erase.mpr ⟨h_aσb, Finset.mem_erase.mpr ⟨h_ab, Finset.mem_univ _⟩⟩
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [hxa, h_ab.symm, h_bσa, h_bσb]
          · intro h; exact (h hmem).elim
        · by_cases hvσa : v = σ a
          · rw [hvσa, if_pos (Or.inr (Or.inr (Or.inl rfl)))]
            have hmem : σ b ∈ (Finset.univ.erase (σ a)).erase (σ (σ a)) := by
              rw [pm_invol hσPM]
              exact Finset.mem_erase.mpr ⟨h_aσb.symm, Finset.mem_erase.mpr ⟨h_σaσb.symm, Finset.mem_univ _⟩⟩
            rw [Finset.sum_eq_single (σ b)]
            · simp
            · intro x _ hx; simp [hx, h_aσa.symm, h_bσa.symm, h_σaσb]
            · intro h; exact (h hmem).elim
          · by_cases hvσb : v = σ b
            · rw [hvσb, if_pos (Or.inr (Or.inr (Or.inr rfl)))]
              have hmem : σ a ∈ (Finset.univ.erase (σ b)).erase (σ (σ b)) := by
                rw [pm_invol hσPM]
                exact Finset.mem_erase.mpr ⟨h_bσa.symm, Finset.mem_erase.mpr ⟨h_σaσb, Finset.mem_univ _⟩⟩
              rw [Finset.sum_eq_single (σ a)]
              · simp
              · intro x _ hx; simp [hx, h_aσb.symm, h_bσb.symm, h_σaσb.symm]
              · intro h; exact (h hmem).elim
            · rw [if_neg (by tauto)]
              exact Finset.sum_eq_zero fun x _ => by simp [hva, hvb, hvσa, hvσb]
    rw [Finset.sum_congr rfl fun v _ => hv_sum v, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hset : Finset.univ.filter (fun v : α => v = a ∨ v = b ∨ v = σ a ∨ v = σ b) =
        {a, b, σ a, σ b} := by ext v; simp
    rw [hset]
    have hcard4 : ({a, b, σ a, σ b} : Finset α).card = 4 := by
      rcases h4 with ⟨h_ab, h_aσa, h_aσb, h_bσa, h_bσb, h_σaσb⟩
      rw [Finset.card_insert_of_notMem (by simp [h_ab, h_aσa, h_aσb]),
        Finset.card_insert_of_notMem (by simp [h_bσa, h_bσb]),
        Finset.card_pair h_σaσb]
    rw [hcard4]; norm_num

/-- Exact degree-2 formula for `T_sum` (`k ≥ 4`). -/
lemma applyK_T_sum_indPair {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d : α} (h4 : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK T_sum (indPair a b c d) σ =
      fiveCaseEval a b c d (4 * ((k : ℝ) - 2) * ((k : ℝ) - 3)) 4 4 0 0 σ := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  rw [applyK_T_sum_eq _ hσ]
  unfold indPair
  let S4 : Finset α := (((Finset.univ.erase a).erase b).erase c).erase d
  have ha_m : a ∈ (Finset.univ : Finset α) := Finset.mem_univ _
  have hb_m : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h4.1.symm, Finset.mem_univ _⟩
  have hc_m : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨h4.2.2.2.1.symm, Finset.mem_erase.mpr ⟨h4.2.1.symm, Finset.mem_univ _⟩⟩
  have hd_m : d ∈ ((Finset.univ.erase a).erase b).erase c :=
    Finset.mem_erase.mpr ⟨h4.2.2.2.2.2.symm, Finset.mem_erase.mpr ⟨h4.2.2.2.2.1.symm,
      Finset.mem_erase.mpr ⟨h4.2.2.1.symm, Finset.mem_univ _⟩⟩⟩
  have hS4_card : S4.card = 2 * k - 4 := by
    simp only [S4]
    rw [Finset.card_erase_of_mem hd_m, Finset.card_erase_of_mem hc_m,
      Finset.card_erase_of_mem hb_m, Finset.card_erase_of_mem ha_m, Finset.card_univ, hcard]
    omega
  refine eq_fiveCaseEval h4 hσPM ?_ ?_ ?_ ?_ ?_
  · rintro ⟨hσa, hσc⟩
    have hcongr : ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
        (if swapStep σ v x a = b ∧ swapStep σ v x c = d then (1 : ℝ) else 0) =
        ∑ v ∈ S4, ∑ x ∈ (S4.erase v).erase (σ v), (1 : ℝ) := by
      have hf : Finset.univ.filter (fun v : α => v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d) = S4 := by
        ext v; simp only [S4, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]; tauto
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hin : ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          (if swapStep σ v x a = b ∧ swapStep σ v x c = d then (1 : ℝ) else 0) =
          ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if (v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d) ∧ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d)
              then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun x hx => by
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          have hiff : (swapStep σ v x a = b ∧ swapStep σ v x c = d) ↔
              (v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d) ∧ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) := by
            rw [swapStep_eq_iff_same hσPM hσa hx.2.1 hx.1,
              swapStep_eq_iff_same hσPM hσc hx.2.1 hx.1]; tauto
          simp only [hiff]
      rw [hin]
      by_cases hv : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d
      · rw [if_pos hv]
        have hc : ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if (v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d) ∧ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d)
              then (1 : ℝ) else 0) =
            ∑ x ∈ (Finset.univ.erase v).erase (σ v),
              (if x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ => by simp [hv]
        rw [hc, ← Finset.sum_filter]
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      · rw [if_neg hv]
        exact Finset.sum_eq_zero fun x _ => if_neg fun h => hv h.1
    rw [hcongr]
    have hcard_in : ∀ v ∈ S4, ∑ _x ∈ (S4.erase v).erase (σ v), (1 : ℝ) = 2 * (k : ℝ) - 6 := by
      intro v hv
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hv' : v ≠ d ∧ v ≠ c ∧ v ≠ b ∧ v ≠ a := by
        simpa [S4, Finset.mem_erase] using hv
      have hσv_mem : σ v ∈ S4.erase v := by
        rw [Finset.mem_erase]
        refine ⟨hσPM.2 v, ?_⟩
        simp only [S4, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h => hv'.2.1 (σ.injective (h.trans hσc.symm)),
          fun h => hv'.1 (σ.injective (h.trans ((pm_eq_iff hσPM).mp hσc).symm)),
          fun h => hv'.2.2.2 (σ.injective (h.trans hσa.symm)),
          fun h => hv'.2.2.1 (σ.injective (h.trans ((pm_eq_iff hσPM).mp hσa).symm))⟩
      rw [Finset.card_erase_of_mem hσv_mem, Finset.card_erase_of_mem hv, hS4_card]
      have hnat : 2 * k - 4 - 1 - 1 = 2 * k - 6 := by omega
      rw [hnat, Nat.cast_sub (by omega)]; push_cast; ring
    rw [Finset.sum_congr rfl hcard_in, Finset.sum_const, nsmul_eq_mul, hS4_card,
      Nat.cast_sub (by omega)]
    push_cast; ring
  · rintro (⟨hσa, hσb⟩ | ⟨hσa, hσb⟩)
    · have hne : σ a ≠ b := by rw [hσa]; exact h4.2.2.2.1.symm
      have hne_c : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp hσa]; exact h4.2.2.1
      have hcongr : ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          (if swapStep σ v x a = b ∧ swapStep σ v x c = d then (1 : ℝ) else 0) =
          ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if swapStep σ v x a = b then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        have hiff : (swapStep σ v x a = b ∧ swapStep σ v x c = d) ↔ swapStep σ v x a = b := by
          rw [swapStep_eq_iff_diff hσPM h4.1 hne hx.2.1 hx.1,
            swapStep_eq_iff_diff hσPM h4.2.2.2.2.2 hne_c hx.2.1 hx.1,
            hσa, hσb, (pm_eq_iff hσPM).mp hσa, (pm_eq_iff hσPM).mp hσb]
          exact ⟨And.left, fun h => ⟨h, by rcases h with h | h | h | h <;> simp [h]⟩⟩
        simp [hiff]
      rw [hcongr]
      have h1 := applyK_T_sum_indEdge (by omega) hcard h4.1 hσ
      rw [applyK_T_sum_eq _ hσ] at h1
      simpa [ind1, indEdge, hne] using h1
    · have hne : σ a ≠ b := by rw [hσa]; exact h4.2.2.2.2.1.symm
      have hne_c : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp hσb]; exact h4.2.2.2.2.1
      have hcongr : ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          (if swapStep σ v x a = b ∧ swapStep σ v x c = d then (1 : ℝ) else 0) =
          ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if swapStep σ v x a = b then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        have hiff : (swapStep σ v x a = b ∧ swapStep σ v x c = d) ↔ swapStep σ v x a = b := by
          rw [swapStep_eq_iff_diff hσPM h4.1 hne hx.2.1 hx.1,
            swapStep_eq_iff_diff hσPM h4.2.2.2.2.2 hne_c hx.2.1 hx.1,
            hσa, hσb, (pm_eq_iff hσPM).mp hσa, (pm_eq_iff hσPM).mp hσb]
          exact ⟨And.left, fun h => ⟨h, by rcases h with h | h | h | h <;> simp [h]⟩⟩
        simp [hiff]
      rw [hcongr]
      have h1 := applyK_T_sum_indEdge (by omega) hcard h4.1 hσ
      rw [applyK_T_sum_eq _ hσ] at h1
      simpa [ind1, indEdge, hne] using h1
  · rintro (⟨hσa, hσc⟩ | ⟨hσc, hσa⟩)
    · have hcongr : ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          (if swapStep σ v x a = b ∧ swapStep σ v x c = d then (1 : ℝ) else 0) =
          ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if swapStep σ v x c = d then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        have hiff : (swapStep σ v x a = b ∧ swapStep σ v x c = d) ↔ swapStep σ v x c = d := by
          rw [swapStep_eq_iff_same hσPM hσa hx.2.1 hx.1,
            swapStep_eq_iff_diff hσPM h4.2.2.2.2.2 hσc hx.2.1 hx.1]
          have hσc_a : σ c ≠ a := fun h => h4.2.2.2.1 (((pm_eq_iff hσPM).mp h).symm.trans hσa).symm
          have hσc_b : σ c ≠ b := fun h => h4.2.1 (((pm_eq_iff hσPM).mp h).symm.trans ((pm_eq_iff hσPM).mp hσa)).symm
          have hσd_a : σ d ≠ a := fun h => h4.2.2.2.2.1 (((pm_eq_iff hσPM).mp h).symm.trans hσa).symm
          have hσd_b : σ d ≠ b := fun h => h4.2.2.1 (((pm_eq_iff hσPM).mp h).symm.trans ((pm_eq_iff hσPM).mp hσa)).symm
          constructor
          · exact And.right
          · intro h; refine ⟨?_, h⟩
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨h4.2.1.symm, h4.2.2.2.1.symm, h4.2.2.1.symm, h4.2.2.2.2.1.symm⟩
            · exact ⟨h4.2.2.1.symm, h4.2.2.2.2.1.symm, h4.2.1.symm, h4.2.2.2.1.symm⟩
            · exact ⟨hσc_a, hσc_b, hσd_a, hσd_b⟩
            · exact ⟨hσd_a, hσd_b, hσc_a, hσc_b⟩
        simp [hiff]
      rw [hcongr]
      have h1 := applyK_T_sum_indEdge (by omega) hcard h4.2.2.2.2.2 hσ
      rw [applyK_T_sum_eq _ hσ] at h1
      simpa [ind1, indEdge, hσc] using h1
    · have hcongr : ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          (if swapStep σ v x a = b ∧ swapStep σ v x c = d then (1 : ℝ) else 0) =
          ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if swapStep σ v x a = b then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        have hiff : (swapStep σ v x a = b ∧ swapStep σ v x c = d) ↔ swapStep σ v x a = b := by
          rw [swapStep_eq_iff_same hσPM hσc hx.2.1 hx.1,
            swapStep_eq_iff_diff hσPM h4.1 hσa hx.2.1 hx.1]
          have hσa_c : σ a ≠ c := fun h => h4.2.2.1 (((pm_eq_iff hσPM).mp h).symm.trans hσc)
          have hσa_d : σ a ≠ d := fun h => h4.2.1 (((pm_eq_iff hσPM).mp h).symm.trans ((pm_eq_iff hσPM).mp hσc))
          have hσb_c : σ b ≠ c := fun h => h4.2.2.2.2.1 (((pm_eq_iff hσPM).mp h).symm.trans hσc)
          have hσb_d : σ b ≠ d := fun h => h4.2.2.2.1 (((pm_eq_iff hσPM).mp h).symm.trans ((pm_eq_iff hσPM).mp hσc))
          constructor
          · exact And.left
          · intro h; refine ⟨h, ?_⟩
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1⟩
            · exact ⟨h4.2.2.2.1, h4.2.2.2.2.1, h4.2.1, h4.2.2.1⟩
            · exact ⟨hσa_c, hσa_d, hσb_c, hσb_d⟩
            · exact ⟨hσb_c, hσb_d, hσa_c, hσa_d⟩
        simp [hiff]
      rw [hcongr]
      have h1 := applyK_T_sum_indEdge (by omega) hcard h4.1 hσ
      rw [applyK_T_sum_eq _ hσ] at h1
      simpa [ind1, indEdge, hσa] using h1
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      refine if_neg fun ⟨hab', hcd'⟩ => ?_
      have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.1.symm
      have hσc : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp h1]; exact h4.2.2.1
      rcases swapStep_two_diff_imp hσPM h4 hσa hσc hx.2.1 hx.1 hab' hcd' with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact h2 hb
      · exact h4.2.2.2.2.2 (h1.symm.trans ha)
    · refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      refine if_neg fun ⟨hab', hcd'⟩ => ?_
      have hσa : σ a ≠ b := fun h => h4.2.2.1 (((pm_eq_iff hσPM).mp h).symm.trans h1)
      have hσc : σ c ≠ d := fun h => h4.2.2.2.1 (σ.injective (h1.trans h.symm))
      rcases swapStep_two_diff_imp hσPM h4 hσa hσc hx.2.1 hx.1 hab' hcd' with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact h2 ha
      · exact h4.2.2.2.2.2 (hb.symm.trans h1)
    · refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      refine if_neg fun ⟨hab', hcd'⟩ => ?_
      have hσa : σ a ≠ b := by rw [h1]; exact h4.2.2.2.2.1.symm
      have hσc : σ c ≠ d := fun h => h4.2.1 (σ.injective (h1.trans h.symm))
      rcases swapStep_two_diff_imp hσPM h4 hσa hσc hx.2.1 hx.1 hab' hcd' with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact h4.2.2.2.2.2 (ha.symm.trans h1)
      · exact h2 hb
    · refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      refine if_neg fun ⟨hab', hcd'⟩ => ?_
      have hσa : σ a ≠ b := fun h => h4.2.1 (((pm_eq_iff hσPM).mp h).symm.trans h1)
      have hσc : σ c ≠ d := by rw [(pm_eq_iff hσPM).mp h1]; exact h4.2.2.2.2.1
      rcases swapStep_two_diff_imp hσPM h4 hσa hσc hx.2.1 hx.1 hab' hcd' with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact h4.2.2.2.2.2 (h1.symm.trans hb)
      · exact h2 ha
  · rintro ⟨h1, h2, h3, _, h6, _⟩
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    refine if_neg fun ⟨hab', hcd'⟩ => ?_
    rcases swapStep_two_diff_imp hσPM h4 h1 h2 hx.2.1 hx.1 hab' hcd' with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact h3 ha
    · exact h6 ha

/-- Double swap step `swapStep (swapStep σ v x) v y`. -/
abbrev dStep {α : Type} [DecidableEq α] (σ : Equiv.Perm α) (v x y : α) : Equiv.Perm α :=
  swapStep (swapStep σ v x) v y

lemma dStep_apply_v {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v x y : α} (hyv : y ≠ v) : dStep σ v x y v = y :=
  swapStep_apply_self (isPM_swapStep hσ v x) hyv

lemma dStep_apply_y {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v x y : α} (hyv : y ≠ v) : dStep σ v x y y = v :=
  swapStep_apply_target (isPM_swapStep hσ v x) hyv

lemma dStep_apply_x {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v x y : α} (hxv : x ≠ v) (hyv : y ≠ v) (hyx : y ≠ x) (hyσv : y ≠ σ v) (hyσx : y ≠ σ x) :
    dStep σ v x y x = σ y := by
  have h1 := swapStep_apply_old (isPM_swapStep hσ v x) hyv
  rw [swapStep_apply_self hσ hxv, swapStep_apply_other hσ hyv hyσv hyx hyσx] at h1
  exact h1

lemma dStep_apply_σy {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v x y : α} (hxv : x ≠ v) (hyv : y ≠ v) (hyx : y ≠ x) (hyσv : y ≠ σ v) (hyσx : y ≠ σ x) :
    dStep σ v x y (σ y) = x :=
  (pm_eq_iff (isPM_swapStep (isPM_swapStep hσ v x) v y)).mp
    (dStep_apply_x hσ hxv hyv hyx hyσv hyσx)

lemma dStep_apply_σv {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v x y : α} (hxv : x ≠ v) (hxσv : x ≠ σ v) (hyv : y ≠ v) (hyx : y ≠ x)
    (hyσv : y ≠ σ v) (hyσx : y ≠ σ x) :
    dStep σ v x y (σ v) = σ x := by
  have hη : IsPM (swapStep σ v x) := isPM_swapStep hσ v x
  have hηv : swapStep σ v x v = x := swapStep_apply_self hσ hxv
  have hηy : swapStep σ v x y = σ y := swapStep_apply_other hσ hyv hyσv hyx hyσx
  have h1 : σ v ≠ v := hσ.2 v
  have h2 : σ v ≠ swapStep σ v x v := by rw [hηv]; exact hxσv.symm
  have h3 : σ v ≠ y := hyσv.symm
  have h4 : σ v ≠ swapStep σ v x y := by rw [hηy]; exact fun h => hyv (σ.injective h.symm)
  rw [swapStep_apply_other hη h1 h2 h3 h4, swapStep_apply_old hσ hxv]

lemma dStep_apply_σx {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v x y : α} (hxv : x ≠ v) (hxσv : x ≠ σ v) (hyv : y ≠ v) (hyx : y ≠ x)
    (hyσv : y ≠ σ v) (hyσx : y ≠ σ x) :
    dStep σ v x y (σ x) = σ v :=
  (pm_eq_iff (isPM_swapStep (isPM_swapStep hσ v x) v y)).mp
    (dStep_apply_σv hσ hxv hxσv hyv hyx hyσv hyσx)

lemma dStep_apply_other {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {v x y z : α} (hxv : x ≠ v) (hyv : y ≠ v) (hyx : y ≠ x) (hyσv : y ≠ σ v) (hyσx : y ≠ σ x)
    (hzv : z ≠ v) (hzσv : z ≠ σ v) (hzx : z ≠ x) (hzσx : z ≠ σ x)
    (hzy : z ≠ y) (hzσy : z ≠ σ y) :
    dStep σ v x y z = σ z := by
  have hη : IsPM (swapStep σ v x) := isPM_swapStep hσ v x
  have hηv : swapStep σ v x v = x := swapStep_apply_self hσ hxv
  have hηy : swapStep σ v x y = σ y := swapStep_apply_other hσ hyv hyσv hyx hyσx
  rw [swapStep_apply_other hη hzv (by rw [hηv]; exact hzx) hzy (by rw [hηy]; exact hzσy),
    swapStep_apply_other hσ hzv hzσv hzx hzσx]

lemma dStep_eq_iff_same {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {a b v x y : α} (hσa : σ a = b)
    (hxv : x ≠ v) (hxσv : x ≠ σ v) (hyv : y ≠ v) (hyx : y ≠ x)
    (hyσv : y ≠ σ v) (hyσx : y ≠ σ x) :
    dStep σ v x y a = b ↔ v ≠ a ∧ v ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  have hσb : σ b = a := (pm_eq_iff hσ).mp hσa
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; subst h; rw [dStep_apply_v hσ hyv] at heq; exact hyσv (heq.trans hσa.symm)
    · intro h
      have h1 := dStep_apply_σv hσ hxv hxσv hyv hyx hyσv hyσx
      rw [h, hσb] at h1; rw [h, h1] at heq
      exact hxσv (by rw [h, hσb]; exact σ.injective (heq.trans hσa.symm))
    · intro h
      have h1 := dStep_apply_x hσ hxv hyv hyx hyσv hyσx
      rw [h] at h1 heq; rw [h1] at heq
      exact hyx (by rw [h]; exact σ.injective (heq.trans hσa.symm))
    · intro h
      have h1 := dStep_apply_σx hσ hxv hxσv hyv hyx hyσv hyσx
      rw [h, hσb] at h1; rw [h, h1] at heq
      exact hxσv (h.trans heq.symm)
    · intro h
      have h1 := dStep_apply_y (x := x) hσ hyv
      rw [h] at h1 heq; rw [h1] at heq
      exact hyσv (by rw [h, heq, hσb])
    · intro h
      have h1 := dStep_apply_σy hσ hxv hyv hyx hyσv hyσx
      rw [h, hσb] at h1; rw [h, h1] at heq
      exact hyx (by rw [h, heq])
  · rintro ⟨hva, hvb, hxa, hxb, hya, hyb⟩
    have h1 : a ≠ σ v := fun h => hvb (hσa.symm.trans (by rw [h, pm_invol hσ])).symm
    have h2 : a ≠ σ x := fun h => hxb (hσa.symm.trans (by rw [h, pm_invol hσ])).symm
    have h3 : a ≠ σ y := fun h => hyb (hσa.symm.trans (by rw [h, pm_invol hσ])).symm
    rw [dStep_apply_other hσ hxv hyv hyx hyσv hyσx hva.symm h1 hxa.symm h2 hya.symm h3, hσa]

lemma dStep_eq_iff_diff {α : Type} [DecidableEq α] {σ : Equiv.Perm α} (hσ : IsPM σ)
    {a b v x y : α} (hσa : σ a ≠ b)
    (hxv : x ≠ v) (hxσv : x ≠ σ v) (hyv : y ≠ v) (hyx : y ≠ x)
    (hyσv : y ≠ σ v) (hyσx : y ≠ σ x) :
    dStep σ v x y a = b ↔
      (v = a ∧ y = b) ∨ (v = b ∧ y = a) ∨
      (v = σ a ∧ x = σ b) ∨ (v = σ b ∧ x = σ a) ∨
      (x = a ∧ y = σ b) ∨ (x = b ∧ y = σ a) := by
  constructor
  · intro heq
    by_cases h1 : a = v
    · subst h1; rw [dStep_apply_v hσ hyv] at heq; exact Or.inl ⟨rfl, heq⟩
    · by_cases h2 : a = y
      · subst h2; rw [dStep_apply_y hσ hyv] at heq; exact Or.inr (Or.inl ⟨heq, rfl⟩)
      · by_cases h3 : a = σ v
        · have hv : v = σ a := by rw [h3, pm_invol hσ]
          rw [h3, dStep_apply_σv hσ hxv hxσv hyv hyx hyσv hyσx] at heq
          exact Or.inr (Or.inr (Or.inl ⟨hv, ((pm_eq_iff hσ).mp heq).symm⟩))
        · by_cases h4 : a = σ x
          · have hx : x = σ a := by rw [h4, pm_invol hσ]
            rw [h4, dStep_apply_σx hσ hxv hxσv hyv hyx hyσv hyσx] at heq
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨((pm_eq_iff hσ).mp heq).symm, hx⟩)))
          · by_cases h5 : a = x
            · subst h5; rw [dStep_apply_x hσ hxv hyv hyx hyσv hyσx] at heq
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ((pm_eq_iff hσ).mp heq).symm⟩))))
            · by_cases h6 : a = σ y
              · have hy : y = σ a := by rw [h6, pm_invol hσ]
                rw [h6, dStep_apply_σy hσ hxv hyv hyx hyσv hyσx] at heq
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨heq, hy⟩))))
              · rw [dStep_apply_other hσ hxv hyv hyx hyσv hyσx h1 h3 h5 h4 h2 h6] at heq
                exact (hσa heq).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact dStep_apply_v hσ hyv
    · exact dStep_apply_y hσ hyv
    · have h1 := dStep_apply_σv hσ hxv hxσv hyv hyx hyσv hyσx
      rwa [pm_invol hσ, pm_invol hσ] at h1
    · have h1 := dStep_apply_σx hσ hxv hxσv hyv hyx hyσv hyσx
      rwa [pm_invol hσ, pm_invol hσ] at h1
    · rw [dStep_apply_x hσ hxv hyv hyx hyσv hyσx, pm_invol hσ]
    · have h1 := dStep_apply_σy hσ hxv hyv hyx hyσv hyσx
      rwa [pm_invol hσ] at h1

/-- Exact degree-1 formula for `B_sum` (`k ≥ 3`). -/
lemma applyK_B_sum_indEdge {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) {a b : α} (hab : a ≠ b)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK B_sum (indEdge a b) σ =
      12 * ((k : ℝ) - 2) * ind1 σ +
        ((2 * (k : ℝ) - 2) * (2 * (k : ℝ) - 4) * (2 * (k : ℝ) - 6) -
          12 * ((k : ℝ) - 2)) * indEdge a b σ := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  rw [applyK_B_sum_eq _ hσ]
  unfold ind1 indEdge
  by_cases hσa : σ a = b
  · rw [if_pos hσa]
    let E := (Finset.univ.erase a).erase b
    have hE_card : E.card = 2 * k - 2 := by
      have h1 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, hcard]; omega
    have hcongr : ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
        ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          (if dStep σ v x y a = b then (1 : ℝ) else 0) =
        ∑ v ∈ E, ∑ x ∈ (E.erase v).erase (σ v),
          ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) := by
      have hf : Finset.univ.filter (fun v : α => v ≠ a ∧ v ≠ b) = E := by
        ext v; simp only [E, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]; tauto
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : ∀ x ∈ (Finset.univ.erase v).erase (σ v),
          ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if dStep σ v x y a = b then (1 : ℝ) else 0) =
          if (v ≠ a ∧ v ≠ b) ∧ (x ≠ a ∧ x ≠ b) then
            ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ)
          else 0 := by
        intro x hx
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        have hy_congr : ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if dStep σ v x y a = b then (1 : ℝ) else 0) =
            ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
              (if (v ≠ a ∧ v ≠ b) ∧ (x ≠ a ∧ x ≠ b) ∧ (y ≠ a ∧ y ≠ b) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun y hy => by
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
            have hiff : dStep σ v x y a = b ↔
                (v ≠ a ∧ v ≠ b) ∧ (x ≠ a ∧ x ≠ b) ∧ (y ≠ a ∧ y ≠ b) := by
              rw [dStep_eq_iff_same hσPM hσa hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1]; tauto
            simp only [hiff]
        rw [hy_congr]
        by_cases hvx : (v ≠ a ∧ v ≠ b) ∧ (x ≠ a ∧ x ≠ b)
        · rw [if_pos hvx]
          have hc : ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
              (if (v ≠ a ∧ v ≠ b) ∧ (x ≠ a ∧ x ≠ b) ∧ (y ≠ a ∧ y ≠ b) then (1 : ℝ) else 0) =
              ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
                (if y ≠ a ∧ y ≠ b then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun y _ => by simp [hvx]
          rw [hc, ← Finset.sum_filter]
          congr 1; ext y; simp only [E, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
        · rw [if_neg hvx]
          exact Finset.sum_eq_zero fun y _ => if_neg fun h => hvx ⟨h.1, h.2.1⟩
      rw [Finset.sum_congr rfl h1]
      by_cases hv : v ≠ a ∧ v ≠ b
      · rw [if_pos hv]
        have hc : ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if (v ≠ a ∧ v ≠ b) ∧ (x ≠ a ∧ x ≠ b) then
              ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) else 0) =
            ∑ x ∈ (Finset.univ.erase v).erase (σ v),
              (if x ≠ a ∧ x ≠ b then
                ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ => by simp [hv]
        rw [hc, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun x _ => by rw [hf]
        ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      · rw [if_neg hv]
        exact Finset.sum_eq_zero fun x _ => if_neg fun h => hv h.1
    rw [hcongr]
    have hE_σ : ∀ z ∈ E, σ z ∈ E := by
      intro z hz
      simp only [E, Finset.mem_erase, Finset.mem_univ, and_true] at hz ⊢
      exact ⟨fun h => hz.2 (σ.injective (h.trans hσa.symm)),
        fun h => hz.1 (σ.injective (h.trans ((pm_eq_iff hσPM).mp hσa).symm))⟩
    have hsum_y : ∀ v ∈ E, ∀ x ∈ (E.erase v).erase (σ v),
        ∑ _y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) = 2 * (k : ℝ) - 6 := by
      intro v hv x hx
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : σ v ∈ E.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, hE_σ v hv⟩
      have h2 : x ∈ (E.erase v).erase (σ v) := Finset.mem_erase.mpr ⟨hx.1, Finset.mem_erase.mpr ⟨hx.2.1, hx.2.2⟩⟩
      have h3 : σ x ∈ ((E.erase v).erase (σ v)).erase x :=
        Finset.mem_erase.mpr ⟨hσPM.2 x, Finset.mem_erase.mpr ⟨fun h => hx.2.1 (σ.injective h),
          Finset.mem_erase.mpr ⟨fun h => hx.1 ((pm_eq_iff hσPM).mp h).symm, hE_σ x hx.2.2⟩⟩⟩
      rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
        Finset.card_erase_of_mem hv, hE_card]
      have hnat : 2 * k - 2 - 1 - 1 - 1 - 1 = 2 * k - 6 := by omega
      rw [hnat, Nat.cast_sub (by omega)]; push_cast; ring
    have hsum_x : ∀ v ∈ E,
        ∑ x ∈ (E.erase v).erase (σ v),
          ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) =
        (2 * (k : ℝ) - 4) * (2 * (k : ℝ) - 6) := by
      intro v hv
      rw [Finset.sum_congr rfl (hsum_y v hv), Finset.sum_const, nsmul_eq_mul]
      have h1 : σ v ∈ E.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, hE_σ v hv⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hv, hE_card]
      have hnat : 2 * k - 2 - 1 - 1 = 2 * k - 4 := by omega
      rw [hnat, Nat.cast_sub (by omega)]; push_cast; ring
    rw [Finset.sum_congr rfl hsum_x, Finset.sum_const, nsmul_eq_mul, hE_card,
      Nat.cast_sub (by omega)]
    push_cast; ring
  · rw [if_neg hσa]
    have h4 : Distinct4 a b (σ a) (σ b) :=
      ⟨hab, (hσPM.2 a).symm, fun h => hσa ((pm_eq_iff hσPM).mp h.symm),
       Ne.symm hσa, (hσPM.2 b).symm, fun h => hab (σ.injective h)⟩
    rcases h4 with ⟨h_ab, h_aσa, h_aσb, h_bσa, h_bσb, h_σaσb⟩
    let S4 := (((Finset.univ.erase a).erase b).erase (σ a)).erase (σ b)
    have hS4_card : S4.card = 2 * k - 4 := by
      have hm1 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h_ab.symm, Finset.mem_univ _⟩
      have hm2 : σ a ∈ (Finset.univ.erase a).erase b :=
        Finset.mem_erase.mpr ⟨h_bσa.symm, Finset.mem_erase.mpr ⟨h_aσa.symm, Finset.mem_univ _⟩⟩
      have hm3 : σ b ∈ ((Finset.univ.erase a).erase b).erase (σ a) :=
        Finset.mem_erase.mpr ⟨h_σaσb.symm, Finset.mem_erase.mpr ⟨h_bσb.symm,
          Finset.mem_erase.mpr ⟨h_aσb.symm, Finset.mem_univ _⟩⟩⟩
      rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2,
        Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, hcard]; omega
    have hv_val : ∀ v : α,
        ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if dStep σ v x y a = b then (1 : ℝ) else 0) =
        if v = a ∨ v = b ∨ v = σ a ∨ v = σ b then (2 * (k : ℝ) - 4) else 2 := by
      intro v
      have hcongr : ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if dStep σ v x y a = b then (1 : ℝ) else 0) =
          ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
              (if (v = a ∧ y = b) ∨ (v = b ∧ y = a) ∨
                  (v = σ a ∧ x = σ b) ∨ (v = σ b ∧ x = σ a) ∨
                  (x = a ∧ y = σ b) ∨ (x = b ∧ y = σ a) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
          simp only [dStep_eq_iff_diff hσPM hσa hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1]
      rw [hcongr]
      by_cases hva : v = a
      · rw [hva, if_pos (Or.inl rfl)]
        have hinner : ∀ x ∈ (Finset.univ.erase a).erase (σ a),
            ∑ y ∈ (((Finset.univ.erase a).erase (σ a)).erase x).erase (σ x),
              (if (a = a ∧ y = b) ∨ (a = b ∧ y = a) ∨ (a = σ a ∧ x = σ b) ∨
                  (a = σ b ∧ x = σ a) ∨ (x = a ∧ y = σ b) ∨ (x = b ∧ y = σ a)
                then (1 : ℝ) else 0) =
            if x ≠ b ∧ x ≠ σ b then 1 else 0 := by
          intro x hx
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          by_cases hxb : x = b
          · rw [hxb, if_neg (by simp)]
            exact Finset.sum_eq_zero fun y hy => by
              rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
              simp [hy.2.1, hy.2.2.1, h_ab, h_ab.symm, h_aσa, h_aσb]
          · by_cases hxσb : x = σ b
            · rw [hxσb, if_neg (by simp)]
              exact Finset.sum_eq_zero fun y hy => by
                rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
                  pm_invol hσPM] at hy
                simp [hy.1, h_ab, h_aσa, h_aσb, h_aσb.symm, h_bσb.symm]
            · rw [if_pos ⟨hxb, hxσb⟩]
              have hb_in : b ∈ (((Finset.univ.erase a).erase (σ a)).erase x).erase (σ x) := by
                rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
                exact ⟨fun h => hxσb ((pm_eq_iff hσPM).mp h.symm).symm, Ne.symm hxb,
                  h_bσa, h_ab.symm, Finset.mem_univ _⟩
              rw [Finset.sum_eq_single b]
              · simp
              · intro y _ hyb; simp [hyb, hx.2.1, hxb, h_ab, h_aσa, h_aσb]
              · intro h; exact (h hb_in).elim
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : ((Finset.univ.erase a).erase (σ a)).filter (fun x : α => x ≠ b ∧ x ≠ σ b) = S4 := by
          ext x; simp only [S4, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
        rw [hf, hS4_card, Nat.cast_sub (by omega)]; push_cast; ring
      · by_cases hvb : v = b
        · rw [hvb, if_pos (Or.inr (Or.inl rfl))]
          have hinner : ∀ x ∈ (Finset.univ.erase b).erase (σ b),
              ∑ y ∈ (((Finset.univ.erase b).erase (σ b)).erase x).erase (σ x),
                (if (b = a ∧ y = b) ∨ (b = b ∧ y = a) ∨ (b = σ a ∧ x = σ b) ∨
                    (b = σ b ∧ x = σ a) ∨ (x = a ∧ y = σ b) ∨ (x = b ∧ y = σ a)
                  then (1 : ℝ) else 0) =
              if x ≠ a ∧ x ≠ σ a then 1 else 0 := by
            intro x hx
            rw [Finset.mem_erase, Finset.mem_erase] at hx
            by_cases hxa : x = a
            · rw [hxa, if_neg (by simp)]
              exact Finset.sum_eq_zero fun y hy => by
                rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
                simp [hy.2.1, hy.2.2.1, h_ab, h_ab.symm, h_bσa, h_bσb]
            · by_cases hxσa : x = σ a
              · rw [hxσa, if_neg (by simp)]
                exact Finset.sum_eq_zero fun y hy => by
                  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
                    pm_invol hσPM] at hy
                  simp [hy.1, h_ab.symm, h_bσa, h_bσa.symm, h_bσb, h_aσa.symm]
              · rw [if_pos ⟨hxa, hxσa⟩]
                have ha_in : a ∈ (((Finset.univ.erase b).erase (σ b)).erase x).erase (σ x) := by
                  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
                  exact ⟨fun h => hxσa ((pm_eq_iff hσPM).mp h.symm).symm, Ne.symm hxa,
                    h_aσb, h_ab, Finset.mem_univ _⟩
                rw [Finset.sum_eq_single a]
                · simp
                · intro y _ hya; simp [hya, hx.2.1, hxa, h_ab.symm, h_bσa, h_bσb]
                · intro h; exact (h ha_in).elim
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hf : ((Finset.univ.erase b).erase (σ b)).filter (fun x : α => x ≠ a ∧ x ≠ σ a) = S4 := by
            ext x; simp only [S4, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
          rw [hf, hS4_card, Nat.cast_sub (by omega)]; push_cast; ring
        · by_cases hvσa : v = σ a
          · rw [hvσa, if_pos (Or.inr (Or.inr (Or.inl rfl)))]
            have hσb_in : σ b ∈ (Finset.univ.erase (σ a)).erase (σ (σ a)) := by
              rw [pm_invol hσPM]
              exact Finset.mem_erase.mpr ⟨h_aσb.symm, Finset.mem_erase.mpr ⟨h_σaσb.symm, Finset.mem_univ _⟩⟩
            rw [Finset.sum_eq_single (σ b)]
            · have hset : (((Finset.univ.erase (σ a)).erase (σ (σ a))).erase (σ b)).erase (σ (σ b)) = S4 := by
                ext y; simp only [S4, pm_invol hσPM, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
              have h1 : ∀ y ∈ (((Finset.univ.erase (σ a)).erase (σ (σ a))).erase (σ b)).erase (σ (σ b)),
                  (if (σ a = a ∧ y = b) ∨ (σ a = b ∧ y = a) ∨ (σ a = σ a ∧ σ b = σ b) ∨
                      (σ a = σ b ∧ σ b = σ a) ∨ (σ b = a ∧ y = σ b) ∨ (σ b = b ∧ y = σ a)
                    then (1 : ℝ) else 0) = 1 := fun _ _ => by simp
              rw [Finset.sum_congr rfl h1, hset, Finset.sum_const, nsmul_eq_mul, mul_one,
                hS4_card, Nat.cast_sub (by omega)]; push_cast; ring
            · intro x hx hne
              rw [Finset.mem_erase, Finset.mem_erase, pm_invol hσPM] at hx
              exact Finset.sum_eq_zero fun y hy => by
                rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
                  pm_invol hσPM] at hy
                simp [h_aσa.symm, h_bσa.symm, h_σaσb, hne, hx.1, hy.2.2.2.1]
            · intro h; exact (h hσb_in).elim
          · by_cases hvσb : v = σ b
            · rw [hvσb, if_pos (Or.inr (Or.inr (Or.inr rfl)))]
              have hσa_in : σ a ∈ (Finset.univ.erase (σ b)).erase (σ (σ b)) := by
                rw [pm_invol hσPM]
                exact Finset.mem_erase.mpr ⟨h_bσa.symm, Finset.mem_erase.mpr ⟨h_σaσb, Finset.mem_univ _⟩⟩
              rw [Finset.sum_eq_single (σ a)]
              · have hset : (((Finset.univ.erase (σ b)).erase (σ (σ b))).erase (σ a)).erase (σ (σ a)) = S4 := by
                  ext y; simp only [S4, pm_invol hσPM, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
                have h1 : ∀ y ∈ (((Finset.univ.erase (σ b)).erase (σ (σ b))).erase (σ a)).erase (σ (σ a)),
                    (if (σ b = a ∧ y = b) ∨ (σ b = b ∧ y = a) ∨ (σ b = σ a ∧ σ a = σ b) ∨
                        (σ b = σ b ∧ σ a = σ a) ∨ (σ a = a ∧ y = σ b) ∨ (σ a = b ∧ y = σ a)
                      then (1 : ℝ) else 0) = 1 := fun _ _ => by simp
                rw [Finset.sum_congr rfl h1, hset, Finset.sum_const, nsmul_eq_mul, mul_one,
                  hS4_card, Nat.cast_sub (by omega)]; push_cast; ring
              · intro x hx hne
                rw [Finset.mem_erase, Finset.mem_erase, pm_invol hσPM] at hx
                exact Finset.sum_eq_zero fun y hy => by
                  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase,
                    pm_invol hσPM] at hy
                  simp [h_aσb.symm, h_bσb.symm, h_σaσb.symm, hne, hx.1, hy.2.2.2.1]
              · intro h; exact (h hσa_in).elim
            · rw [if_neg (by tauto)]
              have hvσ_a : a ≠ σ v := fun h => hvσa ((pm_eq_iff hσPM).mp h.symm).symm
              have hvσ_b : b ≠ σ v := fun h => hvσb ((pm_eq_iff hσPM).mp h.symm).symm
              have hvσ_σa : σ a ≠ σ v := fun h => hva (σ.injective h.symm)
              have hvσ_σb : σ b ≠ σ v := fun h => hvb (σ.injective h.symm)
              have ha_in : a ∈ (Finset.univ.erase v).erase (σ v) :=
                Finset.mem_erase.mpr ⟨hvσ_a, Finset.mem_erase.mpr ⟨Ne.symm hva, Finset.mem_univ _⟩⟩
              have hb_in : b ∈ ((Finset.univ.erase v).erase (σ v)).erase a :=
                Finset.mem_erase.mpr ⟨h_ab.symm, Finset.mem_erase.mpr ⟨hvσ_b,
                  Finset.mem_erase.mpr ⟨Ne.symm hvb, Finset.mem_univ _⟩⟩⟩
              rw [← Finset.add_sum_erase _ _ ha_in, ← Finset.add_sum_erase _ _ hb_in]
              have hxa : ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase a).erase (σ a),
                  (if (v = a ∧ y = b) ∨ (v = b ∧ y = a) ∨ (v = σ a ∧ a = σ b) ∨
                      (v = σ b ∧ a = σ a) ∨ (a = a ∧ y = σ b) ∨ (a = b ∧ y = σ a)
                    then (1 : ℝ) else 0) = 1 := by
                have hmem : σ b ∈ (((Finset.univ.erase v).erase (σ v)).erase a).erase (σ a) := by
                  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
                  exact ⟨h_σaσb.symm, h_aσb.symm, hvσ_σb, Ne.symm hvσb, Finset.mem_univ _⟩
                rw [Finset.sum_eq_single (σ b)]
                · simp
                · intro y _ hy; simp [hva, hvb, hvσa, hvσb, hy, h_ab]
                · intro h; exact (h hmem).elim
              have hxb : ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase b).erase (σ b),
                  (if (v = a ∧ y = b) ∨ (v = b ∧ y = a) ∨ (v = σ a ∧ b = σ b) ∨
                      (v = σ b ∧ b = σ a) ∨ (b = a ∧ y = σ b) ∨ (b = b ∧ y = σ a)
                    then (1 : ℝ) else 0) = 1 := by
                have hmem : σ a ∈ (((Finset.univ.erase v).erase (σ v)).erase b).erase (σ b) := by
                  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
                  exact ⟨h_σaσb, h_bσa.symm, hvσ_σa, Ne.symm hvσa, Finset.mem_univ _⟩
                rw [Finset.sum_eq_single (σ a)]
                · simp
                · intro y _ hy; simp [hva, hvb, hvσa, hvσb, hy, h_ab.symm]
                · intro h; exact (h hmem).elim
              have hrest : ∑ x ∈ (((Finset.univ.erase v).erase (σ v)).erase a).erase b,
                  ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
                    (if (v = a ∧ y = b) ∨ (v = b ∧ y = a) ∨ (v = σ a ∧ x = σ b) ∨
                        (v = σ b ∧ x = σ a) ∨ (x = a ∧ y = σ b) ∨ (x = b ∧ y = σ a)
                      then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by
                  rw [Finset.mem_erase, Finset.mem_erase] at hx
                  simp [hva, hvb, hvσa, hvσb, hx.1, hx.2.1]
              rw [hxa, hxb, hrest]; norm_num
    rw [Finset.sum_congr rfl fun v _ => hv_val v]
    have ha_m : a ∈ (Finset.univ : Finset α) := Finset.mem_univ _
    have hb_m : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h_ab.symm, Finset.mem_univ _⟩
    have hσa_m : σ a ∈ (Finset.univ.erase a).erase b :=
      Finset.mem_erase.mpr ⟨h_bσa.symm, Finset.mem_erase.mpr ⟨h_aσa.symm, Finset.mem_univ _⟩⟩
    have hσb_m : σ b ∈ ((Finset.univ.erase a).erase b).erase (σ a) :=
      Finset.mem_erase.mpr ⟨h_σaσb.symm, Finset.mem_erase.mpr ⟨h_bσb.symm,
        Finset.mem_erase.mpr ⟨h_aσb.symm, Finset.mem_univ _⟩⟩⟩
    rw [← Finset.add_sum_erase _ _ ha_m, ← Finset.add_sum_erase _ _ hb_m,
      ← Finset.add_sum_erase _ _ hσa_m, ← Finset.add_sum_erase _ _ hσb_m]
    have hrest_sum : ∑ v ∈ S4, (if v = a ∨ v = b ∨ v = σ a ∨ v = σ b then (2 * (k : ℝ) - 4) else 2) =
        ∑ _v ∈ S4, (2 : ℝ) :=
      Finset.sum_congr rfl fun v hv => by
        simp only [S4, Finset.mem_erase, Finset.mem_univ, and_true] at hv
        rw [if_neg (by tauto)]
    change (if a = a ∨ _ then _ else _) + ((if b = a ∨ _ then _ else _) +
      ((if σ a = a ∨ _ then _ else _) + ((if σ b = a ∨ _ then _ else _) + ∑ v ∈ S4, _))) = _
    rw [hrest_sum, Finset.sum_const, nsmul_eq_mul, hS4_card, Nat.cast_sub (by omega)]
    simp only [true_or, or_true, ↓reduceIte]
    push_cast; ring

/-! ### Exact Degree-2 Formula for `B_sum` (5 small case lemmas) -/

lemma applyK_B_sum_indPair_m1 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d : α} (h4 : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) (hσa : σ a = b) (hσc : σ c = d) :
    applyK B_sum (indPair a b c d) σ = 8 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  rw [applyK_B_sum_eq _ hσ]
  unfold indPair
  let E := (((Finset.univ.erase a).erase b).erase c).erase d
  have hE_card : E.card = 2 * k - 4 := by
    have hm1 : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h4.1.symm, Finset.mem_univ _⟩
    have hm2 : c ∈ (Finset.univ.erase a).erase b :=
      Finset.mem_erase.mpr ⟨h4.2.2.2.1.symm, Finset.mem_erase.mpr ⟨h4.2.1.symm, Finset.mem_univ _⟩⟩
    have hm3 : d ∈ ((Finset.univ.erase a).erase b).erase c :=
      Finset.mem_erase.mpr ⟨h4.2.2.2.2.2.symm, Finset.mem_erase.mpr ⟨h4.2.2.2.2.1.symm,
        Finset.mem_erase.mpr ⟨h4.2.2.1.symm, Finset.mem_univ _⟩⟩⟩
    rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]; omega
  have hE_σ : ∀ z ∈ E, σ z ∈ E := by
    intro z hz
    simp only [E, Finset.mem_erase, Finset.mem_univ, and_true] at hz ⊢
    exact ⟨fun h => hz.2.1 (σ.injective (h.trans hσc.symm)),
      fun h => hz.1 (σ.injective (h.trans ((pm_eq_iff hσPM).mp hσc).symm)),
      fun h => hz.2.2.2 (σ.injective (h.trans hσa.symm)),
      fun h => hz.2.2.1 (σ.injective (h.trans ((pm_eq_iff hσPM).mp hσa).symm))⟩
  have hcongr : ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
      ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
        (if dStep σ v x y a = b ∧ dStep σ v x y c = d then (1 : ℝ) else 0) =
      ∑ v ∈ E, ∑ x ∈ (E.erase v).erase (σ v),
        ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) := by
    have hf : Finset.univ.filter (fun v : α => v ∈ E) = E := by ext v; simp
    rw [← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : ∀ x ∈ (Finset.univ.erase v).erase (σ v),
        ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          (if dStep σ v x y a = b ∧ dStep σ v x y c = d then (1 : ℝ) else 0) =
        if v ∈ E ∧ x ∈ E then
          ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ)
        else 0 := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      have hy_c : ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          (if dStep σ v x y a = b ∧ dStep σ v x y c = d then (1 : ℝ) else 0) =
          ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if v ∈ E ∧ x ∈ E ∧ y ∈ E then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun y hy => by
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
          have hiff : (dStep σ v x y a = b ∧ dStep σ v x y c = d) ↔ v ∈ E ∧ x ∈ E ∧ y ∈ E := by
            rw [dStep_eq_iff_same hσPM hσa hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1,
              dStep_eq_iff_same hσPM hσc hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1]
            simp only [E, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
          simp only [hiff]
      rw [hy_c]
      by_cases hvx : v ∈ E ∧ x ∈ E
      · rw [if_pos hvx]
        have hc : ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if v ∈ E ∧ x ∈ E ∧ y ∈ E then (1 : ℝ) else 0) =
            ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
              (if y ∈ E then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun y _ => by simp [hvx]
        rw [hc, ← Finset.sum_filter]
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      · rw [if_neg hvx]
        exact Finset.sum_eq_zero fun y _ => if_neg fun h => hvx ⟨h.1, h.2.1⟩
    rw [Finset.sum_congr rfl h1]
    by_cases hv : v ∈ E
    · rw [if_pos hv]
      have hc : ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          (if v ∈ E ∧ x ∈ E then ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) else 0) =
          ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if x ∈ E then ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun x _ => by simp [hv]
      rw [hc, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun x _ => by rw [hf]
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    · rw [if_neg hv]
      exact Finset.sum_eq_zero fun x _ => if_neg fun h => hv h.1
  rw [hcongr]
  have hsum_y : ∀ v ∈ E, ∀ x ∈ (E.erase v).erase (σ v),
      ∑ _y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) = 2 * (k : ℝ) - 8 := by
    intro v hv x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : σ v ∈ E.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, hE_σ v hv⟩
    have h2 : x ∈ (E.erase v).erase (σ v) := Finset.mem_erase.mpr ⟨hx.1, Finset.mem_erase.mpr ⟨hx.2.1, hx.2.2⟩⟩
    have h3 : σ x ∈ ((E.erase v).erase (σ v)).erase x :=
      Finset.mem_erase.mpr ⟨hσPM.2 x, Finset.mem_erase.mpr ⟨fun h => hx.2.1 (σ.injective h),
        Finset.mem_erase.mpr ⟨fun h => hx.1 ((pm_eq_iff hσPM).mp h).symm, hE_σ x hx.2.2⟩⟩⟩
    rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem hv, hE_card]
    have hnat : 2 * k - 4 - 1 - 1 - 1 - 1 = 2 * k - 8 := by omega
    rw [hnat, Nat.cast_sub (by omega)]; push_cast; ring
  have hsum_x : ∀ v ∈ E,
      ∑ x ∈ (E.erase v).erase (σ v),
        ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x), (1 : ℝ) =
      (2 * (k : ℝ) - 6) * (2 * (k : ℝ) - 8) := by
    intro v hv
    rw [Finset.sum_congr rfl (hsum_y v hv), Finset.sum_const, nsmul_eq_mul]
    have h1 : σ v ∈ E.erase v := Finset.mem_erase.mpr ⟨hσPM.2 v, hE_σ v hv⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hv, hE_card]
    have hnat : 2 * k - 4 - 1 - 1 = 2 * k - 6 := by omega
    rw [hnat, Nat.cast_sub (by omega)]; push_cast; ring
  rw [Finset.sum_congr rfl hsum_x, Finset.sum_const, nsmul_eq_mul, hE_card,
    Nat.cast_sub (by omega)]
  push_cast; ring

lemma applyK_B_sum_indPair_m2 {α : Type} [Fintype α] [DecidableEq α]
    {a b c d : α} (h4 : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) (hσa : σ a = c) (hσb : σ b = d) :
    applyK B_sum (indPair a b c d) σ = 0 := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hσc : σ c = a := (pm_eq_iff hσPM).mp hσa
  have hσd : σ d = b := (pm_eq_iff hσPM).mp hσb
  have hne : σ a ≠ b := by rw [hσa]; exact h4.2.2.2.1.symm
  rw [applyK_B_sum_eq _ hσ]
  unfold indPair
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hx
  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
  refine if_neg fun ⟨hab', hcd'⟩ => ?_
  rw [dStep_eq_iff_diff hσPM hne hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1] at hab'
  have hdc' : dStep σ v x y d = c :=
    (pm_eq_iff (isPM_swapStep (isPM_swapStep hσPM v x) v y)).mp hcd'
  rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := dStep_apply_σv hσPM hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
    rw [hσa, hcd'] at h1
    exact hy.2.1 (σ.injective (hσb.trans h1))
  · have h1 := dStep_apply_σv hσPM hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
    rw [hσb, hdc'] at h1
    exact hy.2.1 (σ.injective (hσa.trans h1))
  · have h1 := dStep_apply_v (x := σ b) hσPM hy.2.2.2.1
    rw [hσa] at hcd' h1; rw [hcd'] at h1
    exact hy.2.1 (h1.symm.trans hσb.symm)
  · have h1 := dStep_apply_v (x := σ a) hσPM hy.2.2.2.1
    rw [hσb] at hdc' h1; rw [hdc'] at h1
    exact hy.2.1 (h1.symm.trans hσa.symm)
  · have h1 := dStep_apply_y (x := x) hσPM hy.2.2.2.1
    rw [hσb] at hdc' h1; rw [hdc'] at h1
    exact hx.1 (by rw [h1.symm, hσc])
  · have h1 := dStep_apply_y (x := x) hσPM hy.2.2.2.1
    rw [hσa] at hcd' h1; rw [hcd'] at h1
    exact hx.1 (by rw [h1.symm, hσd])

lemma applyK_B_sum_indPair_e1 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d : α} (h4 : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) (hσa : σ a = b) (hσc : σ c ≠ d) :
    applyK B_sum (indPair a b c d) σ = 12 * ((k : ℝ) - 3) := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  rw [applyK_B_sum_eq _ hσ]
  unfold indPair
  let E := (Finset.univ.erase a).erase b
  let c' : Sub2 α a b := ⟨c, h4.2.1.symm, h4.2.2.2.1.symm⟩
  let d' : Sub2 α a b := ⟨d, h4.2.2.1.symm, h4.2.2.2.2.1.symm⟩
  have hcd' : c' ≠ d' := fun h => h4.2.2.2.2.2 (congrArg Subtype.val h)
  let σ' := restrict2 σ hσPM hσa
  have hσ'M : σ' ∈ M (Sub2 α a b) := mem_M_iff.mpr (isPM_restrict2 σ hσPM hσa)
  have hcard' : Fintype.card (Sub2 α a b) = 2 * (k - 1) := card_sub2 (by omega) h4.1
  have hsub := applyK_B_sum_indEdge (k := k - 1) (by omega) hcard' hcd' hσ'M
  rw [applyK_B_sum_eq _ hσ'M] at hsub
  have hσ'c : σ' c' ≠ d' := fun h => hσc (congrArg Subtype.val h)
  have hsub_val :
      ∑ v : Sub2 α a b, ∑ x ∈ (Finset.univ.erase v).erase (σ' v),
        ∑ y ∈ (((Finset.univ.erase v).erase (σ' v)).erase x).erase (σ' x),
          (if dStep σ' v x y c' = d' then (1 : ℝ) else 0) = 12 * ((k : ℝ) - 3) := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [ind1, indEdge, hσ'c, ↓reduceIte, mul_one, mul_zero, add_zero, hk1] at hsub
    linarith
  rw [← hsub_val]
  -- Reduce LHS to triple sum over E, then match with Sub2 α a b
  have hred : ∑ v : α, ∑ x ∈ (Finset.univ.erase v).erase (σ v),
      ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
        (if dStep σ v x y a = b ∧ dStep σ v x y c = d then (1 : ℝ) else 0) =
      ∑ v ∈ E, ∑ x ∈ (E.erase v).erase (σ v),
        ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x),
          (if dStep σ v x y c = d then (1 : ℝ) else 0) := by
    have hf : Finset.univ.filter (fun v : α => v ∈ E) = E := by ext v; simp
    rw [← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : ∀ x ∈ (Finset.univ.erase v).erase (σ v),
        ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          (if dStep σ v x y a = b ∧ dStep σ v x y c = d then (1 : ℝ) else 0) =
        if v ∈ E ∧ x ∈ E then
          ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x),
            (if dStep σ v x y c = d then (1 : ℝ) else 0)
        else 0 := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      have hy_c : ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          (if dStep σ v x y a = b ∧ dStep σ v x y c = d then (1 : ℝ) else 0) =
          ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if (v ∈ E ∧ x ∈ E) ∧ y ∈ E ∧ dStep σ v x y c = d then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun y hy => by
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
          have hiff : (dStep σ v x y a = b ∧ dStep σ v x y c = d) ↔
              (v ∈ E ∧ x ∈ E) ∧ y ∈ E ∧ dStep σ v x y c = d := by
            rw [dStep_eq_iff_same hσPM hσa hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1]
            simp only [E, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
          simp only [hiff]
      rw [hy_c]
      by_cases hvx : v ∈ E ∧ x ∈ E
      · rw [if_pos hvx]
        have hc : ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if (v ∈ E ∧ x ∈ E) ∧ y ∈ E ∧ dStep σ v x y c = d then (1 : ℝ) else 0) =
            ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
              (if y ∈ E then (if dStep σ v x y c = d then (1 : ℝ) else 0) else 0) :=
          Finset.sum_congr rfl fun y _ => by by_cases hyE : y ∈ E <;> simp [hvx, hyE]
        rw [hc, ← Finset.sum_filter]
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      · rw [if_neg hvx]
        exact Finset.sum_eq_zero fun y _ => if_neg fun h => hvx h.1
    rw [Finset.sum_congr rfl h1]
    by_cases hv : v ∈ E
    · rw [if_pos hv]
      have hc : ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          (if v ∈ E ∧ x ∈ E then
            ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x),
              (if dStep σ v x y c = d then (1 : ℝ) else 0) else 0) =
          ∑ x ∈ (Finset.univ.erase v).erase (σ v),
            (if x ∈ E then
              ∑ y ∈ (((E.erase v).erase (σ v)).erase x).erase (σ x),
                (if dStep σ v x y c = d then (1 : ℝ) else 0) else 0) :=
        Finset.sum_congr rfl fun x _ => by simp [hv]
      rw [hc, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun x _ => by rw [hf]
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    · rw [if_neg hv]
      exact Finset.sum_eq_zero fun x _ => if_neg fun h => hv h.1
  rw [hred]
  symm
  refine Finset.sum_nbij (fun v : Sub2 α a b => v.1) ?_ ?_ ?_ ?_
  · intro v _; simp only [E, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨v.2.2, v.2.1⟩
  · intro v₁ _ v₂ _ h; exact Subtype.ext h
  · intro v hv
    simp only [E, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hv
    exact ⟨⟨v, hv.2, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro v _
    refine Finset.sum_nbij (fun x : Sub2 α a b => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      simp only [E, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hx.1 (Subtype.ext h), fun h => hx.2.1 (Subtype.ext h), x.2.2, x.2.1⟩
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro x hx
      simp only [E, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      refine ⟨⟨x, hx.2.2.2, hx.2.2.1⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => hx.1 (congrArg Subtype.val h), fun h => hx.2.1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩
    · intro x _
      refine Finset.sum_nbij (fun y : Sub2 α a b => y.1) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
        simp only [E, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hy.1 (Subtype.ext h), fun h => hy.2.1 (Subtype.ext h),
          fun h => hy.2.2.1 (Subtype.ext h), fun h => hy.2.2.2.1 (Subtype.ext h), y.2.2, y.2.1⟩
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro y hy
        simp only [E, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hy
        refine ⟨⟨y, hy.2.2.2.2.2, hy.2.2.2.2.1⟩, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
        exact ⟨fun h => hy.1 (congrArg Subtype.val h), fun h => hy.2.1 (congrArg Subtype.val h),
          fun h => hy.2.2.1 (congrArg Subtype.val h), fun h => hy.2.2.2.1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩
      · intro y _
        have hσext : extend2 h4.1 σ' = σ := extend2_restrict2 σ hσPM hσa h4.1
        have hiff : dStep σ' v x y c' = d' ↔ dStep σ v.1 x.1 y.1 c = d := by
          have := congrArg (fun π : Equiv.Perm α => π c'.1)
            (by rw [extend2_swapStep h4.1, extend2_swapStep h4.1, hσext] :
              extend2 h4.1 (dStep σ' v x y) = dStep σ v.1 x.1 y.1)
          rw [extend2_apply_sub] at this
          rw [← this]
          exact Subtype.ext_iff
        simp only [hiff]

lemma applyK_B_sum_indPair_e2 {α : Type} [Fintype α] [DecidableEq α]
    {a b c d : α} (h4 : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) (hσa : σ a = c) (hσb : σ b ≠ d) :
    applyK B_sum (indPair a b c d) σ = 6 := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have hσc : σ c = a := (pm_eq_iff hσPM).mp hσa
  set p := σ b with hp
  set q := σ d with hq
  have hσp : σ p = b := by rw [hp, pm_invol hσPM]
  have hσq : σ q = d := by rw [hq, pm_invol hσPM]
  have hne_ab : σ a ≠ b := by rw [hσa]; exact h4.2.2.2.1.symm
  -- Six distinct vertices a, b, c, d, p, q
  have hpa : p ≠ a := fun h => h4.2.2.2.1 (hσa.symm.trans (by rw [← h, hσp])).symm
  have hpb : p ≠ b := hσPM.2 b
  have hpc : p ≠ c := fun h => h4.1 (σ.injective (hσa.trans h.symm))
  have hpd : p ≠ d := hσb
  have hqa : q ≠ a := fun h => h4.2.2.2.2.2 (hσa.symm.trans (by rw [← h, hσq]))
  have hqb : q ≠ b := fun h => hσb (by rw [hp, ← (pm_eq_iff hσPM).mp (hq.symm.trans h)])
  have hqc : q ≠ c := fun h => h4.2.2.1 (σ.injective (hσa.trans h.symm))
  have hqd : q ≠ d := hσPM.2 d
  have hpq : p ≠ q := fun h => h4.2.2.2.2.1 (σ.injective h)
  rw [applyK_B_sum_eq _ hσ]
  unfold indPair
  have hv_sum : ∀ v : α,
      ∑ x ∈ (Finset.univ.erase v).erase (σ v),
        ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          (if dStep σ v x y a = b ∧ dStep σ v x y c = d then (1 : ℝ) else 0) =
      if v ∈ ({a, b, c, d, p, q} : Finset α) then 1 else 0 := by
    intro v
    have hcongr : ∀ x ∈ (Finset.univ.erase v).erase (σ v),
        ∀ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
          (dStep σ v x y a = b ∧ dStep σ v x y c = d) ↔
          (v = a ∧ x = q ∧ y = b) ∨ (v = b ∧ x = d ∧ y = a) ∨
          (v = c ∧ x = p ∧ y = d) ∨ (v = p ∧ x = c ∧ y = q) ∨
          (v = q ∧ x = a ∧ y = p) ∨ (v = d ∧ x = b ∧ y = c) := by
      intro x hx y hy
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
      rw [dStep_eq_iff_diff hσPM hne_ab hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1]
      constructor
      · rintro ⟨hab', hcd'⟩
        rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 := dStep_apply_σv hσPM hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
          rw [hσa, hcd'] at h1
          exact Or.inl ⟨rfl, ((pm_eq_iff hσPM).mp h1.symm).symm, rfl⟩
        · have h1 := dStep_apply_σy hσPM hx.2.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
          rw [hσa, hcd'] at h1
          exact Or.inr (Or.inl ⟨rfl, h1.symm, rfl⟩)
        · have h1 := dStep_apply_v (x := σ b) hσPM hy.2.2.2.1
          rw [hσa] at hcd' h1; rw [hcd'] at h1
          exact Or.inr (Or.inr (Or.inl ⟨hσa, rfl, h1.symm⟩))
        · have h1 := dStep_apply_x hσPM hx.2.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
          rw [hσa] at hcd' h1; rw [hcd'] at h1
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hσa, ((pm_eq_iff hσPM).mp h1.symm).symm⟩)))
        · have h1 := dStep_apply_σx hσPM hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
          rw [hσa, hcd'] at h1
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨((pm_eq_iff hσPM).mp h1.symm).symm, rfl, rfl⟩))))
        · have h1 := dStep_apply_y (x := x) hσPM hy.2.2.2.1
          rw [hσa] at hcd' h1; rw [hcd'] at h1
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1.symm, rfl, hσa⟩))))
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
          have h1 := dStep_apply_σv hσPM hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
          rwa [hσa, hσq] at h1
        · refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
          have h1 := dStep_apply_σy hσPM hx.2.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
          rwa [hσa] at h1
        · refine ⟨Or.inr (Or.inr (Or.inl ⟨hσa.symm, rfl⟩)), ?_⟩
          exact dStep_apply_v hσPM hy.2.2.2.1
        · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hσa.symm⟩))), ?_⟩
          have h1 := dStep_apply_x hσPM hx.2.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
          rwa [hσq] at h1
        · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), ?_⟩
          have h1 := dStep_apply_σx hσPM hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1
          rwa [hσa, hσq] at h1
        · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hσa.symm⟩)))), ?_⟩
          exact dStep_apply_y hσPM hy.2.2.2.1
    have hcongr_sum :
        ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if dStep σ v x y a = b ∧ dStep σ v x y c = d then (1 : ℝ) else 0) =
        ∑ x ∈ (Finset.univ.erase v).erase (σ v),
          ∑ y ∈ (((Finset.univ.erase v).erase (σ v)).erase x).erase (σ x),
            (if (v = a ∧ x = q ∧ y = b) ∨ (v = b ∧ x = d ∧ y = a) ∨
                (v = c ∧ x = p ∧ y = d) ∨ (v = p ∧ x = c ∧ y = q) ∨
                (v = q ∧ x = a ∧ y = p) ∨ (v = d ∧ x = b ∧ y = c) then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        simp only [hcongr x hx y hy]
    rw [hcongr_sum]
    rcases h4 with ⟨h_ab, h_ac, h_ad, h_bc, h_bd, h_cd⟩
    by_cases hva : v = a
    · rw [hva, if_pos (by simp)]
      have hq_in : q ∈ (Finset.univ.erase a).erase (σ a) :=
        Finset.mem_erase.mpr ⟨by rw [hσa]; exact hqc, Finset.mem_erase.mpr ⟨hqa, Finset.mem_univ _⟩⟩
      rw [Finset.sum_eq_single q]
      · have hb_in : b ∈ (((Finset.univ.erase a).erase (σ a)).erase q).erase (σ q) := by
          rw [hσa, hσq, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
          exact ⟨h_bd, hqb.symm, h_bc, h_ab.symm, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single b]
        · simp
        · intro y _ hyb; simp [hyb, h_ab, h_ac, h_ad, hpa.symm, hqa.symm]
        · intro h; exact (h hb_in).elim
      · intro x _ hxq; exact Finset.sum_eq_zero fun y _ => by
          simp [hxq, h_ab, h_ac, h_ad, hpa.symm, hqa.symm]
      · intro h; exact (h hq_in).elim
    · by_cases hvb : v = b
      · rw [hvb, if_pos (by simp)]
        have hd_in : d ∈ (Finset.univ.erase b).erase (σ b) :=
          Finset.mem_erase.mpr ⟨hpd.symm, Finset.mem_erase.mpr ⟨h_bd.symm, Finset.mem_univ _⟩⟩
        rw [Finset.sum_eq_single d]
        · have ha_in : a ∈ (((Finset.univ.erase b).erase (σ b)).erase d).erase (σ d) := by
            rw [← hp, ← hq, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
            exact ⟨hqa.symm, h_ad, hpa.symm, h_ab, Finset.mem_univ _⟩
          rw [Finset.sum_eq_single a]
          · simp
          · intro y _ hya; simp [hya, h_ab.symm, h_bc, h_bd, hpb.symm, hqb.symm]
          · intro h; exact (h ha_in).elim
        · intro x _ hxd; exact Finset.sum_eq_zero fun y _ => by
            simp [hxd, h_ab.symm, h_bc, h_bd, hpb.symm, hqb.symm]
        · intro h; exact (h hd_in).elim
      · by_cases hvc : v = c
        · rw [hvc, if_pos (by simp)]
          have hp_in : p ∈ (Finset.univ.erase c).erase (σ c) :=
            Finset.mem_erase.mpr ⟨by rw [hσc]; exact hpa, Finset.mem_erase.mpr ⟨hpc, Finset.mem_univ _⟩⟩
          rw [Finset.sum_eq_single p]
          · have hd_in : d ∈ (((Finset.univ.erase c).erase (σ c)).erase p).erase (σ p) := by
              rw [hσc, hσp, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
              exact ⟨h_bd.symm, hpd.symm, h_ad.symm, h_cd.symm, Finset.mem_univ _⟩
            rw [Finset.sum_eq_single d]
            · simp
            · intro y _ hyd; simp [hyd, h_ac.symm, h_bc.symm, h_cd, hpc.symm, hqc.symm]
            · intro h; exact (h hd_in).elim
          · intro x _ hxp; exact Finset.sum_eq_zero fun y _ => by
              simp [hxp, h_ac.symm, h_bc.symm, h_cd, hpc.symm, hqc.symm]
          · intro h; exact (h hp_in).elim
        · by_cases hvd : v = d
          · rw [hvd, if_pos (by simp)]
            have hb_in : b ∈ (Finset.univ.erase d).erase (σ d) :=
              Finset.mem_erase.mpr ⟨hqb.symm, Finset.mem_erase.mpr ⟨h_bd, Finset.mem_univ _⟩⟩
            rw [Finset.sum_eq_single b]
            · have hc_in : c ∈ (((Finset.univ.erase d).erase (σ d)).erase b).erase (σ b) := by
                rw [← hq, ← hp, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
                exact ⟨hpc.symm, h_bc.symm, hqc.symm, h_cd, Finset.mem_univ _⟩
              rw [Finset.sum_eq_single c]
              · simp
              · intro y _ hyc; simp [hyc, h_ad.symm, h_bd.symm, h_cd.symm, hpd.symm, hqd.symm]
              · intro h; exact (h hc_in).elim
            · intro x _ hxb; exact Finset.sum_eq_zero fun y _ => by
                simp [hxb, h_ad.symm, h_bd.symm, h_cd.symm, hpd.symm, hqd.symm]
            · intro h; exact (h hb_in).elim
          · by_cases hvp : v = p
            · rw [hvp, if_pos (by simp)]
              have hc_in : c ∈ (Finset.univ.erase p).erase (σ p) :=
                Finset.mem_erase.mpr ⟨by rw [hσp]; exact h_bc.symm, Finset.mem_erase.mpr ⟨hpc.symm, Finset.mem_univ _⟩⟩
              rw [Finset.sum_eq_single c]
              · have hq_in : q ∈ (((Finset.univ.erase p).erase (σ p)).erase c).erase (σ c) := by
                  rw [hσp, hσc, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
                  exact ⟨hqa, hqc, hqb, hpq.symm, Finset.mem_univ _⟩
                rw [Finset.sum_eq_single q]
                · simp
                · intro y _ hyq; simp [hyq, hpa, hpb, hpc, hpd, hpq]
                · intro h; exact (h hq_in).elim
              · intro x _ hxc; exact Finset.sum_eq_zero fun y _ => by
                  simp [hxc, hpa, hpb, hpc, hpd, hpq]
              · intro h; exact (h hc_in).elim
            · by_cases hvq : v = q
              · rw [hvq, if_pos (by simp)]
                have ha_in : a ∈ (Finset.univ.erase q).erase (σ q) :=
                  Finset.mem_erase.mpr ⟨by rw [hσq]; exact h_ad, Finset.mem_erase.mpr ⟨hqa.symm, Finset.mem_univ _⟩⟩
                rw [Finset.sum_eq_single a]
                · have hp_in : p ∈ (((Finset.univ.erase q).erase (σ q)).erase a).erase (σ a) := by
                    rw [hσq, hσa, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
                    exact ⟨hpc, hpa, hpd, hpq, Finset.mem_univ _⟩
                  rw [Finset.sum_eq_single p]
                  · simp
                  · intro y _ hyp; simp [hyp, hqa, hqb, hqc, hqd, hpq.symm]
                  · intro h; exact (h hp_in).elim
                · intro x _ hxa; exact Finset.sum_eq_zero fun y _ => by
                    simp [hxa, hqa, hqb, hqc, hqd, hpq.symm]
                · intro h; exact (h ha_in).elim
              · rw [if_neg (by simp [hva, hvb, hvc, hvd, hvp, hvq])]
                exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
                  simp [hva, hvb, hvc, hvd, hvp, hvq]
  rw [Finset.sum_congr rfl fun v _ => hv_sum v, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have hf : Finset.univ.filter (fun v : α => v ∈ ({a, b, c, d, p, q} : Finset α)) =
      {a, b, c, d, p, q} := by ext v; simp
  rw [hf]
  rcases h4 with ⟨h_ab, h_ac, h_ad, h_bc, h_bd, h_cd⟩
  rw [Finset.card_insert_of_notMem (by simp [h_ab, h_ac, h_ad, hpa.symm, hqa.symm]),
    Finset.card_insert_of_notMem (by simp [h_bc, h_bd, hpb.symm, hqb.symm]),
    Finset.card_insert_of_notMem (by simp [h_cd, hpc.symm, hqc.symm]),
    Finset.card_insert_of_notMem (by simp [hpd.symm, hqd.symm]),
    Finset.card_pair hpq]
  norm_num

lemma applyK_B_sum_indPair_v0 {α : Type} [Fintype α] [DecidableEq α]
    {a b c d : α} (h4 : Distinct4 a b c d) {σ : Equiv.Perm α} (hσ : σ ∈ M α)
    (hall : σ a ≠ b ∧ σ c ≠ d ∧ σ a ≠ c ∧ σ b ≠ d ∧ σ a ≠ d ∧ σ b ≠ c) :
    applyK B_sum (indPair a b c d) σ = 0 := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  rcases hall with ⟨h1, h2, h3, h5, h6, h7⟩
  rcases h4 with ⟨h_ab, h_ac, h_ad, h_bc, h_bd, h_cd⟩
  have hdisj : ∀ z : α,
      (z = a ∨ z = b ∨ z = σ a ∨ z = σ b) → ¬ (z = c ∨ z = d ∨ z = σ c ∨ z = σ d) := by
    intro z hz1 hz2
    rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with e | e | e | e
    · exact h_ac e
    · exact h_ad e
    · exact h3 ((pm_eq_iff hσPM).mp e.symm)
    · exact h6 ((pm_eq_iff hσPM).mp e.symm)
    · exact h_bc e
    · exact h_bd e
    · exact h7 ((pm_eq_iff hσPM).mp e.symm)
    · exact h5 ((pm_eq_iff hσPM).mp e.symm)
    · exact h3 e
    · exact h6 e
    · exact h_ac (σ.injective e)
    · exact h_ad (σ.injective e)
    · exact h7 e
    · exact h5 e
    · exact h_bc (σ.injective e)
    · exact h_bd (σ.injective e)
  rw [applyK_B_sum_eq _ hσ]
  unfold indPair
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hx
  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
  refine if_neg fun ⟨hab', hcd'⟩ => ?_
  rw [dStep_eq_iff_diff hσPM h1 hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1] at hab'
  rw [dStep_eq_iff_diff hσPM h2 hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1] at hcd'
  let P : α → Prop := fun z => z = a ∨ z = b ∨ z = σ a ∨ z = σ b
  let Q : α → Prop := fun z => z = c ∨ z = d ∨ z = σ c ∨ z = σ d
  have hP : (P v ∧ P y) ∨ (P v ∧ P x) ∨ (P x ∧ P y) := by
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [P]
  have hQ : (Q v ∧ Q y) ∨ (Q v ∧ Q x) ∨ (Q x ∧ Q y) := by
    rcases hcd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Q]
  rcases hP with ⟨pv, py⟩ | ⟨pv, px⟩ | ⟨px, py⟩ <;>
    rcases hQ with ⟨qv, qy⟩ | ⟨qv, qx⟩ | ⟨qx, qy⟩
  · exact hdisj v pv qv
  · exact hdisj v pv qv
  · exact hdisj y py qy
  · exact hdisj v pv qv
  · exact hdisj v pv qv
  · exact hdisj x px qx
  · exact hdisj y py qy
  · exact hdisj x px qx
  · exact hdisj x px qx

/-- Exact degree-2 formula for `B_sum` (`k ≥ 4`). -/
lemma applyK_B_sum_indPair {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d : α} (h4 : Distinct4 a b c d)
    {σ : Equiv.Perm α} (hσ : σ ∈ M α) :
    applyK B_sum (indPair a b c d) σ =
      fiveCaseEval a b c d
        (8 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4))
        0 (12 * ((k : ℝ) - 3)) 6 0 σ := by
  have hσPM : IsPM σ := mem_M_iff.mp hσ
  have h_eq_sw_r : applyK B_sum (indPair a b c d) σ = applyK B_sum (indPair a b d c) σ := by
    unfold applyK; refine Finset.sum_congr rfl fun τ hτ => ?_
    simp [indPair, pm_eq_iff (mem_M_iff.mp hτ)]
  have h_eq_sw_l : applyK B_sum (indPair a b c d) σ = applyK B_sum (indPair b a c d) σ := by
    unfold applyK; refine Finset.sum_congr rfl fun τ hτ => ?_
    simp [indPair, pm_eq_iff (mem_M_iff.mp hτ)]
  have h_eq_sw_both : applyK B_sum (indPair a b c d) σ = applyK B_sum (indPair b a d c) σ := by
    unfold applyK; refine Finset.sum_congr rfl fun τ hτ => ?_
    simp [indPair, pm_eq_iff (mem_M_iff.mp hτ)]
  have h_eq_sw_p : applyK B_sum (indPair a b c d) σ = applyK B_sum (indPair c d a b) σ := by
    unfold applyK; refine Finset.sum_congr rfl fun τ _ => by simp [indPair, and_comm]
  have h4_r : Distinct4 a b d c := ⟨h4.1, h4.2.2.1, h4.2.1, h4.2.2.2.2.1, h4.2.2.2.1, h4.2.2.2.2.2.symm⟩
  have h4_l : Distinct4 b a c d := ⟨h4.1.symm, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.1, h4.2.2.1, h4.2.2.2.2.2⟩
  have h4_b : Distinct4 b a d c := ⟨h4.1.symm, h4.2.2.2.2.1, h4.2.2.2.1, h4.2.2.1, h4.2.1, h4.2.2.2.2.2.symm⟩
  have h4_p : Distinct4 c d a b := ⟨h4.2.2.2.2.2, h4.2.1.symm, h4.2.2.2.1.symm, h4.2.2.1.symm, h4.2.2.2.2.1.symm, h4.1⟩
  refine eq_fiveCaseEval h4 hσPM ?_ ?_ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩; exact applyK_B_sum_indPair_m1 hk hcard h4 hσ h1 h2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact applyK_B_sum_indPair_m2 h4 hσ h1 h2
    · rw [h_eq_sw_r]; exact applyK_B_sum_indPair_m2 h4_r hσ h1 h2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact applyK_B_sum_indPair_e1 hk hcard h4 hσ h1 h2
    · rw [h_eq_sw_p]; exact applyK_B_sum_indPair_e1 hk hcard h4_p hσ h1 h2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact applyK_B_sum_indPair_e2 h4 hσ h1 h2
    · rw [h_eq_sw_both]; exact applyK_B_sum_indPair_e2 h4_b hσ h1 h2
    · rw [h_eq_sw_r]; exact applyK_B_sum_indPair_e2 h4_r hσ h1 h2
    · rw [h_eq_sw_l]; exact applyK_B_sum_indPair_e2 h4_l hσ h1 h2
  · intro hall; exact applyK_B_sum_indPair_v0 h4 hσ hall

/-! ### Section 3C: All Exact Eigenvalues on `S_1`, `U_minus`, `U_plus` & Orthogonal Decompositions -/

lemma toH_fiveCaseEval_sub_mem_S_le1 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) {a b c d : α} (h4 : Distinct4 a b c d)
    (v_m1 v_m2 v_e1 v_e2 v_0 : ℝ) :
    toH (fiveCaseEval a b c d v_m1 v_m2 v_e1 v_e2 v_0) -
      ((v_m1 - 2 * v_e1 + v_0) • toH (indPair a b c d) +
       (v_m2 - 2 * v_e2 + v_0) • (toH (indPair a c b d) + toH (indPair a d b c))) ∈ S_le1 α := by
  have heq :
      toH (fiveCaseEval a b c d v_m1 v_m2 v_e1 v_e2 v_0) -
        ((v_m1 - 2 * v_e1 + v_0) • toH (indPair a b c d) +
         (v_m2 - 2 * v_e2 + v_0) • (toH (indPair a c b d) + toH (indPair a d b c))) =
      v_0 • toH ind1 +
      (v_e1 - v_0) • (toH (indEdge a b) + toH (indEdge c d)) +
      (v_e2 - v_0) • (toH (indEdge a c) + toH (indEdge b d) +
                      toH (indEdge a d) + toH (indEdge b c)) := by
    ext s
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toH_apply,
      fiveCaseEval]
    ring
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (mem_S_le1_ind1 hk hcard))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (mem_S_le1_indEdge h4.1)
      (mem_S_le1_indEdge h4.2.2.2.2.2))))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (mem_S_le1_indEdge h4.2.1) (mem_S_le1_indEdge h4.2.2.2.2.1))
      (mem_S_le1_indEdge h4.2.2.1)) (mem_S_le1_indEdge h4.2.2.2.1)))

/-- Exact degree-1 eigenvalues on `S_1 = S_le1 ⊓ S_0ᗮ`. -/
lemma opH_W_ker_S1 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) {x : HSpace α} (hx : x ∈ S_1 α) :
    opH (W_ker k) x = -((3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ)) • x := by
  have hP0 : ((S_0 α)ᗮ).starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx.2
  have hW_edge : ∀ a b : α, a ≠ b →
      ∃ c₀ : ℝ, opH (W_ker k) (toH (indEdge a b)) =
        c₀ • toH ind1 + (-((3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ))) • toH (indEdge a b) := by
    intro a b hab
    refine ⟨(Nat.doubleFactorial (2 * k - 4) : ℝ) +
      (2 * ((k : ℝ) - 3) / (k : ℝ)) * (((k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 6) : ℝ)), ?_⟩
    rw [opH_toH]
    ext s
    simp only [toH_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsplit : applyK (W_ker k) (indEdge a b) s.1 =
        applyK A_full (indEdge a b) s.1 + (2 * ((k : ℝ) - 3) / (k : ℝ)) * applyK A_k1 (indEdge a b) s.1 := by
      unfold applyK W_ker
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [hsplit, applyK_A_full_indEdge (by omega) hcard hab s.2,
      applyK_A_k1_indEdge hk hcard hab s.2]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]; ring
  have hW_S1 : ∀ y ∈ S_le1 α, ∃ c₀ : ℝ,
      opH (W_ker k) y = c₀ • toH ind1 +
        (-((3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ))) • y := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => ∃ c₀ : ℝ, opH (W_ker k) y =
      c₀ • toH ind1 + (-((3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ))) • y) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, b, hab, rfl⟩; exact hW_edge a b hab
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩
      exact ⟨c₁ + c₂, by rw [map_add, h1, h2]; module⟩
    · rintro r y _ ⟨c, h1⟩
      exact ⟨r * c, by rw [map_smul, h1]; module⟩
  obtain ⟨c₀, hc₀⟩ := hW_S1 x hx.1
  have hW_orth : opH (W_ker k) x ∈ (S_0 α)ᗮ := by
    rw [mem_S_0_perp_iff]
    have hsum_row : ∀ σ ∈ M α, ∑ τ ∈ M α, W_ker k σ τ =
        4 * ((k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 4) : ℝ) := fun σ hσ => sum_W_ker hk hcard hσ
    have h1 : ∑ σ ∈ M α, ofH (opH (W_ker k) x) σ =
        (4 * ((k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 4) : ℝ)) * ∑ τ ∈ M α, ofH x τ := by
      calc
        ∑ σ ∈ M α, ofH (opH (W_ker k) x) σ
            = ∑ σ ∈ M α, ∑ τ ∈ M α, W_ker k σ τ * ofH x τ :=
              Finset.sum_congr rfl fun σ hσ => by
                change ofH (toH (applyK (W_ker k) (ofH x))) σ = _
                rw [ofH_toH _ hσ]; rfl
        _ = ∑ τ ∈ M α, (∑ σ ∈ M α, W_ker k τ σ) * ofH x τ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun σ _ => by rw [W_ker_symm]
        _ = ∑ τ ∈ M α, (4 * ((k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 4) : ℝ)) * ofH x τ :=
              Finset.sum_congr rfl fun τ hτ => by rw [hsum_row τ hτ]
        _ = _ := (Finset.mul_sum ..).symm
    rw [h1, (mem_S_0_perp_iff x).mp hx.2, mul_zero]
  have hproj_ind1 : ((S_0 α)ᗮ).starProjection (toH ind1) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      ((Submodule.le_orthogonal_orthogonal _) (Submodule.subset_span (Set.mem_singleton _)))
  have hproj := congrArg (((S_0 α)ᗮ).starProjection) hc₀
  rw [Submodule.starProjection_eq_self_iff.mpr hW_orth, map_add, map_smul, map_smul,
    hproj_ind1, smul_zero, zero_add, hP0] at hproj
  exact hproj

/-- Degree-2 properties of `A_full` (`k ≥ 3`). -/
lemma opH_A_full_deg2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) :
    (∀ x ∈ (S_le1 α)ᗮ, opH A_full x ∈ (S_le1 α)ᗮ) ∧
    (∀ x ∈ (S_le2 α)ᗮ, opH A_full x ∈ (S_le2 α)ᗮ) ∧
    (∀ x ∈ U_minus α, opH A_full x = -((Nat.doubleFactorial (2 * k - 6) : ℝ)) • x) ∧
    (∀ x ∈ U_plus α, opH A_full x = (2 * (Nat.doubleFactorial (2 * k - 6) : ℝ)) • x) := by
  have h := opH_degree2_master (by omega) hcard (K := A_full)
    (fun σ _ τ _ => A_full_symm σ τ)
    (fun a b hab => by
      have heq : opH A_full (toH (indEdge a b)) =
          (Nat.doubleFactorial (2 * k - 4) : ℝ) • (toH ind1 - toH (indEdge a b)) := by
        rw [opH_toH]; ext s
        simp only [toH_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        exact applyK_A_full_indEdge (by omega) hcard hab s.2
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem_S_le1_ind1 (by omega) hcard)
        (mem_S_le1_indEdge hab)))
    (c₁ := (Nat.doubleFactorial (2 * k - 6) : ℝ))
    (c₂ := -(Nat.doubleFactorial (2 * k - 6) : ℝ))
    (fun a b c d h4 => by
      have heq : opH A_full (toH (indPair a b c d)) =
          toH (fiveCaseEval a b c d 0 0 0 (Nat.doubleFactorial (2 * k - 6) : ℝ)
            (Nat.doubleFactorial (2 * k - 6) : ℝ)) := by
        rw [opH_toH, toH_eq_iff]; intro σ hσ; exact applyK_A_full_indPair hk hcard h4 hσ
      rw [heq]
      have hmem := toH_fiveCaseEval_sub_mem_S_le1 (by omega) hcard h4 0 0 0
        (Nat.doubleFactorial (2 * k - 6) : ℝ) (Nat.doubleFactorial (2 * k - 6) : ℝ)
      convert hmem using 2
      congr 1 <;> congr 1 <;> ring)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, fun x hx => by rw [h3 x hx]; congr 1; ring,
    fun x hx => by rw [h4 x hx]; congr 1; ring⟩

/-- Automatic orthogonality `U_minus ⊥ U_plus` from distinct `A_full` eigenvalues (`k ≥ 3`). -/
lemma U_minus_orth_U_plus {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k)
    {x y : HSpace α} (hx : x ∈ U_minus α) (hy : y ∈ U_plus α) :
    inner ℝ x y = 0 := by
  have ⟨_, _, hUm, hUp⟩ := opH_A_full_deg2 hk hcard
  have h1 : inner ℝ (opH A_full x) y = inner ℝ x (opH A_full y) :=
    opH_isSymm (fun σ _ τ _ => A_full_symm σ τ) x y
  rw [hUm x hx, hUp y hy, inner_smul_left, inner_smul_right] at h1
  simp only [conj_trivial] at h1
  have hpos : (0 : ℝ) < (Nat.doubleFactorial (2 * k - 6) : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  nlinarith

/-- Degree-2 properties of `A_k1` (`k ≥ 4`). -/
lemma opH_A_k1_deg2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) :
    (∀ x ∈ (S_le1 α)ᗮ, opH A_k1 x ∈ (S_le1 α)ᗮ) ∧
    (∀ x ∈ (S_le2 α)ᗮ, opH A_k1 x ∈ (S_le2 α)ᗮ) ∧
    (∀ x ∈ U_minus α, opH A_k1 x =
      -((5 * (k : ℝ) - 12) * (Nat.doubleFactorial (2 * k - 8) : ℝ)) • x) ∧
    (∀ x ∈ U_plus α, opH A_k1 x = -((Nat.doubleFactorial (2 * k - 6) : ℝ)) • x) := by
  have hdf6 : (Nat.doubleFactorial (2 * k - 6) : ℝ) =
      (2 * (k : ℝ) - 6) * (Nat.doubleFactorial (2 * k - 8) : ℝ) := by
    have hnat : Nat.doubleFactorial (2 * k - 6) = (2 * k - 6) * Nat.doubleFactorial (2 * k - 8) := by
      have h1 : 2 * k - 6 = (2 * k - 8) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
    have hsub : ((2 * k - 6 : ℕ) : ℝ) = 2 * (k : ℝ) - 6 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hnat, Nat.cast_mul, hsub]
  have h := opH_degree2_master (by omega) hcard (K := A_k1)
    (fun σ _ τ _ => A_k1_symm σ τ)
    (fun a b hab => by
      have heq : opH A_k1 (toH (indEdge a b)) =
          (((k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 6) : ℝ)) • toH ind1 +
          ((1 / 2 : ℝ) * (Nat.doubleFactorial (2 * k - 4) : ℝ)) • toH (indEdge a b) := by
        rw [opH_toH]; ext s
        simp only [toH_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact applyK_A_k1_indEdge (by omega) hcard hab s.2
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_S_le1_ind1 (by omega) hcard))
        (Submodule.smul_mem _ _ (mem_S_le1_indEdge hab)))
    (c₁ := (-3 * (k : ℝ) + 8) * (Nat.doubleFactorial (2 * k - 8) : ℝ))
    (c₂ := -(((k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 8) : ℝ)))
    (fun a b c d h4 => by
      have heq : opH A_k1 (toH (indPair a b c d)) =
          toH (fiveCaseEval a b c d 0 0 (Nat.doubleFactorial (2 * k - 6) : ℝ)
            (((k : ℝ) - 3) * (Nat.doubleFactorial (2 * k - 8) : ℝ))
            (((k : ℝ) - 4) * (Nat.doubleFactorial (2 * k - 8) : ℝ))) := by
        rw [opH_toH, toH_eq_iff]; intro σ hσ; exact applyK_A_k1_indPair hk hcard h4 hσ
      rw [heq]
      have hmem := toH_fiveCaseEval_sub_mem_S_le1 (by omega) hcard h4 0 0
        (Nat.doubleFactorial (2 * k - 6) : ℝ)
        (((k : ℝ) - 3) * (Nat.doubleFactorial (2 * k - 8) : ℝ))
        (((k : ℝ) - 4) * (Nat.doubleFactorial (2 * k - 8) : ℝ))
      convert hmem using 2
      congr 1
      · congr 1; rw [hdf6]; ring
      · congr 1; ring)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, fun x hx => by rw [h3 x hx]; congr 1; ring,
    fun x hx => by rw [h4 x hx, hdf6]; congr 1; ring⟩

/-- Degree-2 properties of `W_ker k` (`k ≥ 4`). -/
lemma opH_W_ker_deg2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) :
    (∀ x ∈ (S_le1 α)ᗮ, opH (W_ker k) x ∈ (S_le1 α)ᗮ) ∧
    (∀ x ∈ (S_le2 α)ᗮ, opH (W_ker k) x ∈ (S_le2 α)ᗮ) ∧
    (∀ x ∈ U_minus α, opH (W_ker k) x =
      -((3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ)) • x) ∧
    (∀ x ∈ U_plus α, opH (W_ker k) x =
      ((6 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 6) : ℝ)) • x) := by
  have hsplit : ∀ x : HSpace α,
      opH (W_ker k) x = opH A_full x + (2 * ((k : ℝ) - 3) / (k : ℝ)) • opH A_k1 x := by
    intro x; ext s
    simp only [opH, LinearMap.coe_mk, AddHom.coe_mk, toH_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, applyK, W_ker]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => by ring
  have ⟨hA1, hA2, hAm, hAp⟩ := opH_A_full_deg2 (by omega) hcard
  have ⟨hK1, hK2, hKm, hKp⟩ := opH_A_k1_deg2 hk hcard
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdf4 : (Nat.doubleFactorial (2 * k - 4) : ℝ) =
      (2 * (k : ℝ) - 4) * (Nat.doubleFactorial (2 * k - 6) : ℝ) := by
    have hnat : Nat.doubleFactorial (2 * k - 4) = (2 * k - 4) * Nat.doubleFactorial (2 * k - 6) := by
      have h1 : 2 * k - 4 = (2 * k - 6) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
    have hsub : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hnat, Nat.cast_mul, hsub]
  have hdf6 : (Nat.doubleFactorial (2 * k - 6) : ℝ) =
      (2 * (k : ℝ) - 6) * (Nat.doubleFactorial (2 * k - 8) : ℝ) := by
    have hnat : Nat.doubleFactorial (2 * k - 6) = (2 * k - 6) * Nat.doubleFactorial (2 * k - 8) := by
      have h1 : 2 * k - 6 = (2 * k - 8) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
    have hsub : ((2 * k - 6 : ℕ) : ℝ) = 2 * (k : ℝ) - 6 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hnat, Nat.cast_mul, hsub]
  refine ⟨fun x hx => by rw [hsplit]; exact Submodule.add_mem _ (hA1 x hx) (Submodule.smul_mem _ _ (hK1 x hx)),
    fun x hx => by rw [hsplit]; exact Submodule.add_mem _ (hA2 x hx) (Submodule.smul_mem _ _ (hK2 x hx)),
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [hsplit, hAm x hx, hKm x hx, smul_smul, ← add_smul]
    congr 1; rw [hdf4, hdf6]; field_simp [hk0]; ring
  · rw [hsplit, hAp x hx, hKp x hx, smul_smul, ← add_smul]
    congr 1; field_simp [hk0]; ring

/-- Degree-2 properties of `T_sum` (`k ≥ 4`). -/
lemma opH_T_sum_deg2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) :
    (∀ x ∈ (S_le1 α)ᗮ, opH T_sum x ∈ (S_le1 α)ᗮ) ∧
    (∀ x ∈ (S_le2 α)ᗮ, opH T_sum x ∈ (S_le2 α)ᗮ) ∧
    (∀ x ∈ U_minus α, opH T_sum x = (4 * ((k : ℝ) - 2) * ((k : ℝ) - 3)) • x) ∧
    (∀ x ∈ U_plus α, opH T_sum x = (4 * ((k : ℝ) - 2) * ((k : ℝ) - 3) - 12) • x) := by
  have h := opH_degree2_master (by omega) hcard (K := T_sum)
    (fun σ hσ τ hτ => T_sum_symm hσ hτ)
    (fun a b hab => by
      have heq : opH T_sum (toH (indEdge a b)) =
          (4 : ℝ) • toH ind1 +
          ((2 * (k : ℝ) - 2) * (2 * (k : ℝ) - 4) - 4) • toH (indEdge a b) := by
        rw [opH_toH]; ext s
        simp only [toH_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact applyK_T_sum_indEdge (by omega) hcard hab s.2
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_S_le1_ind1 (by omega) hcard))
        (Submodule.smul_mem _ _ (mem_S_le1_indEdge hab)))
    (c₁ := 4 * ((k : ℝ) - 2) * ((k : ℝ) - 3) - 8)
    (c₂ := 4)
    (fun a b c d h4 => by
      have heq : opH T_sum (toH (indPair a b c d)) =
          toH (fiveCaseEval a b c d (4 * ((k : ℝ) - 2) * ((k : ℝ) - 3)) 4 4 0 0) := by
        rw [opH_toH, toH_eq_iff]; intro σ hσ; exact applyK_T_sum_indPair hk hcard h4 hσ
      rw [heq]
      have hmem := toH_fiveCaseEval_sub_mem_S_le1 (by omega) hcard h4
        (4 * ((k : ℝ) - 2) * ((k : ℝ) - 3)) 4 4 0 0
      convert hmem using 2
      congr 1 <;> congr 1 <;> ring)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, fun x hx => by rw [h3 x hx]; congr 1; ring,
    fun x hx => by rw [h4 x hx]; congr 1; ring⟩

/-- Degree-2 properties of `B_sum` (`k ≥ 4`). -/
lemma opH_B_sum_deg2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) :
    (∀ x ∈ (S_le1 α)ᗮ, opH B_sum x ∈ (S_le1 α)ᗮ) ∧
    (∀ x ∈ (S_le2 α)ᗮ, opH B_sum x ∈ (S_le2 α)ᗮ) ∧
    (∀ x ∈ U_minus α, opH B_sum x =
      (8 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) - 24 * ((k : ℝ) - 3) - 24) • x) ∧
    (∀ x ∈ U_plus α, opH B_sum x =
      (8 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) - 24 * ((k : ℝ) - 3) + 12) • x) := by
  have h := opH_degree2_master (by omega) hcard (K := B_sum)
    (fun σ hσ τ hτ => B_sum_symm (by omega) hcard hσ hτ)
    (fun a b hab => by
      have heq : opH B_sum (toH (indEdge a b)) =
          (12 * ((k : ℝ) - 2)) • toH ind1 +
          ((2 * (k : ℝ) - 2) * (2 * (k : ℝ) - 4) * (2 * (k : ℝ) - 6) -
            12 * ((k : ℝ) - 2)) • toH (indEdge a b) := by
        rw [opH_toH]; ext s
        simp only [toH_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact applyK_B_sum_indEdge (by omega) hcard hab s.2
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_S_le1_ind1 (by omega) hcard))
        (Submodule.smul_mem _ _ (mem_S_le1_indEdge hab)))
    (c₁ := 8 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) - 24 * ((k : ℝ) - 3))
    (c₂ := -12)
    (fun a b c d h4 => by
      have heq : opH B_sum (toH (indPair a b c d)) =
          toH (fiveCaseEval a b c d (8 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4))
            0 (12 * ((k : ℝ) - 3)) 6 0) := by
        rw [opH_toH, toH_eq_iff]; intro σ hσ; exact applyK_B_sum_indPair hk hcard h4 hσ
      rw [heq]
      have hmem := toH_fiveCaseEval_sub_mem_S_le1 (by omega) hcard h4
        (8 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4)) 0 (12 * ((k : ℝ) - 3)) 6 0
      convert hmem using 2
      congr 1 <;> congr 1 <;> ring)
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, fun x hx => by rw [h3 x hx]; congr 1; ring,
    fun x hx => by rw [h4 x hx]; congr 1; ring⟩

/-- Degree-2 properties of `Q_ker` (`k ≥ 4`). -/
lemma opH_Q_ker_deg2 {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 4 ≤ k) (hcard : Fintype.card α = 2 * k) :
    (∀ x ∈ (S_le1 α)ᗮ, opH Q_ker x ∈ (S_le1 α)ᗮ) ∧
    (∀ x ∈ (S_le2 α)ᗮ, opH Q_ker x ∈ (S_le2 α)ᗮ) ∧
    (∀ x ∈ U_minus α, opH Q_ker x =
      (8 * (k : ℝ) ^ 3 - 64 * (k : ℝ) ^ 2 + 160 * (k : ℝ) - 120) • x) ∧
    (∀ x ∈ U_plus α, opH Q_ker x =
      (8 * (k : ℝ) ^ 3 - 64 * (k : ℝ) ^ 2 + 160 * (k : ℝ) - 96) • x) := by
  have hsplit : ∀ x : HSpace α,
      opH Q_ker x = (4 * (k : ℝ) * ((k : ℝ) - 1)) • x + opH T_sum x + opH B_sum x := by
    intro x; ext s
    simp only [opH, LinearMap.coe_mk, AddHom.coe_mk, toH_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, applyK]
    have hcongr : ∑ τ ∈ M α, Q_ker s.1 τ * ofH x τ =
        ∑ τ ∈ M α, ((4 * (k : ℝ) * ((k : ℝ) - 1)) * (if s.1 = τ then ofH x τ else 0) +
          T_sum s.1 τ * ofH x τ + B_sum s.1 τ * ofH x τ) :=
      Finset.sum_congr rfl fun τ hτ => by
        rw [Q_ker_eq (by omega) hcard s.2 hτ]; split_ifs <;> ring
    rw [hcongr]
    simp_rw [Finset.sum_add_distrib]
    rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos s.2]
    simp [ofH, s.2]
  have ⟨hT1, hT2, hTm, hTp⟩ := opH_T_sum_deg2 hk hcard
  have ⟨hB1, hB2, hBm, hBp⟩ := opH_B_sum_deg2 hk hcard
  refine ⟨fun x hx => by
      rw [hsplit]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (hT1 x hx)) (hB1 x hx),
    fun x hx => by
      rw [hsplit]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (hT2 x hx)) (hB2 x hx),
    fun x hx => by
      rw [hsplit, hTm x hx, hBm x hx, ← add_smul, ← add_smul]; congr 1; ring,
    fun x hx => by
      rw [hsplit, hTp x hx, hBp x hx, ← add_smul, ← add_smul]; congr 1; ring⟩

/-- Orthogonal decomposition of `(S_le1 α)ᗮ` into `U_minus ⊕ U_plus ⊕ (S_le2 α)ᗮ`. -/
lemma exists_decomp_S_le1_perp {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) {x : HSpace α} (hx : x ∈ (S_le1 α)ᗮ) :
    ∃ xm ∈ U_minus α, ∃ xp ∈ U_plus α, ∃ xperp ∈ (S_le2 α)ᗮ,
      x = xm + xp + xperp ∧
      inner ℝ xm xp = 0 ∧ inner ℝ xm xperp = 0 ∧ inner ℝ xp xperp = 0 := by
  let x2 := (S_le2 α).starProjection x
  let xperp := x - x2
  have hx2_le2 : x2 ∈ S_le2 α := Submodule.starProjection_apply_mem _ x
  have hxperp : xperp ∈ (S_le2 α)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hxperp_le1 : xperp ∈ (S_le1 α)ᗮ :=
    Submodule.orthogonal_le (S_le1_le_S_le2 (by omega) hcard) hxperp
  have hx2_S2 : x2 ∈ S_2 α := ⟨hx2_le2, by
    have : x2 = x - xperp := by simp only [xperp]; abel
    rw [this]; exact Submodule.sub_mem _ hx hxperp_le1⟩
  rw [S_2_eq_U_minus_sup_U_plus (by omega) hcard, Submodule.mem_sup] at hx2_S2
  rcases hx2_S2 with ⟨xm, hxm, xp, hxp, hsum⟩
  refine ⟨xm, hxm, xp, hxp, xperp, hxperp, ?_, U_minus_orth_U_plus hk hcard hxm hxp, ?_, ?_⟩
  · simp only [xperp]; rw [← hsum]; abel
  · exact (Submodule.mem_orthogonal _ _).mp hxperp xm (U_minus_le_S_2 (by omega) hcard hxm).1
  · exact (Submodule.mem_orthogonal _ _).mp hxperp xp (U_plus_le_S_2 (by omega) hcard hxp).1

/-- Orthogonal decomposition of `(S_0 α)ᗮ` into `S_1 ⊕ (S_le1 α)ᗮ`. -/
lemma exists_decomp_S_0_perp {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) {x : HSpace α} (hx : x ∈ (S_0 α)ᗮ) :
    ∃ x1 ∈ S_1 α, ∃ xrest ∈ (S_le1 α)ᗮ, x = x1 + xrest ∧ inner ℝ x1 xrest = 0 := by
  let x1 := (S_le1 α).starProjection x
  let xrest := x - x1
  have hx1_le1 : x1 ∈ S_le1 α := Submodule.starProjection_apply_mem _ x
  have hxrest : xrest ∈ (S_le1 α)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hxrest_0 : xrest ∈ (S_0 α)ᗮ := Submodule.orthogonal_le (S_0_le_S_le1 hk hcard) hxrest
  have hx1_S1 : x1 ∈ S_1 α := ⟨hx1_le1, by
    have : x1 = x - xrest := by simp only [xrest]; abel
    rw [this]; exact Submodule.sub_mem _ hx hxrest_0⟩
  exact ⟨x1, hx1_S1, xrest, hxrest, by simp only [xrest]; abel,
    (Submodule.mem_orthogonal _ _).mp hxrest x1 hx1_le1⟩

/-! ## Section 4: Orthogonal Block Helpers, Base Case `m = 3`, and Closed Elementary Induction -/

lemma normSq_add2_orth {α : Type} [Fintype α] [DecidableEq α] {x y : HSpace α}
    (hxy : inner ℝ x y = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, real_inner_comm x y, hxy]
  ring

lemma normSq_add3_orth {α : Type} [Fintype α] [DecidableEq α] {x y z : HSpace α}
    (hxy : inner ℝ x y = 0) (hxz : inner ℝ x z = 0) (hyz : inner ℝ y z = 0) :
    ‖x + y + z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  have h1 : inner ℝ (x + y) z = 0 := by rw [inner_add_left, hxz, hyz, add_zero]
  rw [normSq_add2_orth h1, normSq_add2_orth hxy]

lemma inner_opH_add3_orth {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k)
    {K : Equiv.Perm α → Equiv.Perm α → ℝ}
    {xm xp xperp : HSpace α}
    (hxm : xm ∈ U_minus α) (hxp : xp ∈ U_plus α) (hxperp : xperp ∈ (S_le2 α)ᗮ)
    (hmp : inner ℝ xm xp = 0)
    {lm lp : ℝ}
    (hKm : opH K xm = lm • xm) (hKp : opH K xp = lp • xp)
    (hKperp : opH K xperp ∈ (S_le2 α)ᗮ) :
    inner ℝ (xm + xp + xperp) (opH K (xm + xp + xperp)) =
      lm * ‖xm‖ ^ 2 + lp * ‖xp‖ ^ 2 + inner ℝ xperp (opH K xperp) := by
  have hm_le2 : xm ∈ S_le2 α := (U_minus_le_S_2 hk hcard hxm).1
  have hp_le2 : xp ∈ S_le2 α := (U_plus_le_S_2 hk hcard hxp).1
  have hm_perp : inner ℝ xm xperp = 0 := (Submodule.mem_orthogonal _ _).mp hxperp xm hm_le2
  have hp_perp : inner ℝ xp xperp = 0 := (Submodule.mem_orthogonal _ _).mp hxperp xp hp_le2
  have hm_Kperp : inner ℝ xm (opH K xperp) = 0 := (Submodule.mem_orthogonal _ _).mp hKperp xm hm_le2
  have hp_Kperp : inner ℝ xp (opH K xperp) = 0 := (Submodule.mem_orthogonal _ _).mp hKperp xp hp_le2
  rw [map_add, map_add, hKm, hKp]
  simp only [inner_add_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm xm xp, real_inner_comm xm xperp, real_inner_comm xp xperp,
    hmp, hm_perp, hp_perp, hm_Kperp, hp_Kperp]
  ring

lemma normSq_opH_add3_orth {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (hcard : Fintype.card α = 2 * k)
    {K : Equiv.Perm α → Equiv.Perm α → ℝ}
    {xm xp xperp : HSpace α}
    (hxm : xm ∈ U_minus α) (hxp : xp ∈ U_plus α)
    (hmp : inner ℝ xm xp = 0)
    {lm lp : ℝ}
    (hKm : opH K xm = lm • xm) (hKp : opH K xp = lp • xp)
    (hKperp : opH K xperp ∈ (S_le2 α)ᗮ) :
    ‖opH K (xm + xp + xperp)‖ ^ 2 =
      lm ^ 2 * ‖xm‖ ^ 2 + lp ^ 2 * ‖xp‖ ^ 2 + ‖opH K xperp‖ ^ 2 := by
  have hm_le2 : xm ∈ S_le2 α := (U_minus_le_S_2 hk hcard hxm).1
  have hp_le2 : xp ∈ S_le2 α := (U_plus_le_S_2 hk hcard hxp).1
  have h1 : inner ℝ (lm • xm) (lp • xp) = 0 := by
    rw [inner_smul_left, inner_smul_right, hmp]; ring
  have h2 : inner ℝ (lm • xm) (opH K xperp) = 0 := by
    rw [inner_smul_left, (Submodule.mem_orthogonal _ _).mp hKperp xm hm_le2]; ring
  have h3 : inner ℝ (lp • xp) (opH K xperp) = 0 := by
    rw [inner_smul_left, (Submodule.mem_orthogonal _ _).mp hKperp xp hp_le2]; ring
  rw [map_add, map_add, hKm, hKp, normSq_add3_orth h1 h2 h3, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]

lemma inner_opH_add2_orth {α : Type} [Fintype α] [DecidableEq α]
    {K : Equiv.Perm α → Equiv.Perm α → ℝ}
    {x1 xrest : HSpace α}
    (hx1 : x1 ∈ S_1 α) (hxrest : xrest ∈ (S_le1 α)ᗮ)
    {l1 : ℝ} (hK1 : opH K x1 = l1 • x1) (hKrest : opH K xrest ∈ (S_le1 α)ᗮ) :
    inner ℝ (x1 + xrest) (opH K (x1 + xrest)) =
      l1 * ‖x1‖ ^ 2 + inner ℝ xrest (opH K xrest) := by
  have h1 : inner ℝ x1 xrest = 0 := (Submodule.mem_orthogonal _ _).mp hxrest x1 hx1.1
  have h2 : inner ℝ x1 (opH K xrest) = 0 := (Submodule.mem_orthogonal _ _).mp hKrest x1 hx1.1
  rw [map_add, hK1]
  simp only [inner_add_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm x1 xrest, h1, h2]
  ring

/-! ### Base Case `m = 3` (`|α| = 6`) -/

/-- On a 6-element set, two matchings with no common edge form a single 6-cycle and satisfy
`B_v v σ τ = 1` for every vertex `v`. -/
lemma card6_no_common_edge {α : Type} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 6) {σ τ : Equiv.Perm α} (hσ : IsPM σ) (hτ : IsPM τ)
    (hno : ∀ z : α, σ z ≠ τ z) :
    IsSingleCycle σ τ ∧ (∀ v : α, T_v v σ τ = 0) ∧ (∀ v : α, B_v v σ τ = 1) := by
  have h6cycle : ∀ v : α,
      let a := σ v
      let y := τ v
      let c := τ a
      let x := σ c
      let e := σ y
      (v ≠ a ∧ v ≠ y ∧ v ≠ c ∧ v ≠ x ∧ v ≠ e ∧
       a ≠ y ∧ a ≠ c ∧ a ≠ x ∧ a ≠ e ∧
       y ≠ c ∧ y ≠ x ∧ y ≠ e ∧
       c ≠ x ∧ c ≠ e ∧ x ≠ e) ∧
      ({v, a, y, c, x, e} : Finset α) = Finset.univ ∧
      τ x = e ∧ dStep σ v x y = τ := by
    intro v
    set a := σ v with ha
    set y := τ v with hy
    set c := τ a with hc
    set x := σ c with hx
    set e := σ y with he
    have hva : v ≠ a := (hσ.2 v).symm
    have hvy : v ≠ y := (hτ.2 v).symm
    have hay : a ≠ y := hno v
    have hac : a ≠ c := (hτ.2 a).symm
    have hvc : v ≠ c := fun h => hay (by rw [← pm_invol hτ a, ← hc, ← h, ← hy])
    have hyc : y ≠ c := fun h => hva (τ.injective (hy.symm.trans (h.trans hc)))
    have hcx : c ≠ x := (hσ.2 c).symm
    have hvx : v ≠ x := fun h => hac (by rw [ha, h, hx, pm_invol hσ])
    have hax : a ≠ x := fun h => hvc (σ.injective (ha.symm.trans (h.trans hx)))
    have hyx : y ≠ x := by
      intro hyx_eq
      -- If σ c = y, then {v, a, y, c} is (σ, τ)-invariant of size 4, leaving 2 vertices that must form a common edge!
      let S4 : Finset α := {v, a, y, c}
      have hS4_card : S4.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hva, hvy, hvc]),
          Finset.card_insert_of_notMem (by simp [hay, hac]), Finset.card_pair hyc]
      have hcomp_card : (Finset.univ \ S4).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hS4_card]
      obtain ⟨r, s, hrs, hcomp⟩ := Finset.card_eq_two.mp hcomp_card
      have hr_not : r ∉ S4 := (Finset.mem_sdiff.mp (hcomp ▸ Finset.mem_insert_self r {s})).2
      have hS4_σ : ∀ z ∈ S4, σ z ∈ S4 := by
        intro z hz; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (by rw [ha, pm_invol hσ])
        · exact Or.inr (Or.inr (Or.inr (by rw [hyx_eq, hx, pm_invol hσ])))
        · exact Or.inr (Or.inr (Or.inl hyx_eq.symm))
      have hS4_τ : ∀ z ∈ S4, τ z ∈ S4 := by
        intro z hz; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl (by rw [hy, pm_invol hτ])
        · exact Or.inr (Or.inl (by rw [hc, pm_invol hτ]))
      have hσr_mem : σ r ∈ ({r, s} : Finset α) := by
        rw [← hcomp, Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, fun h => hr_not (by simpa [pm_invol hσ] using hS4_σ (σ r) h)⟩
      have hτr_mem : τ r ∈ ({r, s} : Finset α) := by
        rw [← hcomp, Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, fun h => hr_not (by simpa [pm_invol hτ] using hS4_τ (τ r) h)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσr_mem hτr_mem
      have hσr : σ r = s := hσr_mem.resolve_left (hσ.2 r)
      have hτr : τ r = s := hτr_mem.resolve_left (hτ.2 r)
      exact hno r (hσr.trans hτr.symm)
    have hye : y ≠ e := (hσ.2 y).symm
    have hve : v ≠ e := fun h => hay (by rw [ha, h, he, pm_invol hσ])
    have hae : a ≠ e := fun h => hvy (σ.injective (ha.symm.trans (h.trans he)))
    have hce : c ≠ e := fun h => hyx (by rw [← pm_invol hσ y, ← he, ← h, ← hx])
    have hxe : x ≠ e := fun h => hyc (σ.injective (he.symm.trans (h.symm.trans hx)))
    have hall : ({v, a, y, c, x, e} : Finset α) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hva, hvy, hvc, hvx, hve]),
        Finset.card_insert_of_notMem (by simp [hay, hac, hax, hae]),
        Finset.card_insert_of_notMem (by simp [hyc, hyx, hye]),
        Finset.card_insert_of_notMem (by simp [hcx, hce]),
        Finset.card_pair hxe, hcard]
    have hτx : τ x = e := by
      have hm : τ x ∈ ({v, a, y, c, x, e} : Finset α) := hall ▸ Finset.mem_univ (τ x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h
      · exact (hyx (hy.trans ((pm_eq_iff hτ).mp h))).elim
      · exact (hcx (hc.trans ((pm_eq_iff hτ).mp h))).elim
      · exact (hvx (τ.injective (h.trans hy.symm)).symm).elim
      · exact (hax (τ.injective (h.trans hc.symm)).symm).elim
      · exact (hτ.2 x h).elim
      · exact h
    have hyσx : y ≠ σ x := by rw [hx, pm_invol hσ]; exact hyc
    have hd : dStep σ v x y = τ := by
      ext z
      have hz : z ∈ ({v, a, y, c, x, e} : Finset α) := hall ▸ Finset.mem_univ z
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact dStep_apply_v hσ hvy.symm
      · rw [ha, dStep_apply_σv hσ hvx.symm hax.symm hvy.symm hyx hay.symm hyσx]
        rw [hx, pm_invol hσ]
      · rw [dStep_apply_y hσ hvy.symm, hy, pm_invol hτ]
      · have h1 := dStep_apply_σx hσ hvx.symm hax.symm hvy.symm hyx hay.symm hyσx
        rw [hx, pm_invol hσ] at h1
        rw [h1, hc, pm_invol hτ]
      · rw [dStep_apply_x hσ hvx.symm hvy.symm hyx hay.symm hyσx, ← he, hτx]
      · rw [he, dStep_apply_σy hσ hvx.symm hvy.symm hyx hay.symm hyσx,
          ← he, ← hτx, pm_invol hτ]
    exact ⟨⟨hva, hvy, hvc, hvx, hve, hay, hac, hax, hae, hyc, hyx, hye, hcx, hce, hxe⟩, hall, hτx, hd⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨v⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨_, hall, hτx, _⟩ := h6cycle v
    have hto : ∀ z : α, Reach σ τ v z := by
      intro z
      have hz : z ∈ ({v, σ v, τ v, τ (σ v), σ (τ (σ v)), σ (τ v)} : Finset α) := hall ▸ Finset.mem_univ z
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have r1 : Reach σ τ v (σ v) := reach_step_left _ _ _
      have r2 : Reach σ τ v (τ v) := reach_step_right _ _ _
      have r3 : Reach σ τ v (τ (σ v)) := reach_trans r1 (reach_step_right _ _ _)
      have r4 : Reach σ τ v (σ (τ (σ v))) := reach_trans r3 (reach_step_left _ _ _)
      have r5 : Reach σ τ v (σ (τ v)) := reach_trans r2 (reach_step_left _ _ _)
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact reach_refl _ _ _
      · exact r1
      · exact r2
      · exact r3
      · exact r4
      · exact r5
    intro u w
    exact reach_trans (reach_symm hσ hτ (hto u)) (hto w)
  · intro v
    simp only [T_v, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro _ hτeq
    have hcard_er : ((((Finset.univ.erase v).erase (σ v)).erase (τ v)).erase (σ (τ v))).card = 2 := by
      have h1 : σ v ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hσ.2 v, Finset.mem_univ _⟩
      have h2 : τ v ∈ (Finset.univ.erase v).erase (σ v) :=
        Finset.mem_erase.mpr ⟨(hno v).symm, Finset.mem_erase.mpr ⟨hτ.2 v, Finset.mem_univ _⟩⟩
      have h3 : σ (τ v) ∈ ((Finset.univ.erase v).erase (σ v)).erase (τ v) := by
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
        exact ⟨hσ.2 _, fun h => hτ.2 v (σ.injective h),
          fun h => hno v ((pm_eq_iff hσ).mp h), Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((((Finset.univ.erase v).erase (σ v)).erase (τ v)).erase (σ (τ v))).card)
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hz
    have heq : τ z = σ z := by
      rw [hτeq]; exact swapStep_apply_other hσ hz.2.2.2.1 hz.2.2.1 hz.2.1 hz.1
    exact hno z heq.symm
  · intro v
    obtain ⟨hd, _, _, hdeq⟩ := h6cycle v
    rcases hd with ⟨hva, hvy, hvc, hvx, _, hay, hac, hax, _, hyc, hyx, _, hcx, _, _⟩
    unfold B_v
    let x0 := σ (τ (σ v))
    let y0 := τ v
    have hx0_in : x0 ∈ (Finset.univ.erase v).erase (σ v) :=
      Finset.mem_erase.mpr ⟨hax.symm, Finset.mem_erase.mpr ⟨hvx.symm, Finset.mem_univ _⟩⟩
    have hy0_in : y0 ∈ (((Finset.univ.erase v).erase (σ v)).erase x0).erase (σ x0) := by
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
      exact ⟨by simp only [x0, pm_invol hσ]; exact hyc, hyx, hay.symm, hvy.symm, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single x0]
    · rw [Finset.sum_eq_single y0]
      · rw [if_pos hdeq.symm]
      · intro y hy hne
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
        refine if_neg fun heq => hne ?_
        have := congrArg (fun π : Equiv.Perm α => π v) heq
        rw [dStep_apply_v hσ hy.2.2.2.1] at this
        exact this.symm
      · intro h; exact (h hy0_in).elim
    · intro x hx hne
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
      refine if_neg fun heq => hne ?_
      have := congrArg (fun π : Equiv.Perm α => π (σ v)) heq
      rw [dStep_apply_σv hσ hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1] at this
      exact ((pm_eq_iff hσ).mp this.symm).symm
    · intro h; exact (h hx0_in).elim

/-- On a 6-element set, two distinct matchings sharing an edge differ by a single 4-cycle. -/
lemma card6_one_common_edge {α : Type} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 6) {σ τ : Equiv.Perm α} (hσ : IsPM σ) (hτ : IsPM τ)
    (hne : σ ≠ τ) {a : α} (ha : σ a = τ a) :
    (∑ z : α, indEdge z (σ z) τ = 2) ∧ T_sum σ τ = 4 ∧ A_full σ τ = 0 ∧ B_sum σ τ = 0 := by
  have hA : A_full σ τ = 0 := by
    simp [A_full, not_isSingleCycle_of_common_edge (k := 3) (by omega) hcard hσ hτ ha]
  have hB : B_sum σ τ = 0 := by
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
    refine if_neg fun heq => ?_
    have h6 : ({v, σ v, x, σ x, y, σ y} : Finset α) = Finset.univ := by
      apply Finset.eq_univ_of_card
      have h1 : σ v ≠ v := hσ.2 v
      have h2 : x ≠ σ v := hx.1
      have h3 : x ≠ v := hx.2.1
      have h4 : σ x ≠ x := hσ.2 x
      have h5 : σ x ≠ σ v := fun h => h3 (σ.injective h)
      have h6' : σ x ≠ v := fun h => h2 ((pm_eq_iff hσ).mp h).symm
      have h7 : y ≠ σ x := hy.1
      have h8 : y ≠ x := hy.2.1
      have h9 : y ≠ σ v := hy.2.2.1
      have h10 : y ≠ v := hy.2.2.2.1
      have h11 : σ y ≠ y := hσ.2 y
      have h12 : σ y ≠ σ x := fun h => h8 (σ.injective h)
      have h13 : σ y ≠ x := fun h => h7 ((pm_eq_iff hσ).mp h).symm
      have h14 : σ y ≠ σ v := fun h => h10 (σ.injective h)
      have h15 : σ y ≠ v := fun h => h9 ((pm_eq_iff hσ).mp h).symm
      rw [Finset.card_insert_of_notMem (by simp [h1.symm, h3.symm, h6'.symm, h10.symm, h15.symm]),
        Finset.card_insert_of_notMem (by simp [h2.symm, h5.symm, h9.symm, h14.symm]),
        Finset.card_insert_of_notMem (by simp [h4.symm, h8.symm, h13.symm]),
        Finset.card_insert_of_notMem (by simp [h7.symm, h12.symm]),
        Finset.card_pair h11.symm, hcard]
    have ha_in : a ∈ ({v, σ v, x, σ x, y, σ y} : Finset α) := h6 ▸ Finset.mem_univ a
    have hτa : dStep σ v x y a = σ a := by unfold dStep; rw [← heq, ← ha]
    rw [dStep_eq_iff_same hσ rfl hx.2.1 hx.1 hy.2.2.2.1 hy.2.1 hy.2.2.1 hy.1] at hτa
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
    rcases ha_in with rfl | h | rfl | h | rfl | h
    · exact hτa.1 rfl
    · exact hτa.2.1 ((pm_eq_iff hσ).mp h.symm).symm
    · exact hτa.2.2.1 rfl
    · exact hτa.2.2.2.1 ((pm_eq_iff hσ).mp h.symm).symm
    · exact hτa.2.2.2.2.1 rfl
    · exact hτa.2.2.2.2.2 ((pm_eq_iff hσ).mp h.symm).symm
  -- On E = α \ {a, σ a} (size 4), σ ≠ τ implies no other fixed point!
  let E := (Finset.univ.erase a).erase (σ a)
  have hE_card : E.card = 4 := by
    have h1 : σ a ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hσ.2 a, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, hcard]
  have hno_E : ∀ z ∈ E, σ z ≠ τ z := by
    intro z hz hzeq
    apply hne
    ext w
    let S4 : Finset α := {a, σ a, z, σ z}
    have hz' : z ≠ σ a ∧ z ≠ a := by simpa [E, Finset.mem_erase] using hz
    have hσz_a : σ z ≠ a := fun h => hz'.1 ((pm_eq_iff hσ).mp h).symm
    have hσz_σa : σ z ≠ σ a := fun h => hz'.2 (σ.injective h)
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [(hσ.2 a).symm, hz'.2.symm, hσz_a.symm]),
        Finset.card_insert_of_notMem (by simp [hz'.1.symm, hσz_σa.symm]),
        Finset.card_pair (hσ.2 z).symm]
    have hcomp_card : (Finset.univ \ S4).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hS4_card]
    obtain ⟨r, s, hrs, hcomp⟩ := Finset.card_eq_two.mp hcomp_card
    have hS4_σ : ∀ u ∈ S4, σ u ∈ S4 := by
      intro u hu; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (pm_invol hσ a)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (pm_invol hσ z)))
    have hS4_τ : ∀ u ∈ S4, τ u ∈ S4 := by
      intro u hu; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ha.symm)
      · exact Or.inl (by rw [ha, pm_invol hτ])
      · exact Or.inr (Or.inr (Or.inr hzeq.symm))
      · exact Or.inr (Or.inr (Or.inl (by rw [hzeq, pm_invol hτ])))
    have hr_not : r ∉ S4 := (Finset.mem_sdiff.mp (hcomp ▸ Finset.mem_insert_self r {s})).2
    have hσr : σ r = s := by
      have hm : σ r ∈ ({r, s} : Finset α) := by
        rw [← hcomp, Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, fun h => hr_not (by simpa [pm_invol hσ] using hS4_σ (σ r) h)⟩
      exact (by simpa using hm : σ r = r ∨ σ r = s).resolve_left (hσ.2 r)
    have hτr : τ r = s := by
      have hm : τ r ∈ ({r, s} : Finset α) := by
        rw [← hcomp, Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, fun h => hr_not (by simpa [pm_invol hτ] using hS4_τ (τ r) h)⟩
      exact (by simpa using hm : τ r = r ∨ τ r = s).resolve_left (hτ.2 r)
    by_cases hw : w ∈ S4
    · simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ha
      · rw [pm_invol hσ, ha, pm_invol hτ]
      · exact hzeq
      · rw [pm_invol hσ, hzeq, pm_invol hτ]
    · have hw' : w ∈ ({r, s} : Finset α) := by rw [← hcomp, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact hσr.trans hτr.symm
      · rw [← hσr, pm_invol hσ, hσr, ← hτr, pm_invol hτ]
  have hind : ∑ z : α, indEdge z (σ z) τ = 2 := by
    have h1 : σ a ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hσ.2 a, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ h1]
    have hrest : ∑ z ∈ E, indEdge z (σ z) τ = 0 :=
      Finset.sum_eq_zero fun z hz => by simp [indEdge, (hno_E z hz).symm]
    have hτ_σa : τ (σ a) = a := by rw [ha, pm_invol hτ]
    change indEdge a (σ a) τ + (indEdge (σ a) (σ (σ a)) τ + ∑ z ∈ E, indEdge z (σ z) τ) = 2
    rw [hrest, pm_invol hσ]
    simp [indEdge, ha.symm, hτ_σa]; norm_num
  have hT : T_sum σ τ = 4 := by
    have h1 : σ a ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hσ.2 a, Finset.mem_univ _⟩
    unfold T_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ h1]
    have hTa : T_v a σ τ = 0 := by simp [T_v, ha]
    have hTσa : T_v (σ a) σ τ = 0 := by
      have hτ_σa : τ (σ a) = a := by rw [ha, pm_invol hτ]
      simp [T_v, pm_invol hσ, hτ_σa]
    have hTE : ∀ v ∈ E, T_v v σ τ = 1 := by
      intro v hv
      have hv' : v ≠ σ a ∧ v ≠ a := by simpa [E, Finset.mem_erase] using hv
      have hne_v : σ v ≠ τ v := hno_E v hv
      have hτv_ne_v : τ v ≠ v := hτ.2 v
      have hτeq : τ = swapStep σ v (τ v) := by
        have hσv_a : σ v ≠ a := fun h => hv'.1 ((pm_eq_iff hσ).mp h).symm
        have hσv_σa : σ v ≠ σ a := fun h => hv'.2 (σ.injective h)
        have hτv_a : τ v ≠ a := fun h => hv'.1 (ha.trans ((pm_eq_iff hτ).mp h)).symm
        have hτv_σa : τ v ≠ σ a := fun h => hv'.2 (τ.injective (h.trans ha))
        have hστv_v : σ (τ v) ≠ v := fun h => hne_v ((pm_eq_iff hσ).mp h)
        have hστv_σv : σ (τ v) ≠ σ v := fun h => hτv_ne_v (σ.injective h)
        have hστv_τv : σ (τ v) ≠ τ v := hσ.2 (τ v)
        have hστv_a : σ (τ v) ≠ a := fun h => hτv_σa ((pm_eq_iff hσ).mp h).symm
        have hστv_σa : σ (τ v) ≠ σ a := fun h => hτv_a (σ.injective h)
        have hall : ({a, σ a, v, σ v, τ v, σ (τ v)} : Finset α) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [(hσ.2 a).symm, hv'.2.symm, hσv_a.symm, hτv_a.symm, hστv_a.symm]),
            Finset.card_insert_of_notMem (by simp [hv'.1.symm, hσv_σa.symm, hτv_σa.symm, hστv_σa.symm]),
            Finset.card_insert_of_notMem (by simp [(hσ.2 v).symm, hτv_ne_v.symm, hστv_v.symm]),
            Finset.card_insert_of_notMem (by simp [hne_v, hστv_σv.symm]),
            Finset.card_pair hστv_τv.symm, hcard]
        have hτ_σv : τ (σ v) = σ (τ v) := by
          have hm : τ (σ v) ∈ ({a, σ a, v, σ v, τ v, σ (τ v)} : Finset α) := hall ▸ Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h | h | h
          · exact (hσv_σa (((pm_eq_iff hτ).mp h).symm.trans ha.symm)).elim
          · exact (hσv_a (τ.injective (h.trans ha))).elim
          · exact (hne_v ((pm_eq_iff hτ).mp h).symm).elim
          · exact (hτ.2 (σ v) h).elim
          · exact (hσ.2 v (τ.injective h)).elim
          · exact h
        ext z
        have hz : z ∈ ({a, σ a, v, σ v, τ v, σ (τ v)} : Finset α) := hall ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [swapStep_apply_other hσ hv'.2.symm hσv_a.symm hτv_a.symm hστv_a.symm, ha]
        · rw [swapStep_apply_other hσ hv'.1.symm hσv_σa.symm hτv_σa.symm hστv_σa.symm,
            pm_invol hσ, ha, pm_invol hτ]
        · exact (swapStep_apply_self hσ hτv_ne_v).symm
        · rw [swapStep_apply_old hσ hτv_ne_v, hτ_σv]
        · rw [swapStep_apply_target hσ hτv_ne_v, pm_invol hτ]
        · rw [swapStep_apply_partner hσ hτv_ne_v, ← hτ_σv, pm_invol hτ]
      unfold T_v; rw [if_pos ⟨hne_v, hτeq⟩]
    change T_v a σ τ + (T_v (σ a) σ τ + ∑ v ∈ E, T_v v σ τ) = 4
    rw [hTa, hTσa, Finset.sum_congr rfl hTE, Finset.sum_const, nsmul_eq_mul, mul_one, hE_card]
    norm_num
  exact ⟨hind, hT, hA, hB⟩

/-- Base case `m = 3`: exact eigenvalues of `T_sum`, `A_full`, `Q_ker` on `(S_le1 α)ᗮ`. -/
lemma base_case_m3 {α : Type} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 6) {x : HSpace α} (hx : x ∈ (S_le1 α)ᗮ) :
    opH T_sum x = (-12 : ℝ) • x ∧
    opH A_full x = (2 : ℝ) • x ∧
    opH Q_ker x = (24 : ℝ) • x := by
  have hx0 : ∑ τ ∈ M α, ofH x τ = 0 :=
    (mem_S_0_perp_iff x).mp (Submodule.orthogonal_le (S_0_le_S_le1 (k := 3) (by omega) hcard) hx)
  have hx1 : ∀ a b : α, a ≠ b → ∑ τ ∈ M α, indEdge a b τ * ofH x τ = 0 := by
    intro a b hab
    have h := (mem_S_le1_perp_iff x).mp hx a b hab
    rw [Finset.sum_filter] at h
    convert h using 1
    exact Finset.sum_congr rfl fun τ _ => by simp [indEdge]
  have hpt : ∀ σ ∈ M α, ∀ τ ∈ M α,
      (∑ a : α, indEdge a (σ a) τ = 6 * (if σ = τ then (1 : ℝ) else 0) + (1 / 2 : ℝ) * T_sum σ τ) ∧
      ((1 : ℝ) = (if σ = τ then (1 : ℝ) else 0) + (1 / 4 : ℝ) * T_sum σ τ + A_full σ τ) ∧
      B_sum σ τ = 6 * A_full σ τ := by
    intro σ hσ τ hτ
    have hσPM : IsPM σ := mem_M_iff.mp hσ
    have hτPM : IsPM τ := mem_M_iff.mp hτ
    by_cases heq : σ = τ
    · subst heq
      have hA : A_full σ σ = 0 := by
        obtain ⟨v⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
        simp [A_full, not_isSingleCycle_of_common_edge (k := 3) (by omega) hcard hσPM hσPM (rfl : σ v = σ v)]
      have hT : T_sum σ σ = 0 := Finset.sum_eq_zero fun v _ => by simp [T_v]
      have hB : B_sum σ σ = 0 := by
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
        refine if_neg fun h => hy.2.2.1 ?_
        have := congrArg (fun π : Equiv.Perm α => π v) h
        rw [dStep_apply_v hσPM hy.2.2.2.1] at this
        exact this.symm
      have hind : ∑ a : α, indEdge a (σ a) σ = 6 := by
        simp [indEdge, hcard]
      simp [hind, hT, hA, hB]
    · by_cases hcom : ∃ a : α, σ a = τ a
      · obtain ⟨a, ha⟩ := hcom
        obtain ⟨hind, hT, hA, hB⟩ := card6_one_common_edge hcard hσPM hτPM heq ha
        simp [heq, hind, hT, hA, hB]; norm_num
      · push Not at hcom
        obtain ⟨hsc, hTv, hBv⟩ := card6_no_common_edge hcard hσPM hτPM hcom
        have hind : ∑ a : α, indEdge a (σ a) τ = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [indEdge, (hcom a).symm]
        have hT : T_sum σ τ = 0 := Finset.sum_eq_zero fun v _ => hTv v
        have hA : A_full σ τ = 1 := by simp [A_full, hsc]
        have hB : B_sum σ τ = 6 := by
          unfold B_sum; simp [hBv, hcard]
        simp [heq, hind, hT, hA, hB]
  have hT_eq : opH T_sum x = (-12 : ℝ) • x := by
    ext s
    have h0 : ∑ τ ∈ M α, (∑ a : α, indEdge a (s.1 a) τ) * ofH x τ = 0 := by
      have hsw : ∑ τ ∈ M α, (∑ a : α, indEdge a (s.1 a) τ) * ofH x τ =
          ∑ a : α, ∑ τ ∈ M α, indEdge a (s.1 a) τ * ofH x τ := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      rw [hsw]
      exact Finset.sum_eq_zero fun a _ => hx1 a (s.1 a) ((mem_M_iff.mp s.2).2 a).symm
    have h1 : ∑ τ ∈ M α, (∑ a : α, indEdge a (s.1 a) τ) * ofH x τ =
        6 * ofH x s.1 + (1 / 2 : ℝ) * applyK T_sum (ofH x) s.1 := by
      unfold applyK
      have hc : ∑ τ ∈ M α, (∑ a : α, indEdge a (s.1 a) τ) * ofH x τ =
          ∑ τ ∈ M α, (6 * (if s.1 = τ then ofH x τ else 0) + (1 / 2 : ℝ) * (T_sum s.1 τ * ofH x τ)) :=
        Finset.sum_congr rfl fun τ hτ => by
          rw [(hpt s.1 s.2 τ hτ).1]; split_ifs <;> ring
      rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq,
        if_pos s.2]
    have hval : applyK T_sum (ofH x) s.1 = -12 * ofH x s.1 := by linarith
    simpa [opH, ofH, s.2] using hval
  have hA_eq : opH A_full x = (2 : ℝ) • x := by
    ext s
    have h1 : ∑ τ ∈ M α, ofH x τ =
        ofH x s.1 + (1 / 4 : ℝ) * applyK T_sum (ofH x) s.1 + applyK A_full (ofH x) s.1 := by
      unfold applyK
      have hc : ∑ τ ∈ M α, ofH x τ =
          ∑ τ ∈ M α, ((if s.1 = τ then ofH x τ else 0) + (1 / 4 : ℝ) * (T_sum s.1 τ * ofH x τ) +
            A_full s.1 τ * ofH x τ) :=
        Finset.sum_congr rfl fun τ hτ => by
          have := congrArg (· * ofH x τ) (hpt s.1 s.2 τ hτ).2.1
          simpa [ite_mul, add_mul, mul_assoc] using this
      rw [hc, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        if_pos s.2]
    have hTs : applyK T_sum (ofH x) s.1 = -12 * ofH x s.1 := by
      have := congrArg (fun y : HSpace α => y.ofLp s) hT_eq
      simpa [opH, ofH, s.2] using this
    have hval : applyK A_full (ofH x) s.1 = 2 * ofH x s.1 := by linarith
    simpa [opH, ofH, s.2] using hval
  have hQ_eq : opH Q_ker x = (24 : ℝ) • x := by
    ext s
    have hTs : applyK T_sum (ofH x) s.1 = -12 * ofH x s.1 := by
      have := congrArg (fun y : HSpace α => y.ofLp s) hT_eq
      simpa [opH, ofH, s.2] using this
    have hAs : applyK A_full (ofH x) s.1 = 2 * ofH x s.1 := by
      have := congrArg (fun y : HSpace α => y.ofLp s) hA_eq
      simpa [opH, ofH, s.2] using this
    have hBs : applyK B_sum (ofH x) s.1 = 6 * applyK A_full (ofH x) s.1 := by
      unfold applyK
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ hτ => by rw [(hpt s.1 s.2 τ hτ).2.2]; ring
    have hQs : applyK Q_ker (ofH x) s.1 =
        24 * ofH x s.1 + applyK T_sum (ofH x) s.1 + applyK B_sum (ofH x) s.1 := by
      unfold applyK
      have hc : ∑ τ ∈ M α, Q_ker s.1 τ * ofH x τ =
          ∑ τ ∈ M α, (24 * (if s.1 = τ then ofH x τ else 0) + T_sum s.1 τ * ofH x τ +
            B_sum s.1 τ * ofH x τ) :=
        Finset.sum_congr rfl fun τ hτ => by
          rw [Q_ker_eq (k := 3) (by omega) hcard s.2 hτ]; split_ifs <;> ring
      rw [hc, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        if_pos s.2]
    have hval : applyK Q_ker (ofH x) s.1 = 24 * ofH x s.1 := by linarith
    simpa [opH, ofH, s.2] using hval
  exact ⟨hT_eq, hA_eq, hQ_eq⟩

/-! ### Closed Inductive Bounds on `(S_le1 α)ᗮ` for ALL `m ≥ 3` -/

def t1_bound (m : ℕ) : ℝ :=
  if m = 3 then -3 else ((m : ℝ) - 2) * ((m : ℝ) - 3)

def q1_bound (m : ℕ) : ℝ :=
  if m ≤ 6 then ((m : ℝ) - 1) ^ 2 else 4 * (m : ℝ) ^ 2 - 32 * (m : ℝ) + 80

def B1_bound (m : ℕ) : ℝ :=
  if m = 3 then 2
  else if m = 4 then 6
  else if m = 5 then 24
  else if m = 6 then 120
  else 2 * (Nat.doubleFactorial (2 * m - 6) : ℝ)

noncomputable def q2_bound (m : ℕ) : ℝ :=
  (((m : ℝ) - 1) / ((m : ℝ) - 3)) * (q1_bound (m - 1) - 1)

noncomputable def t2_bound (m : ℕ) : ℝ :=
  ((m : ℝ) / ((m : ℝ) - 2)) * t1_bound (m - 1)

lemma t2_le_t1 {m : ℕ} (hm : 4 ≤ m) : t2_bound m ≤ t1_bound m := by
  unfold t2_bound t1_bound
  have hm4 : m ≠ 3 := by omega
  rw [if_neg hm4]
  by_cases h4 : m = 4
  · subst h4; norm_num
  · have hm1 : m - 1 ≠ 3 := by omega
    rw [if_neg hm1]
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub]
    have hden : (0 : ℝ) < (m : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 5 ≤ m)
    nlinarith

lemma q2_le_q1 {m : ℕ} (hm : 4 ≤ m) : q2_bound m ≤ q1_bound m := by
  unfold q2_bound q1_bound
  rcases (by omega : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m) with rfl | rfl | rfl | rfl | h8
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h1 : ¬ (m - 1 ≤ 6) := by omega
    have h2 : ¬ (m ≤ 6) := by omega
    rw [if_neg h1, if_neg h2]
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub]
    have hmr : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h8
    have hden : (0 : ℝ) < (m : ℝ) - 3 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith

lemma q2_le_sq {m : ℕ} (hm : 8 ≤ m) : q2_bound m ≤ (2 * (m : ℝ) - 6) ^ 2 := by
  have h1 : q2_bound m ≤ q1_bound m := q2_le_q1 (by omega)
  unfold q1_bound at h1
  rw [if_neg (by omega : ¬ m ≤ 6)] at h1
  have hmr : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

lemma B1_step_bound {m : ℕ} (hm : 4 ≤ m) :
    (B1_bound (m - 1)) ^ 2 * q2_bound m ≤ (B1_bound m) ^ 2 := by
  rcases (by omega : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m) with rfl | rfl | rfl | rfl | h8
  · norm_num [B1_bound, q2_bound, q1_bound]
  · norm_num [B1_bound, q2_bound, q1_bound]
  · norm_num [B1_bound, q2_bound, q1_bound]
  · norm_num [B1_bound, q2_bound, q1_bound, show Nat.doubleFactorial (2 * 7 - 6) = 384 from rfl]
  · have hq := q2_le_sq h8
    have hB1 : B1_bound (m - 1) = 2 * (Nat.doubleFactorial (2 * m - 8) : ℝ) := by
      unfold B1_bound
      have : m - 1 ≠ 3 ∧ m - 1 ≠ 4 ∧ m - 1 ≠ 5 ∧ m - 1 ≠ 6 := by omega
      simp [this, show 2 * (m - 1) - 6 = 2 * m - 8 by omega]
    have hB2 : B1_bound m = 2 * (Nat.doubleFactorial (2 * m - 6) : ℝ) := by
      unfold B1_bound
      have : m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧ m ≠ 6 := by omega
      simp [this]
    have hdf : (Nat.doubleFactorial (2 * m - 6) : ℝ) =
        (2 * (m : ℝ) - 6) * (Nat.doubleFactorial (2 * m - 8) : ℝ) := by
      have hnat : Nat.doubleFactorial (2 * m - 6) = (2 * m - 6) * Nat.doubleFactorial (2 * m - 8) := by
        have h1 : 2 * m - 6 = (2 * m - 8) + 2 := by omega
        rw [h1, Nat.doubleFactorial_add_two]
      have hsub : ((2 * m - 6 : ℕ) : ℝ) = 2 * (m : ℝ) - 6 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hnat, Nat.cast_mul, hsub]
    rw [hB1, hB2, hdf]
    have hnn : 0 ≤ (2 * (Nat.doubleFactorial (2 * m - 8) : ℝ)) ^ 2 := sq_nonneg _
    nlinarith

/-- Fiberwise bound on `normSqM (applyK (A_sub v) (ofH x))` from `A_full` bound on `Sub2`. -/
lemma normSqM_applyK_A_sub_le {α : Type} [Fintype α] [DecidableEq α]
    (v : α) (x : HSpace α) (C : ℝ)
    (hfib : ∀ b ∈ Finset.univ.erase v, ∀ hvb : v ≠ b,
      ‖opH A_full (toH (resVec hvb (ofH x)))‖ ^ 2 ≤
        C ^ 2 * ‖toH (resVec hvb (ofH x))‖ ^ 2) :
    normSqM (applyK (A_sub v) (ofH x)) ≤ C ^ 2 * ‖x‖ ^ 2 := by
  have hpart : M α = (Finset.univ.erase v).biUnion (fun b => (M α).filter (fun σ => σ v = b)) := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter]
    exact ⟨fun hσ => ⟨σ v, (mem_M_iff.mp hσ).2 v, hσ, rfl⟩, fun ⟨_, _, hσ, _⟩ => hσ⟩
  have hdisj : ((Finset.univ.erase v : Finset α) : Set α).PairwiseDisjoint
      (fun b => (M α).filter (fun σ => σ v = b)) := by
    intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun σ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hL : normSqM (applyK (A_sub v) (ofH x)) =
      ∑ b ∈ Finset.univ.erase v,
        if hvb : v ≠ b then ‖opH A_full (toH (resVec hvb (ofH x)))‖ ^ 2 else 0 := by
    unfold normSqM
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hvb : v ≠ b := (Finset.mem_erase.mp hb).1.symm
    rw [dif_pos hvb, sum_fiber_eq_sum_sub2 hvb, normSq_opH]
    unfold normSqM
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    congr 1
    unfold applyK
    have hfilt : ∑ τ ∈ M α, A_sub v (extend2 hvb ρ) τ * ofH x τ =
        ∑ τ ∈ (M α).filter (fun τ => τ v = b), A_sub v (extend2 hvb ρ) τ * ofH x τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : τ v = b
      · simp [h]
      · have : A_sub v (extend2 hvb ρ) τ = 0 := by
          simp [A_sub, extend2_apply_left, Ne.symm h]
        simp [h, this]
    rw [hfilt, sum_fiber_eq_sum_sub2 hvb]
    refine Finset.sum_congr rfl fun π hπ => ?_
    rw [A_sub_extend2 hvb (mem_M_iff.mp hρ) (mem_M_iff.mp hπ), ofH_toH _ hπ]
    rfl
  have hR : ‖x‖ ^ 2 =
      ∑ b ∈ Finset.univ.erase v,
        if hvb : v ≠ b then ‖toH (resVec hvb (ofH x))‖ ^ 2 else 0 := by
    rw [normSq_eq_normSqM]
    unfold normSqM
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hvb : v ≠ b := (Finset.mem_erase.mp hb).1.symm
    rw [dif_pos hvb, sum_fiber_eq_sum_sub2 hvb, normSq_eq_normSqM]
    unfold normSqM
    refine Finset.sum_congr rfl fun ρ hρ => by rw [ofH_toH _ hρ]; rfl
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hvb : v ≠ b := (Finset.mem_erase.mp hb).1.symm
  rw [dif_pos hvb, dif_pos hvb]
  exact hfib b hb hvb

/-- Two-dimensional Cauchy-Schwarz over a product finset. -/
lemma sum_sum_mul_sq_le {α β : Type*} (s : Finset α) (t : Finset β) (f g : α → β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b * g a b) ^ 2 ≤
    (∑ a ∈ s, ∑ b ∈ t, (f a b) ^ 2) * (∑ a ∈ s, ∑ b ∈ t, (g a b) ^ 2) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ t) (fun p => f p.1 p.2) (fun p => g p.1 p.2)
  simpa [Finset.sum_product] using h1

/-- Lift a `T_sum` upper bound from `Sub2` fibers to the whole space. -/
lemma T_sum_S_le2_perp_of_sub {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 4 ≤ n) (hcard : Fintype.card α = 2 * n) {x : HSpace α}
    (hsub : ∀ a : α, ∀ b ∈ Finset.univ.erase a, ∀ hab : a ≠ b,
      inner ℝ (toH (resVec hab (ofH x))) (opH T_sum (toH (resVec hab (ofH x)))) ≤
        4 * t1_bound (n - 1) * ‖toH (resVec hab (ofH x))‖ ^ 2) :
    inner ℝ x (opH T_sum x) ≤ 4 * t2_bound n * ‖x‖ ^ 2 := by
  have hfib := sum_fiber_quadM_T_sum (by omega) hcard (ofH x)
  have hsum_le :
      ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then quadM T_sum (resVec h (ofH x)) else 0) ≤
      ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then 4 * t1_bound (n - 1) * normSqM (resVec h (ofH x)) else 0) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    rw [dif_pos hab, dif_pos hab]
    have hb1 := hsub a b hb hab
    rw [inner_opH_eq_quadM, normSq_eq_normSqM] at hb1
    have hq : quadM T_sum (ofH (toH (resVec hab (ofH x)))) = quadM T_sum (resVec hab (ofH x)) :=
      Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun τ hτ => by
        rw [ofH_toH _ hσ, ofH_toH _ hτ]
    have hn' : normSqM (ofH (toH (resVec hab (ofH x)))) = normSqM (resVec hab (ofH x)) :=
      Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH _ hσ]
    rwa [hq, hn'] at hb1
  have hR :
      ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then 4 * t1_bound (n - 1) * normSqM (resVec h (ofH x)) else 0) =
      4 * t1_bound (n - 1) * (2 * (n : ℝ) * normSqM (ofH x)) := by
    rw [← sum_fiber_normSqM hcard (ofH x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
  rw [hfib, hR] at hsum_le
  rw [inner_opH_eq_quadM, normSq_eq_normSqM]
  unfold t2_bound
  have hden : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have heq : (2 * (n : ℝ) - 4) * (4 * ((n : ℝ) / ((n : ℝ) - 2) * t1_bound (n - 1)) * normSqM (ofH x)) =
      4 * t1_bound (n - 1) * (2 * (n : ℝ) * normSqM (ofH x)) := by
    field_simp [ne_of_gt hden]; ring
  nlinarith

/-- Lift a `Q_ker` upper bound from `Sub2` fibers to the whole space. -/
lemma Q_ker_S_le2_perp_of_sub {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 4 ≤ n) (hcard : Fintype.card α = 2 * n) {x : HSpace α}
    (hsub : ∀ a : α, ∀ b ∈ Finset.univ.erase a, ∀ hab : a ≠ b,
      inner ℝ (toH (resVec hab (ofH x))) (opH Q_ker (toH (resVec hab (ofH x)))) ≤
        2 * ((n - 1 : ℕ) : ℝ) * q1_bound (n - 1) * ‖toH (resVec hab (ofH x))‖ ^ 2) :
    inner ℝ x (opH Q_ker x) ≤ 2 * (n : ℝ) * q2_bound n * ‖x‖ ^ 2 := by
  have hfib := sum_fiber_quadM_Q_ker_ge hn hcard (ofH x)
  have hsum_le :
      ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then quadM Q_ker (resVec h (ofH x)) else 0) ≤
      ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then 2 * ((n - 1 : ℕ) : ℝ) * q1_bound (n - 1) * normSqM (resVec h (ofH x)) else 0) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    rw [dif_pos hab, dif_pos hab]
    have hb2 := hsub a b hb hab
    rw [inner_opH_eq_quadM, normSq_eq_normSqM] at hb2
    have hq : quadM Q_ker (ofH (toH (resVec hab (ofH x)))) = quadM Q_ker (resVec hab (ofH x)) :=
      Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun τ hτ => by
        rw [ofH_toH _ hσ, ofH_toH _ hτ]
    have hn' : normSqM (ofH (toH (resVec hab (ofH x)))) = normSqM (resVec hab (ofH x)) :=
      Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH _ hσ]
    rwa [hq, hn'] at hb2
  have hR :
      ∑ a : α, ∑ b ∈ Finset.univ.erase a,
        (if h : a ≠ b then 2 * ((n - 1 : ℕ) : ℝ) * q1_bound (n - 1) * normSqM (resVec h (ofH x)) else 0) =
      2 * ((n : ℝ) - 1) * q1_bound (n - 1) * (2 * (n : ℝ) * normSqM (ofH x)) := by
    rw [← sum_fiber_normSqM hcard (ofH x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; split_ifs <;> ring
  have hcomb := le_trans hfib (hR ▸ hsum_le)
  rw [inner_opH_eq_quadM, normSq_eq_normSqM]
  unfold q2_bound
  have hden : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have heq : (2 * (n : ℝ) - 6) * (2 * (n : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) - 3) * (q1_bound (n - 1) - 1)) * normSqM (ofH x)) +
      4 * (n : ℝ) * ((n : ℝ) - 1) * normSqM (ofH x) =
      2 * ((n : ℝ) - 1) * q1_bound (n - 1) * (2 * (n : ℝ) * normSqM (ofH x)) := by
    field_simp [ne_of_gt hden]; ring
  nlinarith

/-- Lift an `A_full` norm bound from `Sub2` fibers using Cauchy-Schwarz and the `Q_ker` bound. -/
lemma A_full_S_le2_perp_of_sub {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 4 ≤ n) (hcard : Fintype.card α = 2 * n) {x : HSpace α}
    (hQ : inner ℝ x (opH Q_ker x) ≤ 2 * (n : ℝ) * q2_bound n * ‖x‖ ^ 2)
    (hsub : ∀ v : α, ∀ b ∈ Finset.univ.erase v, ∀ hvb : v ≠ b,
      ‖opH A_full (toH (resVec hvb (ofH (opH A_full x))))‖ ^ 2 ≤
        (B1_bound (n - 1)) ^ 2 * ‖toH (resVec hvb (ofH (opH A_full x)))‖ ^ 2) :
    ‖opH A_full x‖ ^ 2 ≤ (B1_bound n) ^ 2 * ‖x‖ ^ 2 := by
  let w := opH A_full x
  have hw_sq : 2 * (n : ℝ) * ‖w‖ ^ 2 =
      ∑ v : α, innerM (applyK (A_sub v) (ofH w)) (applyK (T_v v) (ofH x)) := by
    have h1 : ∀ v : α,
        inner ℝ w (opH A_full x) =
          innerM (applyK (A_sub v) (ofH w)) (applyK (T_v v) (ofH x)) := by
      intro v
      rw [inner_eq_innerM]
      unfold innerM applyK
      have hL : ∀ σ ∈ M α, ofH w σ * ofH (opH A_full x) σ =
          ∑ η ∈ M α, ofH w σ * (A_sub v σ η * ∑ τ ∈ M α, T_v v η τ * ofH x τ) := by
        intro σ hσ
        change ofH w σ * ofH (toH (applyK A_full (ofH x))) σ = _
        rw [ofH_toH _ hσ, applyK, Finset.mul_sum]
        have hcongr : ∑ τ ∈ M α, ofH w σ * (A_full σ τ * ofH x τ) =
            ∑ τ ∈ M α, ∑ η ∈ M α, ofH w σ * (A_sub v σ η * (T_v v η τ * ofH x τ)) :=
          Finset.sum_congr rfl fun τ hτ => by
            rw [A_full_eq_A_sub_mul_T_v (by omega) hcard v hσ hτ, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun η _ => by ring
        rw [hcongr, Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [A_sub_symm v σ η]; ring
    have hsum : ∑ _v : α, inner ℝ w (opH A_full x) =
        ∑ v : α, innerM (applyK (A_sub v) (ofH w)) (applyK (T_v v) (ofH x)) :=
      Finset.sum_congr rfl fun v _ => h1 v
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
    rw [← real_inner_self_eq_norm_sq]
    simpa [w, Nat.cast_mul, Nat.cast_ofNat] using hsum
  have hcs : (∑ v : α, innerM (applyK (A_sub v) (ofH w)) (applyK (T_v v) (ofH x))) ^ 2 ≤
      (∑ v : α, normSqM (applyK (A_sub v) (ofH w))) *
        (∑ v : α, normSqM (applyK (T_v v) (ofH x))) :=
    sum_sum_mul_sq_le Finset.univ (M α)
      (fun v σ => applyK (A_sub v) (ofH w) σ) (fun v σ => applyK (T_v v) (ofH x) σ)
  have hfac1 : ∑ v : α, normSqM (applyK (A_sub v) (ofH w)) ≤
      2 * (n : ℝ) * (B1_bound (n - 1)) ^ 2 * ‖w‖ ^ 2 := by
    have hv : ∀ v : α, normSqM (applyK (A_sub v) (ofH w)) ≤ (B1_bound (n - 1)) ^ 2 * ‖w‖ ^ 2 :=
      fun v => normSqM_applyK_A_sub_le v w (B1_bound (n - 1)) (hsub v)
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv v
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_mul,
      Nat.cast_ofNat] at hs
    linarith
  have hfac2 : ∑ v : α, normSqM (applyK (T_v v) (ofH x)) ≤
      2 * (n : ℝ) * q2_bound n * ‖x‖ ^ 2 := by
    rw [← quadM_Q_ker_eq_sum_normSqM, ← inner_opH_eq_quadM]
    exact hQ
  have hfac2_nn : 0 ≤ ∑ v : α, normSqM (applyK (T_v v) (ofH x)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod : (2 * (n : ℝ) * ‖w‖ ^ 2) ^ 2 ≤
      (2 * (n : ℝ) * (B1_bound (n - 1)) ^ 2 * ‖w‖ ^ 2) *
        (2 * (n : ℝ) * q2_bound n * ‖x‖ ^ 2) := by
    rw [hw_sq]
    exact le_trans hcs (mul_le_mul hfac1 hfac2 hfac2_nn (by positivity))
  have hstep : (B1_bound (n - 1)) ^ 2 * q2_bound n ≤ (B1_bound n) ^ 2 := B1_step_bound hn
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  by_cases hw0 : ‖w‖ ^ 2 = 0
  · rw [show ‖opH A_full x‖ ^ 2 = ‖w‖ ^ 2 from rfl, hw0]; positivity
  · have hw_pos : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
    have hpos : 0 < (2 * (n : ℝ)) ^ 2 * ‖w‖ ^ 2 := mul_pos (sq_pos_of_pos hn_pos) hw_pos
    have hmul_le : ((2 * (n : ℝ)) ^ 2 * ‖w‖ ^ 2) * ‖w‖ ^ 2 ≤
        ((2 * (n : ℝ)) ^ 2 * ‖w‖ ^ 2) * ((B1_bound (n - 1)) ^ 2 * q2_bound n * ‖x‖ ^ 2) := by
      convert hprod using 1 <;> ring
    have hdiv : ‖w‖ ^ 2 ≤ (B1_bound (n - 1)) ^ 2 * q2_bound n * ‖x‖ ^ 2 :=
      le_of_mul_le_mul_left hmul_le hpos
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hstep (sq_nonneg _))

/-- Closed elementary induction for `T_sum`, `Q_ker`, and `A_full` on `(S_le1 α)ᗮ` for ALL `m ≥ 3`. -/
lemma inductive_bounds :
    ∀ (m : ℕ), 3 ≤ m →
      ∀ (α : Type) [Fintype α] [DecidableEq α],
        Fintype.card α = 2 * m →
        ∀ x ∈ (S_le1 α)ᗮ,
          inner ℝ x (opH T_sum x) ≤ 4 * t1_bound m * ‖x‖ ^ 2 ∧
          inner ℝ x (opH Q_ker x) ≤ 2 * (m : ℝ) * q1_bound m * ‖x‖ ^ 2 ∧
          ‖opH A_full x‖ ^ 2 ≤ (B1_bound m) ^ 2 * ‖x‖ ^ 2 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro α _ _ hcard x hx
    obtain ⟨hT, hA, hQ⟩ := base_case_m3 hcard hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hT, inner_smul_right, real_inner_self_eq_norm_sq]; norm_num [t1_bound]
    · rw [hQ, inner_smul_right, real_inner_self_eq_norm_sq]; norm_num [q1_bound]
    · rw [hA, norm_smul, Real.norm_eq_abs, mul_pow]; norm_num [B1_bound]
  | succ k hk ih =>
    intro α _ _ hcard x hx
    have hn4 : 4 ≤ k + 1 := by omega
    obtain ⟨xm, hxm, xp, hxp, xperp, hxperp, hxeq, hmp, hm_p, hp_p⟩ :=
      exists_decomp_S_le1_perp (by omega) hcard hx
    have hnorm : ‖x‖ ^ 2 = ‖xm‖ ^ 2 + ‖xp‖ ^ 2 + ‖xperp‖ ^ 2 := by
      rw [hxeq, normSq_add3_orth hmp hm_p hp_p]
    have hT_perp : inner ℝ xperp (opH T_sum xperp) ≤ 4 * t2_bound (k + 1) * ‖xperp‖ ^ 2 :=
      T_sum_S_le2_perp_of_sub hn4 hcard fun a b _ hab => by
        simpa using (ih (Sub2 α a b) (card_sub2 hcard hab) _ (resVec_mem_S_le1_perp hxperp hab)).1
    have hQ_perp : inner ℝ xperp (opH Q_ker xperp) ≤
        2 * ((k + 1 : ℕ) : ℝ) * q2_bound (k + 1) * ‖xperp‖ ^ 2 :=
      Q_ker_S_le2_perp_of_sub hn4 hcard fun a b _ hab => by
        simpa using (ih (Sub2 α a b) (card_sub2 hcard hab) _ (resVec_mem_S_le1_perp hxperp hab)).2.1
    have hA_perp : ‖opH A_full xperp‖ ^ 2 ≤ (B1_bound (k + 1)) ^ 2 * ‖xperp‖ ^ 2 :=
      A_full_S_le2_perp_of_sub hn4 hcard hQ_perp fun v b _ hvb => by
        have hw_perp : opH A_full xperp ∈ (S_le2 α)ᗮ :=
          (opH_A_full_deg2 (by omega) hcard).2.1 xperp hxperp
        simpa using (ih (Sub2 α v b) (card_sub2 hcard hvb) _ (resVec_mem_S_le1_perp hw_perp hvb)).2.2
    refine ⟨?_, ?_, ?_⟩
    · have ⟨_, hT2, hTm, hTp⟩ := opH_T_sum_deg2 hn4 hcard
      rw [hnorm, hxeq, inner_opH_add3_orth (by omega) hcard hxm hxp hxperp hmp (hTm xm hxm) (hTp xp hxp)
        (hT2 xperp hxperp)]
      have h1 : 4 * (((k + 1 : ℕ) : ℝ) - 2) * (((k + 1 : ℕ) : ℝ) - 3) ≤ 4 * t1_bound (k + 1) := by
        unfold t1_bound; rw [if_neg (by omega)]; linarith
      have h2 : 4 * (((k + 1 : ℕ) : ℝ) - 2) * (((k + 1 : ℕ) : ℝ) - 3) - 12 ≤ 4 * t1_bound (k + 1) := by
        linarith
      have h3 : 4 * t2_bound (k + 1) ≤ 4 * t1_bound (k + 1) := by linarith [t2_le_t1 hn4]
      nlinarith [sq_nonneg ‖xm‖, sq_nonneg ‖xp‖, sq_nonneg ‖xperp‖]
    · have ⟨_, hQ2, hQm, hQp⟩ := opH_Q_ker_deg2 hn4 hcard
      rw [hnorm, hxeq, inner_opH_add3_orth (by omega) hcard hxm hxp hxperp hmp (hQm xm hxm) (hQp xp hxp)
        (hQ2 xperp hxperp)]
      have hV2_le : 8 * ((k + 1 : ℕ) : ℝ) ^ 3 - 64 * ((k + 1 : ℕ) : ℝ) ^ 2 +
          160 * ((k + 1 : ℕ) : ℝ) - 96 ≤ 2 * ((k + 1 : ℕ) : ℝ) * q1_bound (k + 1) := by
        unfold q1_bound
        rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with rfl | rfl | rfl | hk6
        · norm_num
        · norm_num
        · norm_num
        · rw [if_neg (by omega)]; linarith
      have hq2 := q2_le_q1 hn4
      have hn_nn : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by positivity
      have hq2' : 2 * ((k + 1 : ℕ) : ℝ) * q2_bound (k + 1) ≤
          2 * ((k + 1 : ℕ) : ℝ) * q1_bound (k + 1) :=
        mul_le_mul_of_nonneg_left hq2 hn_nn
      have hm_le : 8 * ((k + 1 : ℕ) : ℝ) ^ 3 - 64 * ((k + 1 : ℕ) : ℝ) ^ 2 +
          160 * ((k + 1 : ℕ) : ℝ) - 120 ≤ 2 * ((k + 1 : ℕ) : ℝ) * q1_bound (k + 1) := by linarith
      nlinarith [sq_nonneg ‖xm‖, sq_nonneg ‖xp‖, sq_nonneg ‖xperp‖]
    · have ⟨_, hA2, hAm, hAp⟩ := opH_A_full_deg2 (by omega) hcard
      rw [hnorm, hxeq, normSq_opH_add3_orth (by omega) hcard hxm hxp hmp (hAm xm hxm) (hAp xp hxp)
        (hA2 xperp hxperp)]
      have hV2_le : (2 * (Nat.doubleFactorial (2 * (k + 1) - 6) : ℝ)) ^ 2 ≤ (B1_bound (k + 1)) ^ 2 := by
        rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with rfl | rfl | rfl | hk6
        · norm_num [B1_bound, show Nat.doubleFactorial (2 * (3 + 1) - 6) = 2 from rfl]
        · norm_num [B1_bound, show Nat.doubleFactorial (2 * (4 + 1) - 6) = 8 from rfl]
        · norm_num [B1_bound, show Nat.doubleFactorial (2 * (5 + 1) - 6) = 48 from rfl]
        · unfold B1_bound
          have : k + 1 ≠ 3 ∧ k + 1 ≠ 4 ∧ k + 1 ≠ 5 ∧ k + 1 ≠ 6 := by omega
          simp [this]
      have hUm_le : (-(Nat.doubleFactorial (2 * (k + 1) - 6) : ℝ)) ^ 2 ≤
          (2 * (Nat.doubleFactorial (2 * (k + 1) - 6) : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖xm‖, sq_nonneg ‖xp‖, sq_nonneg ‖xperp‖]

/-! ## Section 5: Final Combined Cauchy–Schwarz for `W_ker k` (`k ≥ 7`) and `OMA.solution` -/

/-- Key algebraic inequality for the combined Cauchy-Schwarz bound on `W_ker k` (`k ≥ 7`). -/
lemma W_ker_key_ineq {k : ℕ} (hk : 7 ≤ k) :
    (B1_bound (k - 1)) ^ 2 *
      (q2_bound k + (8 * ((k : ℝ) - 3) / (k : ℝ)) * t2_bound k + 4 * ((k : ℝ) - 3) ^ 2) ≤
    ((3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ)) ^ 2 := by
  have hkr : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  rcases (by omega : k = 7 ∨ 8 ≤ k) with rfl | h8
  · norm_num [B1_bound, q2_bound, q1_bound, t2_bound, t1_bound,
      show Nat.doubleFactorial (2 * 7 - 4) = 3840 from rfl]
  · have hkr8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h8
    have hq : q2_bound k ≤ 4 * ((k : ℝ) - 3) ^ 2 := by
      have := q2_le_sq h8; linarith
    have ht : t2_bound k ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
      have := t2_le_t1 (by omega : 4 ≤ k)
      unfold t1_bound at this
      rwa [if_neg (by omega)] at this
    have hmid : q2_bound k + (8 * ((k : ℝ) - 3) / (k : ℝ)) * t2_bound k + 4 * ((k : ℝ) - 3) ^ 2 ≤
        16 * ((k : ℝ) - 3) ^ 2 := by
      have h1 : (8 * ((k : ℝ) - 3) / (k : ℝ)) * t2_bound k ≤
          (8 * ((k : ℝ) - 3) / (k : ℝ)) * (((k : ℝ) - 2) * ((k : ℝ) - 3)) :=
        mul_le_mul_of_nonneg_left ht (div_nonneg (by linarith) (by linarith))
      have h2 : (8 * ((k : ℝ) - 3) / (k : ℝ)) * (((k : ℝ) - 2) * ((k : ℝ) - 3)) ≤
          8 * ((k : ℝ) - 3) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < (k : ℝ))]
        nlinarith
      linarith
    have hB : B1_bound (k - 1) = 2 * (Nat.doubleFactorial (2 * k - 8) : ℝ) := by
      unfold B1_bound
      have : k - 1 ≠ 3 ∧ k - 1 ≠ 4 ∧ k - 1 ≠ 5 ∧ k - 1 ≠ 6 := by omega
      simp [this, show 2 * (k - 1) - 6 = 2 * k - 8 by omega]
    have hdf4 : (Nat.doubleFactorial (2 * k - 4) : ℝ) =
        (2 * (k : ℝ) - 4) * (2 * (k : ℝ) - 6) * (Nat.doubleFactorial (2 * k - 8) : ℝ) := by
      have hnat : Nat.doubleFactorial (2 * k - 4) =
          (2 * k - 4) * ((2 * k - 6) * Nat.doubleFactorial (2 * k - 8)) := by
        have e1 : 2 * k - 4 = (2 * k - 6) + 2 := by omega
        have e2 : 2 * k - 6 = (2 * k - 8) + 2 := by omega
        rw [e1, Nat.doubleFactorial_add_two, e2, Nat.doubleFactorial_add_two]
      have hs1 : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hs2 : ((2 * k - 6 : ℕ) : ℝ) = 2 * (k : ℝ) - 6 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hnat, Nat.cast_mul, Nat.cast_mul, hs1, hs2]; ring
    rw [hB, hdf4]
    have hstep1 : (2 * (Nat.doubleFactorial (2 * k - 8) : ℝ)) ^ 2 *
        (q2_bound k + (8 * ((k : ℝ) - 3) / (k : ℝ)) * t2_bound k + 4 * ((k : ℝ) - 3) ^ 2) ≤
        (2 * (Nat.doubleFactorial (2 * k - 8) : ℝ)) ^ 2 * (16 * ((k : ℝ) - 3) ^ 2) :=
      mul_le_mul_of_nonneg_left hmid (sq_nonneg _)
    refine le_trans hstep1 ?_
    have hpoly : 16 * (k : ℝ) ^ 2 ≤ 36 * ((k : ℝ) - 2) ^ 2 := by nlinarith
    have hrhs : ((3 / (k : ℝ)) * ((2 * (k : ℝ) - 4) * (2 * (k : ℝ) - 6) *
          (Nat.doubleFactorial (2 * k - 8) : ℝ))) ^ 2 =
        (36 * ((k : ℝ) - 2) ^ 2 / (k : ℝ) ^ 2) *
          (4 * ((k : ℝ) - 3) ^ 2 * (Nat.doubleFactorial (2 * k - 8) : ℝ) ^ 2) := by
      field_simp [hk0]; ring
    have hlhs : (2 * (Nat.doubleFactorial (2 * k - 8) : ℝ)) ^ 2 * (16 * ((k : ℝ) - 3) ^ 2) =
        16 * (4 * ((k : ℝ) - 3) ^ 2 * (Nat.doubleFactorial (2 * k - 8) : ℝ) ^ 2) := by ring
    rw [hlhs, hrhs]
    have hdiv : (16 : ℝ) ≤ 36 * ((k : ℝ) - 2) ^ 2 / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
      exact hpoly
    have hnn : 0 ≤ 4 * ((k : ℝ) - 3) ^ 2 * (Nat.doubleFactorial (2 * k - 8) : ℝ) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right hdiv hnn

lemma quadM_W_ker_S_le2_perp {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 7 ≤ k) (hcard : Fintype.card α = 2 * k) {x : HSpace α} (hx : x ∈ (S_le2 α)ᗮ) :
    -((3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ)) * ‖x‖ ^ 2 ≤
      inner ℝ x (opH (W_ker k) x) := by
  have hkr : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  -- 1. Express 2k * ⟨x, W_ker x⟩ as ∑_v ⟨A_sub v x, (T_v v + 2(k-3) I) x⟩
  have hW_id : 2 * (k : ℝ) * inner ℝ x (opH (W_ker k) x) =
      ∑ v : α, innerM (applyK (A_sub v) (ofH x))
        (fun σ => applyK (T_v v) (ofH x) σ + 2 * ((k : ℝ) - 3) * ofH x σ) := by
    rw [inner_opH_eq_quadM]
    have hpt : ∀ σ ∈ M α, ∀ τ ∈ M α,
        2 * (k : ℝ) * W_ker k σ τ =
          ∑ v : α, (∑ η ∈ M α, A_sub v σ η * T_v v η τ) +
          ∑ v : α, 2 * ((k : ℝ) - 3) * A_sub v σ τ := by
      intro σ hσ τ hτ
      unfold W_ker A_k1
      have hA : ∑ v : α, ∑ η ∈ M α, A_sub v σ η * T_v v η τ = 2 * (k : ℝ) * A_full σ τ := by
        have hc : ∑ v : α, ∑ η ∈ M α, A_sub v σ η * T_v v η τ = ∑ _v : α, A_full σ τ :=
          Finset.sum_congr rfl fun v _ => (A_full_eq_A_sub_mul_T_v (by omega) hcard v hσ hτ).symm
        rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        push_cast; ring
      rw [hA, ← Finset.mul_sum]
      field_simp [hk0]
    unfold quadM innerM applyK
    rw [Finset.mul_sum]
    have hL : ∑ σ ∈ M α, 2 * (k : ℝ) * ∑ τ ∈ M α, ofH x σ * W_ker k σ τ * ofH x τ =
        ∑ v : α, ∑ σ ∈ M α, ∑ τ ∈ M α,
          ofH x σ * ((∑ η ∈ M α, A_sub v σ η * T_v v η τ) + 2 * ((k : ℝ) - 3) * A_sub v σ τ) * ofH x τ := by
      have h1 : ∀ σ ∈ M α,
          2 * (k : ℝ) * ∑ τ ∈ M α, ofH x σ * W_ker k σ τ * ofH x τ =
          ∑ τ ∈ M α, ∑ v : α,
            ofH x σ * ((∑ η ∈ M α, A_sub v σ η * T_v v η τ) + 2 * ((k : ℝ) - 3) * A_sub v σ τ) * ofH x τ := by
        intro σ hσ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        have := hpt σ hσ τ hτ
        have hsum : ∑ v : α, ofH x σ * ((∑ η ∈ M α, A_sub v σ η * T_v v η τ) +
              2 * ((k : ℝ) - 3) * A_sub v σ τ) * ofH x τ =
            ofH x σ * (∑ v : α, (∑ η ∈ M α, A_sub v σ η * T_v v η τ) +
              ∑ v : α, 2 * ((k : ℝ) - 3) * A_sub v σ τ) * ofH x τ := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        rw [hsum, ← this]; ring
      rw [Finset.sum_congr rfl h1]
      trans (∑ σ ∈ M α, ∑ v : α, ∑ τ ∈ M α,
          ofH x σ * ((∑ η ∈ M α, A_sub v σ η * T_v v η τ) + 2 * ((k : ℝ) - 3) * A_sub v σ τ) * ofH x τ)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsplit_v :
        ∑ σ ∈ M α, ∑ τ ∈ M α,
          ofH x σ * ((∑ η ∈ M α, A_sub v σ η * T_v v η τ) + 2 * ((k : ℝ) - 3) * A_sub v σ τ) * ofH x τ =
        ∑ η ∈ M α, (∑ σ ∈ M α, A_sub v η σ * ofH x σ) * (∑ τ ∈ M α, T_v v η τ * ofH x τ) +
        ∑ η ∈ M α, (∑ σ ∈ M α, A_sub v η σ * ofH x σ) * (2 * ((k : ℝ) - 3) * ofH x η) := by
      have hsep : ∀ σ ∈ M α, ∀ τ ∈ M α,
          ofH x σ * ((∑ η ∈ M α, A_sub v σ η * T_v v η τ) + 2 * ((k : ℝ) - 3) * A_sub v σ τ) * ofH x τ =
          (∑ η ∈ M α, (A_sub v η σ * ofH x σ) * (T_v v η τ * ofH x τ)) +
          (A_sub v τ σ * ofH x σ) * (2 * ((k : ℝ) - 3) * ofH x τ) := by
        intro σ _ τ _
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, A_sub_symm v σ τ]
        congr 1
        · exact Finset.sum_congr rfl fun η _ => by rw [A_sub_symm v σ η]; ring
        · ring
      rw [Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun τ hτ => hsep σ hσ τ hτ]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · trans (∑ σ ∈ M α, ∑ η ∈ M α, ∑ τ ∈ M α, (A_sub v η σ * ofH x σ) * (T_v v η τ * ofH x τ))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [Finset.sum_mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => (Finset.sum_mul ..).symm
    rw [hsplit_v, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun η _ => by ring
  -- 2. Cauchy-Schwarz over (v, σ) ∈ univ ×ˢ M α
  have hcs :
      (2 * (k : ℝ) * inner ℝ x (opH (W_ker k) x)) ^ 2 ≤
      (∑ v : α, normSqM (applyK (A_sub v) (ofH x))) *
      (∑ v : α, normSqM (fun σ => applyK (T_v v) (ofH x) σ + 2 * ((k : ℝ) - 3) * ofH x σ)) := by
    rw [hW_id]
    exact sum_sum_mul_sq_le Finset.univ (M α)
      (fun v σ => applyK (A_sub v) (ofH x) σ)
      (fun v σ => applyK (T_v v) (ofH x) σ + 2 * ((k : ℝ) - 3) * ofH x σ)
  -- 3. Bound first factor via inductive_bounds at k - 1
  have hfac1 : ∑ v : α, normSqM (applyK (A_sub v) (ofH x)) ≤
      2 * (k : ℝ) * (B1_bound (k - 1)) ^ 2 * ‖x‖ ^ 2 := by
    have hv : ∀ v : α, normSqM (applyK (A_sub v) (ofH x)) ≤ (B1_bound (k - 1)) ^ 2 * ‖x‖ ^ 2 :=
      fun v => normSqM_applyK_A_sub_le v x (B1_bound (k - 1)) fun b _ hvb => by
        have hcard' : Fintype.card (Sub2 α v b) = 2 * (k - 1) := card_sub2 (by omega) hvb
        exact (inductive_bounds (k - 1) (by omega) (Sub2 α v b) hcard' _
          (resVec_mem_S_le1_perp hx hvb)).2.2
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv v
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_mul,
      Nat.cast_ofNat] at hs
    linarith
  -- 4. Expand and bound second factor using fiber bounds for Q_ker and T_sum on x ∈ (S_le2)ᗮ
  have hfac2_eq :
      ∑ v : α, normSqM (fun σ => applyK (T_v v) (ofH x) σ + 2 * ((k : ℝ) - 3) * ofH x σ) =
      inner ℝ x (opH Q_ker x) + 4 * ((k : ℝ) - 3) * inner ℝ x (opH T_sum x) +
        8 * (k : ℝ) * ((k : ℝ) - 3) ^ 2 * ‖x‖ ^ 2 := by
    have hexp : ∀ v : α,
        normSqM (fun σ => applyK (T_v v) (ofH x) σ + 2 * ((k : ℝ) - 3) * ofH x σ) =
        normSqM (applyK (T_v v) (ofH x)) +
          4 * ((k : ℝ) - 3) * quadM (T_v v) (ofH x) +
          4 * ((k : ℝ) - 3) ^ 2 * normSqM (ofH x) := by
      intro v
      rw [quadM_eq_innerM_applyK]
      unfold normSqM innerM
      have hpt : ∀ σ ∈ M α,
          (applyK (T_v v) (ofH x) σ + 2 * ((k : ℝ) - 3) * ofH x σ) ^ 2 =
          (applyK (T_v v) (ofH x) σ) ^ 2 +
            4 * ((k : ℝ) - 3) * (ofH x σ * applyK (T_v v) (ofH x) σ) +
            4 * ((k : ℝ) - 3) ^ 2 * (ofH x σ) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun v _ => hexp v, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← quadM_Q_ker_eq_sum_normSqM, ← inner_opH_eq_quadM, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← normSq_eq_normSqM]
    have hTsplit : ∑ v : α, quadM (T_v v) (ofH x) = inner ℝ x (opH T_sum x) := by
      rw [inner_opH_eq_quadM]
      unfold quadM T_sum
      have h1 : ∀ σ τ, ofH x σ * (∑ v : α, T_v v σ τ) * ofH x τ =
          ∑ v : α, ofH x σ * T_v v σ τ * ofH x τ :=
        fun σ τ => by rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [h1]
      symm
      trans (∑ σ ∈ M α, ∑ v : α, ∑ τ ∈ M α, ofH x σ * T_v v σ τ * ofH x τ)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hTsplit]; push_cast; ring
  have hQ_le : inner ℝ x (opH Q_ker x) ≤ 2 * (k : ℝ) * q2_bound k * ‖x‖ ^ 2 :=
    Q_ker_S_le2_perp_of_sub (by omega) hcard fun a b _ hab =>
      (inductive_bounds (k - 1) (by omega) (Sub2 α a b) (card_sub2 (by omega) hab) _
        (resVec_mem_S_le1_perp hx hab)).2.1
  have hT_le : inner ℝ x (opH T_sum x) ≤ 4 * t2_bound k * ‖x‖ ^ 2 :=
    T_sum_S_le2_perp_of_sub (by omega) hcard fun a b _ hab =>
      (inductive_bounds (k - 1) (by omega) (Sub2 α a b) (card_sub2 (by omega) hab) _
        (resVec_mem_S_le1_perp hx hab)).1
  have hfac2 :
      ∑ v : α, normSqM (fun σ => applyK (T_v v) (ofH x) σ + 2 * ((k : ℝ) - 3) * ofH x σ) ≤
      2 * (k : ℝ) * (q2_bound k + (8 * ((k : ℝ) - 3) / (k : ℝ)) * t2_bound k +
        4 * ((k : ℝ) - 3) ^ 2) * ‖x‖ ^ 2 := by
    rw [hfac2_eq]
    have hcoeff : 0 ≤ 4 * ((k : ℝ) - 3) := by linarith
    have heq : 2 * (k : ℝ) * (q2_bound k + (8 * ((k : ℝ) - 3) / (k : ℝ)) * t2_bound k +
          4 * ((k : ℝ) - 3) ^ 2) * ‖x‖ ^ 2 =
        2 * (k : ℝ) * q2_bound k * ‖x‖ ^ 2 +
          4 * ((k : ℝ) - 3) * (4 * t2_bound k * ‖x‖ ^ 2) +
          8 * (k : ℝ) * ((k : ℝ) - 3) ^ 2 * ‖x‖ ^ 2 := by
      field_simp [hk0]; ring
    rw [heq]
    nlinarith
  -- 5. Conclude -lam * ‖x‖² ≤ ⟨x, W_ker x⟩
  set lam : ℝ := (3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ)
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    exact mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
  have hkey := W_ker_key_ineq hk
  have hfac2_nn : 0 ≤ ∑ v : α, normSqM (fun σ => applyK (T_v v) (ofH x) σ + 2 * ((k : ℝ) - 3) * ofH x σ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : (inner ℝ x (opH (W_ker k) x)) ^ 2 ≤ (lam * ‖x‖ ^ 2) ^ 2 := by
    have hprod := le_trans hcs (mul_le_mul hfac1 hfac2 hfac2_nn (by positivity))
    have h2k_sq : (0 : ℝ) < (2 * (k : ℝ)) ^ 2 := by positivity
    have hcancel : (inner ℝ x (opH (W_ker k) x)) ^ 2 ≤
        (B1_bound (k - 1)) ^ 2 *
          (q2_bound k + (8 * ((k : ℝ) - 3) / (k : ℝ)) * t2_bound k + 4 * ((k : ℝ) - 3) ^ 2) *
          (‖x‖ ^ 2) ^ 2 := by
      have : (2 * (k : ℝ)) ^ 2 * (inner ℝ x (opH (W_ker k) x)) ^ 2 ≤
          (2 * (k : ℝ)) ^ 2 * ((B1_bound (k - 1)) ^ 2 *
            (q2_bound k + (8 * ((k : ℝ) - 3) / (k : ℝ)) * t2_bound k + 4 * ((k : ℝ) - 3) ^ 2) *
            (‖x‖ ^ 2) ^ 2) := by
        linarith
      nlinarith
    have hstep2 : (B1_bound (k - 1)) ^ 2 *
        (q2_bound k + (8 * ((k : ℝ) - 3) / (k : ℝ)) * t2_bound k + 4 * ((k : ℝ) - 3) ^ 2) *
        (‖x‖ ^ 2) ^ 2 ≤ (lam * ‖x‖ ^ 2) ^ 2 := by
      have : (lam * ‖x‖ ^ 2) ^ 2 = lam ^ 2 * (‖x‖ ^ 2) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hkey (sq_nonneg _)
    exact le_trans hcancel hstep2
  have hlamx_nn : 0 ≤ lam * ‖x‖ ^ 2 := mul_nonneg (le_of_lt hlam_pos) (sq_nonneg _)
  nlinarith

/-- Full zero-sum quadratic lower bound for `W_ker k` (`k ≥ 7`). -/
lemma quadM_W_ker_S_0_perp {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 7 ≤ k) (hcard : Fintype.card α = 2 * k) {x : HSpace α} (hx : x ∈ (S_0 α)ᗮ) :
    -((3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ)) * ‖x‖ ^ 2 ≤
      inner ℝ x (opH (W_ker k) x) := by
  set lam : ℝ := (3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ)
  obtain ⟨x1, hx1, xrest, hxrest, hxeq1, h1rest⟩ := exists_decomp_S_0_perp (by omega) hcard hx
  obtain ⟨xm, hxm, xp, hxp, xperp, hxperp, hxeq2, hmp, hm_p, hp_p⟩ :=
    exists_decomp_S_le1_perp (by omega) hcard hxrest
  have ⟨hW1, hW2, hWm, hWp⟩ := opH_W_ker_deg2 (by omega) hcard
  have hWS1 : opH (W_ker k) x1 = (-lam) • x1 := opH_W_ker_S1 (by omega) hcard hx1
  have hnorm1 : ‖x‖ ^ 2 = ‖x1‖ ^ 2 + ‖xrest‖ ^ 2 := by
    rw [hxeq1, normSq_add2_orth h1rest]
  have hnorm2 : ‖xrest‖ ^ 2 = ‖xm‖ ^ 2 + ‖xp‖ ^ 2 + ‖xperp‖ ^ 2 := by
    rw [hxeq2, normSq_add3_orth hmp hm_p hp_p]
  have hquad1 : inner ℝ x (opH (W_ker k) x) =
      (-lam) * ‖x1‖ ^ 2 + inner ℝ xrest (opH (W_ker k) xrest) := by
    rw [hxeq1]
    exact inner_opH_add2_orth hx1 hxrest hWS1 (hW1 xrest hxrest)
  have hquad2 : inner ℝ xrest (opH (W_ker k) xrest) =
      (-lam) * ‖xm‖ ^ 2 +
      ((6 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 6) : ℝ)) * ‖xp‖ ^ 2 +
      inner ℝ xperp (opH (W_ker k) xperp) := by
    rw [hxeq2]
    exact inner_opH_add3_orth (by omega) hcard hxm hxp hxperp hmp (hWm xm hxm) (hWp xp hxp)
      (hW2 xperp hxperp)
  have hperp_ge : -lam * ‖xperp‖ ^ 2 ≤ inner ℝ xperp (opH (W_ker k) xperp) :=
    quadM_W_ker_S_le2_perp hk hcard hxperp
  have hlam_nn : 0 ≤ lam := by
    dsimp only [lam]; positivity
  have hp_pos : 0 ≤ (6 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 6) : ℝ) := by positivity
  rw [hquad1, hquad2, hnorm1, hnorm2]
  nlinarith [sq_nonneg ‖xp‖]

end Arxiv211002175H2

open scoped BigOperators Classical
open OMA.S_arxiv_2110_02175 Arxiv211002175H2

theorem OMA.solution : OMA.R_arxiv_2110_02175_R1_H3_R1.H2 := by
  intro k hk
  refine ⟨W_ker k,
    4 * ((k : ℝ) - 2) * (Nat.doubleFactorial (2 * k - 4) : ℝ),
    (3 / (k : ℝ)) * (Nat.doubleFactorial (2 * k - 4) : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hkr : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdf : (0 : ℝ) ≤ (Nat.doubleFactorial (2 * k - 4) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hkr : (0 : ℝ) < (k : ℝ) := by positivity
    have hdf : (0 : ℝ) < (Nat.doubleFactorial (2 * k - 4) : ℝ) :=
      Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    positivity
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, h2]
    refine le_of_eq ?_
    field_simp [hk0]
    ring
  · intro σ _ τ _
    exact W_ker_symm k σ τ
  · intro σ hσ τ hτ hint
    have hσM : σ ∈ M (Fin (2 * k)) :=
      mem_M_iff.mpr (by simpa only [IsPM, IsPerfectMatching] using (Finset.mem_filter.mp hσ).2)
    have hτM : τ ∈ M (Fin (2 * k)) :=
      mem_M_iff.mpr (by simpa only [IsPM, IsPerfectMatching] using (Finset.mem_filter.mp hτ).2)
    exact W_ker_eq_zero_of_setwise (by omega) hσM hτM hint
  · intro σ hσ
    have hσM : σ ∈ M (Fin (2 * k)) :=
      mem_M_iff.mpr (by simpa only [IsPM, IsPerfectMatching] using (Finset.mem_filter.mp hσ).2)
    have hset : Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ) =
        M (Fin (2 * k)) := by
      ext π; rw [mem_M_iff, Finset.mem_filter]; simp [IsPM, IsPerfectMatching]
    rw [hset]
    exact sum_W_ker (by omega) (Fintype.card_fin (2 * k)) hσM
  · intro u hu
    have hset : Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ) =
        M (Fin (2 * k)) := by
      ext π; rw [mem_M_iff, Finset.mem_filter]; simp [IsPM, IsPerfectMatching]
    rw [hset] at hu ⊢
    let x : Arxiv211002175H2.HSpace (Fin (2 * k)) := toH u
    have hx0 : x ∈ (S_0 (Fin (2 * k)))ᗮ := by
      rw [mem_S_0_perp_iff]
      have hc : ∑ σ ∈ M (Fin (2 * k)), ofH x σ = ∑ σ ∈ M (Fin (2 * k)), u σ :=
        Finset.sum_congr rfl fun σ hσ => ofH_toH u hσ
      rw [hc, hu]
    have hbound := quadM_W_ker_S_0_perp hk (Fintype.card_fin (2 * k)) hx0
    rw [normSq_eq_normSqM, inner_opH_eq_quadM] at hbound
    have hn : normSqM (ofH x) = ∑ σ ∈ M (Fin (2 * k)), (u σ) ^ 2 :=
      Finset.sum_congr rfl fun σ hσ => by rw [ofH_toH u hσ]
    have hq : quadM (W_ker k) (ofH x) =
        ∑ σ ∈ M (Fin (2 * k)), ∑ τ ∈ M (Fin (2 * k)), u σ * W_ker k σ τ * u τ :=
      Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun τ hτ => by
        rw [ofH_toH u hσ, ofH_toH u hτ]
    rwa [hn, hq] at hbound
