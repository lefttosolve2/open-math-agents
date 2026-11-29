import OMAStatements.S_mo_417447

/-!
The infinite dihedral group `DihedralGroup 0` with the doubling endomorphism
`r i ↦ r (2i)`, `sr i ↦ sr (2i)`: it is injective with image of index `2`, while every element of
the abelianization has order dividing `2`, so the rank of the abelianization is `0`.
-/

namespace OMA.P_mo_417447

open OMA.S_mo_417447

open DihedralGroup

abbrev D := DihedralGroup 0

def dbl : D →* D where
  toFun g := match g with
    | r i => r (2 * i)
    | sr i => sr (2 * i)
  map_one' := by
    show r (2 * 0) = r 0
    simp
  map_mul' a b := by
    cases a <;> cases b <;> simp [mul_add, mul_sub]

theorem dbl_inj : Function.Injective dbl := by
  intro a b h
  cases a <;> cases b <;> simp [dbl] at h ⊢ <;> exact h

theorem mem_range (g : D) : g ∈ dbl.range ↔ match g with
    | r i => Even i
    | sr i => Even i := by
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | r i => exact even_two_mul i
    | sr i => exact even_two_mul i
  · cases g with
    | r i =>
      rintro ⟨k, hk⟩
      exact ⟨r k, by show r (2 * k) = r i; rw [hk, two_mul]⟩
    | sr i =>
      rintro ⟨k, hk⟩
      exact ⟨sr k, by show sr (2 * k) = sr i; rw [hk, two_mul]⟩

theorem even_succ (i : ZMod 0) : Even (i + 1) ↔ ¬ Even i := by
  have e : ∀ j : ℤ, Even (j + 1) ↔ ¬ Even j := fun j => Int.even_add_one
  exact e i

theorem index_two : dbl.range.index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨r 1, fun b => ?_⟩
  cases b with
  | r i =>
    rw [r_mul_r, mem_range, mem_range]
    show Xor (Even (i + 1)) (Even i)
    rw [even_succ]
    by_cases h : Even i <;> simp [h, Xor]
  | sr i =>
    rw [sr_mul_r, mem_range, mem_range]
    show Xor (Even (i + 1)) (Even i)
    rw [even_succ]
    by_cases h : Even i <;> simp [h, Xor]

theorem fg : Group.FG D := by
  rw [Group.fg_iff]
  refine ⟨{r 1, sr 0}, ?_, by simp⟩
  rw [eq_top_iff]
  intro g _
  have h1 : ∀ i : ZMod 0, r i ∈ Subgroup.closure ({r 1, sr 0} : Set D) := by
    intro i
    have : r i = r 1 ^ (show ℤ from i) := by rw [r_one_zpow]; rfl
    rw [this]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _
  cases g with
  | r i => exact h1 i
  | sr i =>
    have : sr i = sr 0 * r i := by rw [sr_mul_r, zero_add]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (h1 i)

theorem sq_one (x : Abelianization D) : x * x = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    cases g with
    | r i =>
      have hc : sr 0 * r i * sr 0 = r (-i) := by simp
      have : Abelianization.of (r i) = Abelianization.of (r (-i)) := by
        rw [← hc, map_mul, map_mul, mul_comm (Abelianization.of (sr 0)), mul_assoc, ← map_mul,
          sr_mul_sr, sub_self, ← DihedralGroup.one_def, map_one, mul_one]
      show Abelianization.of (r i) * Abelianization.of (r i) = 1
      conv_lhs => arg 1; rw [this]
      rw [← map_mul, r_mul_r, neg_add_cancel]
      exact map_one _
    | sr i =>
      show Abelianization.of (sr i) * Abelianization.of (sr i) = 1
      rw [← map_mul, sr_mul_sr, sub_self]
      exact map_one _

theorem b1_zero : b₁ D = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro x
  refine ⟨2, by norm_num, ?_⟩
  rw [two_smul]
  exact sq_one (Additive.toMul x)

theorem key : ¬ ∀ (G : Type) [Group G], Group.FG G →
    (∃ i : G →* G, Function.Injective i ∧ i.range.index ≠ 0 ∧ 1 < i.range.index) →
    0 < b₁ G := by
  intro h
  have := h D fg ⟨dbl, dbl_inj, by rw [index_two]; norm_num, by rw [index_two]; norm_num⟩
  rw [b1_zero] at this
  exact lt_irrefl 0 this

end OMA.P_mo_417447

theorem OMA.solution : type_of% @OMA.S_mo_417447.main := OMA.P_mo_417447.key
