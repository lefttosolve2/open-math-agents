import OMAStatements.S_arxiv_2410_21057
import Mathlib

open OMA.S_arxiv_2410_21057 in
theorem OMA.mem_fixed {P N : Type*} [AddCommGroup P] [Module ℂ P] [Module ℝ P]
    [AddCommGroup N] [Module ℂ N] [Module ℝ N]
    [IsScalarTower ℝ ℂ P] [IsScalarTower ℝ ℂ N]
    (γPlus : P →ₛₗ[starRingEnd ℂ] N) (γMinus : N →ₛₗ[starRingEnd ℂ] P) (p : P × N) :
    p ∈ fixedSpace γPlus γMinus ↔ (-(γMinus p.2) = p.1 ∧ γPlus p.1 = p.2) := by
  unfold fixedSpace
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Prod.ext_iff]
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057.main := by
  intro P N _ _ _ _ _ _ _ _ γPlus γMinus h1 h2
  intro F
  have hF : ∀ p, p ∈ F ↔ (-(γMinus p.2) = p.1 ∧ γPlus p.1 = p.2) :=
    OMA.mem_fixed γPlus γMinus
  have hA : (F : Set (P × N)) = {x | x.2 = γPlus x.1} := by
    ext p
    simp only [SetLike.mem_coe, Set.mem_setOf_eq, hF]
    constructor
    · rintro ⟨_, h⟩; exact h.symm
    · intro h; refine ⟨?_, h.symm⟩; rw [h, h1, neg_neg]
  have hB : (F : Set (P × N)) = {x | x.1 = -(γMinus x.2)} := by
    ext p
    simp only [SetLike.mem_coe, Set.mem_setOf_eq, hF]
    constructor
    · rintro ⟨h, _⟩; exact h.symm
    · intro h; refine ⟨h.symm, ?_⟩; rw [h, map_neg, h2, neg_neg]
  have memA : ∀ x : P, ((x, γPlus x) : P × N) ∈ F := by
    intro x
    have : ((x, γPlus x) : P × N) ∈ (F : Set (P × N)) := by rw [hA]; rfl
    exact this
  have memB : ∀ y : N, ((-(γMinus y), y) : P × N) ∈ F := by
    intro y
    have : ((-(γMinus y), y) : P × N) ∈ (F : Set (P × N)) := by rw [hB]; rfl
    exact this
  refine ⟨hA, hB, ?_⟩
  let ePlus : F ≃ₗ[ℝ] P :=
    { toFun := fun x => x.val.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨(x, γPlus x), memA x⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        have := ((hF _).1 hab).2
        apply Subtype.ext
        simp only at this ⊢
        rw [this]
      right_inv := fun _ => rfl }
  let eMinus : F ≃ₗ[ℝ] N :=
    { toFun := fun x => x.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(-(γMinus y), y), memB y⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, hab⟩
        have := ((hF _).1 hab).1
        apply Subtype.ext
        simp only at this ⊢
        rw [this]
      right_inv := fun _ => rfl }
  exact ⟨ePlus, eMinus, fun _ => rfl, fun _ => rfl⟩
