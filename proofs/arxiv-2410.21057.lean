import OMAStatements.S_arxiv_2410_21057
import Mathlib

namespace OMA.S_arxiv_2410_21057



theorem X_main : ∀ {P N : Type*} [AddCommGroup P] [Module ℂ P] [Module ℝ P]
    [AddCommGroup N] [Module ℂ N] [Module ℝ N]
    [IsScalarTower ℝ ℂ P] [IsScalarTower ℝ ℂ N]
    (γPlus : P →ₛₗ[starRingEnd ℂ] N) (γMinus : N →ₛₗ[starRingEnd ℂ] P),
    (∀ x, γMinus (γPlus x) = -x) → (∀ y, γPlus (γMinus y) = -y) →
    let F := fixedSpace γPlus γMinus
    ((F : Set (P × N)) = {x | x.2 = γPlus x.1}) ∧
    ((F : Set (P × N)) = {x | x.1 = -(γMinus x.2)}) ∧
    ∃ (πPlus : F ≃ₗ[ℝ] P) (πMinus : F ≃ₗ[ℝ] N),
      (∀ x, πPlus x = x.val.1) ∧ (∀ x, πMinus x = x.val.2) := by
  intro P N _ _ _ _ _ _ _ _ γp γm h1 h2
  simp only
  have mem : ∀ x : P × N, x ∈ fixedSpace γp γm ↔ (-(γm x.2) = x.1 ∧ γp x.1 = x.2) := by
    intro x
    simp only [fixedSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.prod_apply,
      LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, sub_eq_zero, Prod.fst_zero,
      Prod.snd_zero, Pi.prod]
    exact Iff.rfl
  have memA : ∀ x : P × N, x ∈ fixedSpace γp γm ↔ x.2 = γp x.1 := by
    intro x; rw [mem]
    constructor
    · rintro ⟨-, h⟩; exact h.symm
    · intro h; refine ⟨?_, h.symm⟩; rw [h, h1, neg_neg]
  have memB : ∀ x : P × N, x ∈ fixedSpace γp γm ↔ x.1 = -(γm x.2) := by
    intro x; rw [mem]
    constructor
    · rintro ⟨h, -⟩; exact h.symm
    · intro h; refine ⟨h.symm, ?_⟩; rw [h, map_neg, h2, neg_neg]
  refine ⟨Set.ext memA, Set.ext memB, ?_⟩
  refine ⟨LinearEquiv.ofBijective ((LinearMap.fst ℝ P N).comp (fixedSpace γp γm).subtype) ⟨?_, ?_⟩,
    LinearEquiv.ofBijective ((LinearMap.snd ℝ P N).comp (fixedSpace γp γm).subtype) ⟨?_, ?_⟩,
    fun x => rfl, fun x => rfl⟩
  · intro x y hxy
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.fst_apply] at hxy
    apply Subtype.ext; apply Prod.ext hxy
    rw [(memA _).mp x.2, (memA _).mp y.2, hxy]
  · intro p
    exact ⟨⟨(p, γp p), (memA _).mpr rfl⟩, rfl⟩
  · intro x y hxy
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply] at hxy
    apply Subtype.ext; refine Prod.ext ?_ hxy
    rw [(memB _).mp x.2, (memB _).mp y.2, hxy]
  · intro n
    exact ⟨⟨(-(γm n), n), (memB _).mpr rfl⟩, rfl⟩

end OMA.S_arxiv_2410_21057

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057.main := OMA.S_arxiv_2410_21057.X_main
