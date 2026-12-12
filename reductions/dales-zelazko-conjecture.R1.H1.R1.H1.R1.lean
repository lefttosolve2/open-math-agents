import OMAReductions.R_dales_zelazko_conjecture_R1_H1_R1
import Mathlib

-- Reduction dales-zelazko-conjecture.R1.H1.R1.H1.R1 of step dales-zelazko-conjecture.R1.H1.R1.H1
-- Credit: @Carson1903
-- Splits the commutative semisimple Dales-Zelazko theorem (Ferreira-Tomassini 1978 /
-- Dales-Zelazko 2012 Theorem 3.2) into:
--   H1: Existence of a Shilov boundary (minimal closed maximizing subset of the character space)
--       for every nontrivial commutative complex Banach algebra.
--   H2: Ferreira-Tomassini / Gleason isolation on the Shilov boundary when every maximal ideal
--       is algebraically finitely generated.
-- From H1 and H2, compactness of the character space makes the Shilov boundary finite, a finite
-- product shows the Shilov boundary is the entire character space, and Gelfand-Mazur together
-- with semisimplicity yields an injective C-linear Gelfand map into a finite-dimensional space.

namespace OMA.R_dales_zelazko_conjecture_R1_H1_R1_H1_R1

/-- Shilov boundary existence: every nontrivial commutative unital complex Banach algebra admits
a minimal closed subset of its character space on which every Gelfand transform attains its
maximum modulus. -/
def H1 : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A],
    ∃ S : Set (WeakDual.characterSpace ℂ A), IsClosed S ∧
      (∀ a : A, ∃ φ ∈ S, ∀ ψ : WeakDual.characterSpace ℂ A, ‖ψ a‖ ≤ ‖φ a‖) ∧
      (∀ K : Set (WeakDual.characterSpace ℂ A), IsClosed K → K ⊂ S →
        ∃ a : A, ∀ φ ∈ K, ∃ ψ : WeakDual.characterSpace ℂ A, ‖φ a‖ < ‖ψ a‖)

/-- Ferreira-Tomassini / Gleason isolation on the Shilov boundary: in a nontrivial commutative
semisimple complex Banach algebra in which every maximal ideal is algebraically finitely
generated, every point of a Shilov boundary is isolated in the Shilov boundary. -/
def H2 : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A],
    Ring.jacobson A = ⊥ →
    (∀ M : Ideal A, M.IsMaximal → M.FG) →
    ∀ S : Set (WeakDual.characterSpace ℂ A), IsClosed S →
      (∀ a : A, ∃ φ ∈ S, ∀ ψ : WeakDual.characterSpace ℂ A, ‖ψ a‖ ≤ ‖φ a‖) →
      (∀ K : Set (WeakDual.characterSpace ℂ A), IsClosed K → K ⊂ S →
        ∃ a : A, ∀ φ ∈ K, ∃ ψ : WeakDual.characterSpace ℂ A, ‖φ a‖ < ‖ψ a‖) →
      ∀ φ ∈ S, ∃ U : Set (WeakDual.characterSpace ℂ A), IsOpen U ∧ U ∩ S = {φ}

theorem main : H1 → H2 → OMA.R_dales_zelazko_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 A _ _ _ hjac hfg
  classical
  have exists_vanishing_ne_zero :
      ∀ {φ ψ : WeakDual.characterSpace ℂ A}, φ ≠ ψ → ∃ a : A, φ a = 0 ∧ ψ a ≠ 0 := by
    intro φ ψ hne
    have hfn : (φ : A → ℂ) ≠ (ψ : A → ℂ) := by
      intro h
      apply hne
      exact DFunLike.coe_injective h
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hfn
    refine ⟨b - algebraMap ℂ A (φ b), ?_, ?_⟩
    · have h1' := map_sub (WeakDual.CharacterSpace.toAlgHom φ) b (algebraMap ℂ A (φ b))
      have h2' := AlgHom.commutes (WeakDual.CharacterSpace.toAlgHom φ) (φ b)
      change WeakDual.CharacterSpace.toAlgHom φ (b - algebraMap ℂ A (φ b)) = 0
      rw [h1', h2']
      exact sub_self (φ b)
    · have h1' := map_sub (WeakDual.CharacterSpace.toAlgHom ψ) b (algebraMap ℂ A (φ b))
      have h2' := AlgHom.commutes (WeakDual.CharacterSpace.toAlgHom ψ) (φ b)
      change WeakDual.CharacterSpace.toAlgHom ψ (b - algebraMap ℂ A (φ b)) ≠ 0
      rw [h1', h2']
      exact sub_ne_zero.mpr (Ne.symm hb)
  have mem_of_forall_characterSpace_eq_zero :
      ∀ (M : Ideal A) [M.IsMaximal] {a : A},
        (∀ φ : WeakDual.characterSpace ℂ A, φ a = 0) → a ∈ M := by
    intro M _ a ha
    have : IsClosed (M : Set A) := Ideal.IsMaximal.isClosed
    letI : Field (A ⧸ M) := Ideal.Quotient.field M
    let e : ℂ ≃ₐ[ℂ] (A ⧸ M) := NormedRing.algEquivComplexOfComplete isUnit_iff_ne_zero
    let f : A →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M)
    let φ : WeakDual.characterSpace ℂ A := WeakDual.CharacterSpace.equivAlgHom.symm f
    have hfa : f a = 0 := by
      have h := ha φ
      simpa [φ] using h
    have hmk : Ideal.Quotient.mk M a = 0 := by
      apply e.symm.injective
      simpa [f] using hfa
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  by_cases hnt : Nontrivial A
  · have : Nontrivial A := hnt
    obtain ⟨S, hS_closed, hS_max, hS_min⟩ := h1 A
    have hS_iso := h2 A hjac hfg S hS_closed hS_max hS_min
    have hS_compact : IsCompact S := hS_closed.isCompact
    choose U hU_open hU_inter using fun x : S => hS_iso x.1 x.2
    have hS_cov : S ⊆ ⋃ x : S, U x := fun φ hφ =>
      Set.mem_iUnion.mpr ⟨⟨φ, hφ⟩, by
        have hmem : φ ∈ U ⟨φ, hφ⟩ ∩ S := by
          rw [hU_inter ⟨φ, hφ⟩]
          exact Set.mem_singleton φ
        exact hmem.1⟩
    obtain ⟨t, ht⟩ := hS_compact.elim_finite_subcover U hU_open hS_cov
    have hS_sub : S ⊆ (t.image Subtype.val : Set (WeakDual.characterSpace ℂ A)) := by
      intro φ hφ
      have hφ' := ht hφ
      simp only [Set.mem_iUnion] at hφ'
      obtain ⟨x, hx_t, hx_U⟩ := hφ'
      have hmem : φ ∈ U x ∩ S := ⟨hx_U, hφ⟩
      rw [hU_inter x] at hmem
      have hEq : φ = x.1 := Set.mem_singleton_iff.mp hmem
      rw [hEq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hx_t)
    have hS_fin : S.Finite := (t.image Subtype.val).finite_toSet.subset hS_sub
    have hS_univ : ∀ ψ : WeakDual.characterSpace ℂ A, ψ ∈ S := by
      intro ψ
      by_contra hψ
      let Sf : Finset (WeakDual.characterSpace ℂ A) := hS_fin.toFinset
      let f : WeakDual.characterSpace ℂ A → A := fun φ =>
        if h : φ ≠ ψ then (exists_vanishing_ne_zero h).choose else 1
      let a : A := ∏ φ ∈ Sf, f φ
      have hφ_zero : ∀ φ ∈ S, φ a = 0 := by
        intro φ hφ
        have hφ_mem : φ ∈ Sf := hS_fin.mem_toFinset.mpr hφ
        have hne : φ ≠ ψ := fun h => hψ (h ▸ hφ)
        change WeakDual.CharacterSpace.toAlgHom φ (∏ x ∈ Sf, f x) = 0
        rw [map_prod]
        refine Finset.prod_eq_zero hφ_mem ?_
        have hspec := (exists_vanishing_ne_zero hne).choose_spec.1
        simpa [f, hne] using hspec
      have hψ_ne : ψ a ≠ 0 := by
        change WeakDual.CharacterSpace.toAlgHom ψ (∏ x ∈ Sf, f x) ≠ 0
        rw [map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun φ hφ => ?_
        have hφS : φ ∈ S := hS_fin.mem_toFinset.mp hφ
        have hne : φ ≠ ψ := fun h => hψ (h ▸ hφS)
        have hspec := (exists_vanishing_ne_zero hne).choose_spec.2
        simpa [f, hne] using hspec
      obtain ⟨φ, hφS, hle⟩ := hS_max a
      have hle' := hle ψ
      rw [hφ_zero φ hφS, norm_zero] at hle'
      exact hψ_ne (norm_le_zero_iff.mp hle')
    have : Finite S := hS_fin.to_subtype
    have : Finite (WeakDual.characterSpace ℂ A) :=
      Finite.of_injective (fun ψ => (⟨ψ, hS_univ ψ⟩ : S)) fun _ _ h => congrArg Subtype.val h
    let gelfand : A →ₗ[ℂ] (WeakDual.characterSpace ℂ A → ℂ) :=
      { toFun := fun a φ => φ a
        map_add' := fun a b => by ext φ; exact map_add φ a b
        map_smul' := fun c a => by ext φ; exact map_smul φ c a }
    have h_inj : Function.Injective gelfand := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have hzero : ∀ φ : WeakDual.characterSpace ℂ A, φ a = 0 := fun φ => congrFun ha φ
      have hmem : a ∈ Ring.jacobson A := by
        rw [Ring.jacobson, Module.jacobson]
        refine Submodule.mem_sInf.mpr fun (M : Ideal A) hM => ?_
        have : M.IsMaximal := ⟨hM⟩
        exact mem_of_forall_characterSpace_eq_zero M hzero
      rw [hjac] at hmem
      exact Ideal.mem_bot.mp hmem
    exact Module.Finite.of_injective gelfand h_inj
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    exact Module.Finite.of_finite

end OMA.R_dales_zelazko_conjecture_R1_H1_R1_H1_R1
