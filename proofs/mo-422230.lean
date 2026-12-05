import OMAStatements.S_mo_422230
import Mathlib

namespace OMA.Fit

theorem fit {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    [IsArtinian R M] (hind : ∀ S T : Submodule R M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (h : Module.End R M) : IsNilpotent h ∨ Function.Injective h := by
  rcases hind _ _ (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow h) with hk | hr
  · right
    rw [← LinearMap.ker_eq_bot]
    have h1 : LinearMap.ker (h ^ 1) ≤ ⨆ n, LinearMap.ker (h ^ n) :=
      le_iSup (fun n => LinearMap.ker (h ^ n)) 1
    rw [pow_one, hk] at h1
    exact le_bot_iff.1 h1
  · left
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 h.eventually_iInf_range_pow_eq
    have h1 := hn n le_rfl
    rw [hr] at h1
    exact ⟨n, LinearMap.range_eq_bot.1 h1.symm⟩

end OMA.Fit

open OMA.Fit OMA.S_mo_422230 in
theorem OMA.solution : type_of% @OMA.S_mo_422230.main := by
  intro K A M _ _ _ _ _ _ _ _ _ _ _ hind r s radicalBasis socleBasis
  have hN : IsNoetherian Aᵐᵒᵖ M := isNoetherian_of_tower K inferInstance
  have hA : IsArtinian Aᵐᵒᵖ M := isArtinian_of_tower K inferInstance
  have hfit := fun h : Module.End Aᵐᵒᵖ M => fit hind h
  have hninj : ∀ f : Module.End Aᵐᵒᵖ M, IsNilpotent f → ¬ Function.Injective f := by
    rintro f ⟨n, hn⟩ hinj
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have h1 : Function.Injective (f ^ n) := by
      rw [Module.End.coe_pow]
      exact hinj.iterate n
    apply hx
    apply h1
    rw [hn]
    simp
  constructor
  · intro H i j
    have hmem : (radicalBasis i : Module.End Aᵐᵒᵖ M) ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) :=
      (radicalBasis i).2
    have hnil : IsNilpotent (radicalBasis i : Module.End Aᵐᵒᵖ M) := by
      rcases hfit (radicalBasis i : Module.End Aᵐᵒᵖ M) with h | h
      · exact h
      · exfalso
        have hbij := IsArtinian.bijective_of_injective_endomorphism _ h
        have hone : ((LinearEquiv.ofBijective (radicalBasis i : Module.End Aᵐᵒᵖ M) hbij).symm :
            M →ₗ[Aᵐᵒᵖ] M) * (radicalBasis i : Module.End Aᵐᵒᵖ M) = 1 := by
          ext x
          simp
        have h1 : (1 : Module.End Aᵐᵒᵖ M) ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) := by
          rw [← hone]
          exact Ideal.mul_mem_left _ _ hmem
        exact (Ring.jacobson_lt_top (R := Module.End Aᵐᵒᵖ M)).ne ((Ideal.eq_top_iff_one _).2 h1)
    exact LinearMap.mem_ker.1 (H _ hnil (socleBasis j).2)
  · intro H f hf
    have hfJ : f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) := by
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
      intro y
      have hnil : IsNilpotent (y * f) := by
        rcases hfit (y * f) with h | h
        · exact h
        · have h' : Function.Injective ((y : M → M) ∘ (f : M → M)) := h
          exact absurd h'.of_comp (hninj f hf)
      obtain ⟨u, hu⟩ := hnil.isUnit_add_one
      refine ⟨↑u⁻¹, ?_⟩
      have e1 : (↑u⁻¹ : Module.End Aᵐᵒᵖ M) * y * f + ↑u⁻¹ - 1 = ↑u⁻¹ * ↑u - 1 := by
        rw [hu, mul_add, mul_one, mul_assoc]
      rw [e1, Units.inv_mul, sub_self]
      exact Submodule.zero_mem _
    have hJ : ∀ g ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M), ∀ j, g (socleBasis j : M) = 0 := by
      intro g hg j
      let Φ : ((Ring.jacobson (Module.End Aᵐᵒᵖ M)).restrictScalars K) →ₗ[K] M :=
        { toFun := fun g => (g : Module.End Aᵐᵒᵖ M) (socleBasis j : M)
          map_add' := fun a b => rfl
          map_smul' := fun c a => rfl }
      have hΦ : Φ = 0 := radicalBasis.ext (fun i => by
        show (radicalBasis i : Module.End Aᵐᵒᵖ M) (socleBasis j : M) = 0
        exact H i j)
      exact LinearMap.congr_fun hΦ ⟨g, hg⟩
    intro x hx
    rw [LinearMap.mem_ker]
    let Ψ : ((moduleSocle Aᵐᵒᵖ M).restrictScalars K) →ₗ[K] M :=
      { toFun := fun x => f (x : M)
        map_add' := fun a b => by simp
        map_smul' := fun c a => f.map_smul_of_tower c (a : M) }
    have hΨ : Ψ = 0 := socleBasis.ext (fun j => by
      show f (socleBasis j : M) = 0
      exact hJ f hfJ j)
    exact LinearMap.congr_fun hΨ ⟨x, hx⟩
