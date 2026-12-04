import OMAStatements.S_arxiv_2402_04468
import Mathlib

open OMA.S_arxiv_2402_04468

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_04468.main := by
  intro k V _ _ _ Q Δ H hQQ hanti hΔΔ
  have hmaps : ∀ v ∈ LinearMap.ker Q, Δ v ∈ LinearMap.ker Q := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := hanti v
    rw [hv, map_zero, add_zero] at this
    exact this
  let Δ' : LinearMap.ker Q →ₗ[k] LinearMap.ker Q := Δ.restrict hmaps
  have hb : boundaries Q ≤ (boundaries Q).comap Δ' := by
    intro v hv
    simp only [boundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hv ⊢
    obtain ⟨w, hw⟩ := hv
    refine ⟨-(Δ w), ?_⟩
    simp only [Δ', LinearMap.restrict_apply, map_neg]
    have := hanti w
    rw [hw] at this
    rw [eq_neg_of_add_eq_zero_left this, neg_neg]
  refine ⟨(boundaries Q).mapQ (boundaries Q) Δ' hb, ?_, ?_⟩
  · intro v w hvw
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    ext
    simp [Δ', hvw]
  · apply Submodule.linearMap_qext
    ext v
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.zero_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [boundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨H v, ?_⟩
    simp only [Δ', LinearMap.restrict_apply]
    rw [hΔΔ, v.2, map_zero, add_zero]
