import OMAStatements.S_arxiv_2403_04911
import Mathlib

open OMA.S_arxiv_2403_04911 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_04911.main := by
  intro d k hk
  have hkk : k ⬝ᵥ k ≠ 0 := by
    intro h; exact hk (dotProduct_self_eq_zero.mp h)
  have happ : ∀ v, leray k v = v - ((k ⬝ᵥ k)⁻¹ * (k ⬝ᵥ v)) • k := by
    intro v
    simp [leray, LinearMap.sub_apply, LinearMap.smulRight_apply, dotProductBilin, smul_smul]
  have hker : LinearMap.ker (leray k) = Submodule.span ℝ {k} := by
    ext v
    rw [LinearMap.mem_ker, happ, Submodule.mem_span_singleton, sub_eq_zero]
    constructor
    · intro h; exact ⟨_, h.symm⟩
    · rintro ⟨c, rfl⟩
      rw [dotProduct_smul, smul_eq_mul]
      congr 1
      field_simp
  refine ⟨hker, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (leray k)
  rw [hker, finrank_span_singleton hk, Module.finrank_fin_fun] at h1
  omega
