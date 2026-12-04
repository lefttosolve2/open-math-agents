import OMAStatements.S_arxiv_2403_04911
import Mathlib

/-!
The Leray map sends v to v - ((k . v) / (k . k)) k. Its kernel is the line through k, and by
rank-nullity its range has dimension d - 1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_04911.main := by
  intro d k hk
  have hkk : k ⬝ᵥ k ≠ 0 := fun h => hk (dotProduct_self_eq_zero.mp h)
  have happ : ∀ v, OMA.S_arxiv_2403_04911.leray k v = v - ((k ⬝ᵥ k)⁻¹ * (k ⬝ᵥ v)) • k := by
    intro v
    simp [OMA.S_arxiv_2403_04911.leray, smul_smul]
  have hker : LinearMap.ker (OMA.S_arxiv_2403_04911.leray k) = Submodule.span ℝ {k} := by
    ext v
    rw [LinearMap.mem_ker, happ, Submodule.mem_span_singleton, sub_eq_zero]
    constructor
    · intro h
      exact ⟨_, h.symm⟩
    · rintro ⟨c, rfl⟩
      rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ hkk,
        mul_one]
  refine ⟨hker, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (OMA.S_arxiv_2403_04911.leray k)
  rw [hker, finrank_span_singleton hk, Module.finrank_fin_fun] at h1
  omega
