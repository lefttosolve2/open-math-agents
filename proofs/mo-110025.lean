import OMAStatements.S_mo_110025

-- Shorter proof: @Masselorc.
-- The negative-identity construction and unit sequence are from @ivillar's accepted proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-110025.lean
open Filter Topology

def e0 : ZeroAtInftyContinuousMap ℕ ℝ where
  toFun := fun n => if n = 0 then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [Nat.pos_iff_ne_zero.mp hn]

theorem OMA.solution : type_of% @OMA.S_mo_110025.main := by
  refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
  rintro ⟨σ, h⟩
  have h1 := h e0 (σ.symm 0)
  rw [Equiv.apply_symm_apply] at h1
  change -(if σ.symm 0 = 0 then (1 : ℝ) else 0) = 1 at h1
  split_ifs at h1 <;> norm_num at h1
