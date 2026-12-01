import OMAReductions.R_wpc_smale_6_central_configurations_R1

-- Step wpc-smale-6-central-configurations.R1.H1: hypothesis H1 of reduction wpc-smale-6-central-configurations.R1
-- Credit: @cee4rd
-- H1 := ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → n ≤ 2 →     ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →       ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

-- At most two bodies: a collision-free configuration is an affine image of i |-> i.

open OMA.S_wpc_smale_6_central_configurations in
theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1.H1 := by
  intro n m _ hn
  refine ⟨{fun i : Fin n => ((i : ℕ) : ℂ)}, ?_⟩
  intro q hq
  refine ⟨_, Finset.mem_singleton_self _, ?_⟩
  rcases n with _ | _ | _ | n
  · exact ⟨1, 0, one_ne_zero, fun i => i.elim0⟩
  · refine ⟨1, q 0, one_ne_zero, fun i => ?_⟩
    fin_cases i
    simp
  · refine ⟨q 1 - q 0, q 0, sub_ne_zero.mpr (hq.1.ne (by decide)), fun i => ?_⟩
    fin_cases i <;> simp
  · omega
