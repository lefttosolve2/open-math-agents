import OMAReductions.R_wpc_smale_6_central_configurations_R1

-- Hypothesis H1 of reduction wpc-smale-6-central-configurations.R1: at most two bodies.
-- A collision-free configuration q : Fin n -> Complex with n <= 2 is an affine image
-- q i = a * p i + b of the single configuration p i = (i : Complex):
--   n <= 1: take a = 1, b = q 0 (the condition is vacuous for n = 0);
--   n = 2:  take a = q 1 - q 0 (nonzero, since q is injective) and b = q 0.
-- So the singleton {p} represents every central configuration.

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1.H1 := by
  intro n m _ hn
  refine ⟨{fun i : Fin n => ((i : ℕ) : ℂ)}, ?_⟩
  intro q hq
  refine ⟨fun i : Fin n => ((i : ℕ) : ℂ), Finset.mem_singleton_self _, ?_⟩
  interval_cases n
  · exact ⟨1, 0, one_ne_zero, fun i => i.elim0⟩
  · refine ⟨1, q 0, one_ne_zero, fun i => ?_⟩
    fin_cases i
    simp
  · have hne : q 1 - q 0 ≠ 0 := by
      intro h
      have h' : q 1 = q 0 := sub_eq_zero.mp h
      exact absurd (hq.1 h') (by decide)
    refine ⟨q 1 - q 0, q 0, hne, fun i => ?_⟩
    fin_cases i
    · simp
    · simp
