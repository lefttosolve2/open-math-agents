import OMAReductions.R_oeis_a362629_R1

-- The witness found by the exhaustive search in desk note 2441218.
-- Only membership, primality, size and the upper bound are needed here.
open OMA.S_oeis_a362629

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a362629_R1.H1 := by
  let S : Finset ℕ := {1973, 4013, 5279, 20393, 29303, 32059, 45263, 61643,
    74699, 75167, 81839, 87443, 105533, 113759, 160169}
  refine ⟨S, by decide +kernel, ?_, by decide +kernel⟩
  change (∀ p ∈ S, p.Prime) ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p+q+1).Prime
  simp only [S, Finset.forall_mem_insert]
  norm_num
