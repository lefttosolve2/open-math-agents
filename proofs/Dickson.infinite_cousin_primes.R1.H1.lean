import OMAReductions.R_Dickson_infinite_cousin_primes_R1
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R1.H1 := by
  intro h
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨k, hka, hk1, hp1, hp5⟩ := h a
  refine ⟨6 * k + 1, ?_, ?_⟩
  · constructor
    · exact hp1.prime
    · have hEq : 6 * k + 1 + 4 = 6 * k + 5 := by omega
      rw [hEq]
      exact hp5.prime
  · omega
