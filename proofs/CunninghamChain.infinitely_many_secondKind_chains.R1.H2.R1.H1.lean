import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1
import Mathlib

namespace OMAFaddatCun2

theorem term_eq (m : ℕ) : ∀ i, CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1 := by
  intro i
  induction i with
  | zero => simp [CunninghamChain.secondKindTerm]
  | succ i ih =>
    rw [CunninghamChain.secondKindTerm, ih, pow_succ]
    rw [show 2 * (6 * 2 ^ i * m + 1) = (6 * (2 ^ i * 2) * m + 1) + 1 by ring, Nat.add_sub_cancel]

end OMAFaddatCun2

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  intro hyp k hk
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨m, hm, hprime, hnot⟩ := hyp k hk N
  have hmem : 6 * m + 1 ∈ {p : ℕ | CunninghamChain.IsSecondKindChainOfLength p k} := by
    refine ⟨by omega, fun i hi => ?_, ?_⟩
    · rw [OMAFaddatCun2.term_eq]; exact hprime i hi
    · rw [OMAFaddatCun2.term_eq]; exact hnot
  have := hN hmem
  omega
