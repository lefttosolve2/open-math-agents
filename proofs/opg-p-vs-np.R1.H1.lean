import OMAReductions.R_opg_p_vs_np_R1

-- Step opg-p-vs-np.R1.H1: hypothesis H1 of reduction opg-p-vs-np.R1
-- Credit: @ryanchard
-- Same argument as our proofs/ComplexityTheory.P_ne_NP.R1.H1.lean (credit @ryanchard).

open OMA.S_opg_p_vs_np

theorem OMA.solution : OMA.R_opg_p_vs_np_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hL, hnot⟩ hPNP
  have hmem : L ∈ NPClass := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, ?_⟩
    intro x
    rw [hL x]
    constructor
    · rintro ⟨w, hw, hRw⟩
      exact ⟨w, by simp [hw], hRw⟩
    · rintro ⟨w, _, hRw⟩
      exact ⟨w, hlen x w hRw, hRw⟩
  rw [← hPNP] at hmem
  exact hnot hmem
