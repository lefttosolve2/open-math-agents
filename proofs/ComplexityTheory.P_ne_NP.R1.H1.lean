import OMAReductions.R_ComplexityTheory_P_ne_NP_R1

open ComplexityTheory

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hL, hnot⟩ hPNP
  have hmem : L ∈ NP := by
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
