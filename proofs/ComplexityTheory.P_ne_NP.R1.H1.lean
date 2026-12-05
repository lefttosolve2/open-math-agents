import OMAReductions.R_ComplexityTheory_P_ne_NP_R1
-- Step ComplexityTheory.P_ne_NP.R1.H1: hypothesis H1 of reduction ComplexityTheory.P_ne_NP.R1
-- Credit: @ehsanmok
-- Unfolding NP: with the polynomial p = X ^ d + d, the given verifier R puts L in NP (an accepted
-- witness has length exactly |x| ^ d + d, so the length bound and the exact length agree). Since L is
-- not polynomial-time, L is not in P, so P ≠ NP.

open ComplexityTheory

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hL, hnot⟩ hPNP
  have hNP : L ∈ NP := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · intro h
      obtain ⟨w, hw, hr⟩ := (hL x).mp h
      exact ⟨w, hw.le, hr⟩
    · rintro ⟨w, -, hr⟩
      exact (hL x).mpr ⟨w, hlen x w hr, hr⟩
  rw [← hPNP] at hNP
  exact hnot hNP
