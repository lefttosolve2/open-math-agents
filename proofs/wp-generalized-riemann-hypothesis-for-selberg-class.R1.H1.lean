import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1
import Mathlib

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class in
theorem OMA.solution : OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1.H1 := by
  intro hyp a F hF s h0 h1 hzero
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hF' := hF
    obtain ⟨_, _, _, ⟨k, Q, lam, mu, ω, hQ, hlam, hmu, hω, hfe⟩, _, _⟩ := hF'
    dsimp only at hfe
    have hre : (1 - starRingEnd ℂ s).re = 1 - s.re := by simp
    have hs : 1 - starRingEnd ℂ (1 - starRingEnd ℂ s) = s := by simp
    have h := hfe (1 - starRingEnd ℂ s) (by rw [hre]; linarith) (by rw [hre]; linarith)
    rw [hs, hzero, mul_zero, map_zero, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have := (Complex.cpow_eq_zero_iff _ _).mp h
        have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
        exact hQ' this.1
      · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
        apply Complex.Gamma_ne_zero_of_re_pos _ hi
        have hl := hlam i
        have hm := hmu i
        have hpos : 0 < (1 - starRingEnd ℂ s).re := by rw [hre]; linarith
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        positivity
    · exact hyp a F hF (1 - starRingEnd ℂ s) (by rw [hre]; linarith) (by rw [hre]; linarith) h
  · exact hyp a F hF s hgt h1 hzero
