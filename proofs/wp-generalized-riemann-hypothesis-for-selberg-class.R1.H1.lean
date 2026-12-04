import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1

/-!
Proves step H1: if no Selberg-class function vanishes in the right half-strip
`1/2 < Re s < 1`, then every zero in the critical strip lies on `Re s = 1/2`.
A zero `s` with `Re s < 1/2` is reflected by the functional equation to `t = 1 - conj s`:
`Φ t = ω * conj (Φ s) = 0`, and since `Q ^ t` and every Gamma factor at `t` are nonzero,
`F t = 0` with `1/2 < Re t < 1`, contradicting the hypothesis.
-/

namespace OMAH1Proof

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class Complex

theorem reflect (a : ℕ → ℂ) (F : ℂ → ℂ) (hF : InSelbergClass a F)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hz : F s = 0) :
    F (1 - starRingEnd ℂ s) = 0 := by
  obtain ⟨-, -, -, ⟨k, Q, lam, mu, ω, hQ, hlam, hmu, -, hfe⟩, -⟩ := hF
  set t : ℂ := 1 - starRingEnd ℂ s with ht
  have htre : t.re = 1 - s.re := by simp [ht]
  have key := hfe t (by rw [htre]; linarith) (by rw [htre]; linarith)
  have hst : 1 - starRingEnd ℂ t = s := by simp [ht]
  simp only [hst, hz, mul_zero, map_zero] at key
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exfalso
      rw [cpow_eq_zero_iff] at h
      exact (ne_of_gt hQ) (by exact_mod_cast h.1)
    · exfalso
      rw [Finset.prod_eq_zero_iff] at h
      obtain ⟨i, -, hi⟩ := h
      refine Gamma_ne_zero_of_re_pos ?_ hi
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have := hlam i
      have := hmu i
      rw [htre]
      nlinarith
  · exact h

end OMAH1Proof

theorem OMA.solution : OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1.H1 := by
  intro h a F hF s h0 h1 hz
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have := OMAH1Proof.reflect a F hF s h0 h1 hz
    refine h a F hF (1 - starRingEnd ℂ s) ?_ ?_ this <;> simp <;> linarith
  · exact heq
  · exact absurd hz (h a F hF s hgt h1)
