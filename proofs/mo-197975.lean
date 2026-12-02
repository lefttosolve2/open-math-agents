import OMAStatements.S_mo_197975
import Mathlib

/-!
`truncTaylor r p z` is the Taylor polynomial of `p` at `z` truncated at degree `r`; for
`deg p ≤ r` it is `t ↦ p(z + t)`, so stability is inherited.  For `p = X³` and `r = 2`,
`truncTaylor 2 X³ z 1 = (z + 1)³ - 1`, which vanishes at `z = ω - 1`, `ω = e^{2πi/3}`,
and `Im (ω - 1) = √3/2 > 0`.
-/

open Polynomial OMA.S_mo_197975

private lemma full (r : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ r) (z t : ℂ) :
    truncTaylor r p z t = p.eval (z + t) := by
  unfold truncTaylor
  rw [add_comm z t, ← taylor_eval, eval_eq_sum_range' (n := r + 1)]
  · simp [taylor_coeff]
  · rw [natDegree_taylor]; omega

theorem OMA.solution : type_of% @OMA.S_mo_197975.main := by
  refine ⟨fun r p hp => ⟨full r p hp, fun hs z t hz ht => ?_⟩, ?_, ?_⟩
  · rw [full r p hp]
    apply hs
    simp only [Complex.add_im]
    linarith
  · intro z hz
    simp only [eval_pow, eval_X]
    apply pow_ne_zero
    intro h0
    rw [h0, Complex.zero_im] at hz
    exact lt_irrefl _ hz
  · refine ⟨⟨-3 / 2, Real.sqrt 3 / 2⟩, by show (0 : ℝ) < Real.sqrt 3 / 2; positivity, ?_⟩
    have h3 : truncTaylor 3 (X ^ 3 : ℂ[X]) ⟨-3 / 2, Real.sqrt 3 / 2⟩ 1 =
        truncTaylor 2 (X ^ 3) ⟨-3 / 2, Real.sqrt 3 / 2⟩ 1 + 1 := by
      unfold truncTaylor
      rw [Finset.sum_range_succ]
      congr 1
      rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial]
      simp
    rw [full 3 _ (by simp)] at h3
    have hω : ((⟨-3 / 2, Real.sqrt 3 / 2⟩ : ℂ) + 1) ^ 3 = 1 := by
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      apply Complex.ext
      · simp [pow_succ, Complex.mul_re, Complex.mul_im]
        linear_combination (3 / 8 : ℝ) * hs
      · simp [pow_succ, Complex.mul_re, Complex.mul_im]
        linear_combination (-(Real.sqrt 3) / 8) * hs
    simp only [eval_pow, eval_X] at h3
    rw [hω] at h3
    linear_combination -h3
