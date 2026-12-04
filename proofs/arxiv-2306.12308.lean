import OMAStatements.S_arxiv_2306_12308

open Real Set

namespace OMA.X_arxiv_2306_12308

private theorem entropy_small (s : ℝ) (hs : 0 < s) (ht : s ≤ 18) :
    2*s^2*log s-s^2+1 ≤ 9*(s-1)^2 := by
  let F (x : ℝ) := 9*(x-1)^2-(2*x^2*log x-x^2+1)
  let D (x : ℝ) := 18*(x-1)-4*(x*log x)
  have hD {x : ℝ} (hx : 0 < x) : HasDerivAt D (18-4*(log x+1)) x := by
    have h := (((hasDerivAt_id x).sub_const 1).const_mul 18).sub
      (((hasDerivAt_id x).mul (hasDerivAt_log hx.ne')).const_mul 4)
    have he : 18-4*(log x+1) = 18*1-4*(1*log x+x*x⁻¹) := by
      simp only [one_mul,mul_one,mul_inv_cancel₀ hx.ne']
    rw [he]
    exact h
  have hF {x : ℝ} (hx : 0 < x) : HasDerivAt F (D x) x := by
    have hrest := (((((hasDerivAt_id x).pow 2).const_mul 2).mul
      (hasDerivAt_log hx.ne')).sub ((hasDerivAt_id x).pow 2)).add_const 1
    have h := ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 9).sub hrest
    have he : D x = 9*(2*(x-1)*1)-(2*(2*x*1)*log x+2*x^2*x⁻¹-2*x*1) := by
      dsimp [D]
      field_simp [hx.ne']
      ring
    rw [he]
    simpa only [F,Pi.sub_def,Pi.mul_apply,Pi.pow_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat] using h
  have hlog : log (18:ℝ) ≤ 7/2 := by
    apply (log_le_iff_le_exp (by norm_num : 0 < (18:ℝ))).mpr
    have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/2) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have hmon : MonotoneOn D (Ioc (0:ℝ) 18) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun x hx => (hD hx.1).continuousAt.continuousWithinAt
    · intro x hx
      exact (hD ((interior_subset hx : x ∈ Ioc (0:ℝ) 18).1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ioc (0:ℝ) 18 := interior_subset hx
      rw [(hD hx'.1).deriv]
      linarith [(log_le_log hx'.1 hx'.2).trans hlog]
  have h1 : (1:ℝ) ∈ Ioc 0 18 := by norm_num
  have hD1 : D 1 = 0 := by simp [D]
  have hF1 : F 1 = 0 := by norm_num [F]
  have hFle : F 1 ≤ F s := by
    rcases le_total s 1 with h | h
    · have hA : AntitoneOn F (Icc s 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun x hx => (hF (hs.trans_le hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          exact (hF (hs.trans_le (interior_subset hx : x ∈ Icc s 1).1)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Icc s 1 := interior_subset hx
          have hz := hs.trans_le hx'.1
          rw [(hF hz).deriv,← hD1]
          exact hmon ⟨hz,hx'.2.trans (by norm_num)⟩ h1 hx'.2
      exact hA ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    · have hM : MonotoneOn F (Icc 1 s) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun x hx => (hF ((by norm_num : (0:ℝ) < 1).trans_le hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          exact (hF ((by norm_num : (0:ℝ) < 1).trans_le
            (interior_subset hx : x ∈ Icc 1 s).1)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Icc 1 s := interior_subset hx
          have hp := (by norm_num : (0:ℝ) < 1).trans_le hx'.1
          rw [(hF hp).deriv,← hD1]
          exact hmon h1 ⟨hp,hx'.2.trans ht⟩ hx'.1
      exact hM ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  rw [hF1] at hFle
  exact sub_nonneg.mp hFle

end OMA.X_arxiv_2306_12308

open OMA.X_arxiv_2306_12308

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht htM
  have hM2 : 1 ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M+1 by linarith)]
  by_cases h0 : t=0
  · subst t
    norm_num
    linarith
  let s := sqrt t
  have hs : 0 < s := sqrt_pos_of_pos (lt_of_le_of_ne ht (Ne.symm h0))
  have hs2 : s^2=t := sq_sqrt ht
  change t*log t-t+1 ≤ 9*M^2*(s-1)^2
  by_cases h : s ≤ 18
  · rw [← hs2,log_pow]
    have hh := entropy_small s hs h
    have hb := mul_le_mul_of_nonneg_right (show (9:ℝ) ≤ 9*M^2 by linarith) (sq_nonneg (s-1))
    calc
      _ = 2*s^2*log s-s^2+1 := by push_cast; ring
      _ ≤ _ := hh.trans hb
  · have h' : 18 ≤ s := le_of_not_ge h
    have hz : 1 ≤ t := by
      rw [← hs2]
      nlinarith [mul_nonneg (show 0 ≤ s-18 by linarith) (show 0 ≤ s by linarith)]
    have hlog : log t ≤ 8*M^2 := (log_le_iff_le_exp (lt_of_le_of_ne ht (Ne.symm h0))).mpr htM
    have hrel : 8*t ≤ 9*(s-1)^2 := by
      rw [← hs2]
      nlinarith [mul_nonneg (sub_nonneg.mpr h') hs.le]
    calc
      _ ≤ t*(8*M^2) := by linarith [mul_le_mul_of_nonneg_left hlog ht]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hrel (sq_nonneg M)]
