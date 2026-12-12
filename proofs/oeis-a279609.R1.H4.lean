import OMAReductions.R_oeis_a279609_R1

/-!
Interpolate the harmonic numbers by a series of reciprocal differences.
Two adjacent telescoping series enclose its derivative, hence H(x) - log x
is decreasing to Euler's constant. For s ≥ 100 the surplus in the logarithm
and its derivative absorbs the loss from the lower derivative bound.
-/

noncomputable section
open Real Filter Set Topology
namespace HarmonicExtension

def term (n : ℕ) (x : ℝ) := ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 1 + x)⁻¹
def slope (n : ℕ) (x : ℝ) := (((n : ℝ) + 1 + x)^2)⁻¹
def H (x : ℝ) := ∑' n, term n x
def D (x : ℝ) := ∑' n, slope n x

lemma telescope {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => ((n : ℝ) + x)⁻¹ - (((n : ℝ) + 1) + x)⁻¹) x⁻¹ := by
  have hpos (n : ℕ) : 0 ≤ ((n : ℝ) + x)⁻¹ - (((n : ℝ) + 1) + x)⁻¹ := by
    apply sub_nonneg.mpr
    gcongr
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hpos]
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop x tendsto_natCast_atTop_atTop)
  have h := (tendsto_const_nhds (x := x⁻¹)).sub ht
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simpa using (Finset.sum_range_sub' (fun i : ℕ => ((i : ℝ) + x)⁻¹) k).symm

lemma at_nat (k : ℕ) : HasSum (fun n => term n k) (harmonic k : ℝ) := by
  induction k with
  | zero => simp [term]
  | succ k ih =>
    rw [harmonic_succ]
    push_cast
    convert ih.add (telescope (x := (k : ℝ) + 1) (by positivity)) using 1
    ext n
    simp only [term]
    ring_nf

lemma slope_bound (n : ℕ) {x : ℝ} (hx : 0 < x) : ‖slope n x‖ ≤ slope n 0 := by
  rw [Real.norm_of_nonneg (by unfold slope; positivity)]
  unfold slope
  gcongr

lemma base_summable : Summable fun n => slope n 0 := by
  simpa [slope] using (summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide))

lemma derivative {x : ℝ} (hx : 0 < x) : HasDerivAt H (D x) x := by
  refine hasDerivAt_tsum_of_isPreconnected (g := term) (g' := slope) base_summable
    isOpen_Ioi (convex_Ioi (0 : ℝ)).isPreconnected ?_ (fun n _ hy => slope_bound n hy)
    (show (1 : ℝ) ∈ Ioi 0 by simp) (by simpa using (at_nat 1).summable) hx
  intro n y hy
  change 0 < y at hy
  have h := (((hasDerivAt_id' y).const_add ((n : ℝ) + 1)).inv (by positivity)).const_sub
    ((n : ℝ) + 1)⁻¹
  unfold term slope
  simpa [div_eq_mul_inv] using h

lemma compare {x : ℝ} (hx : 0 < x) : (x+1)⁻¹ ≤ D x ∧ D x ≤ x⁻¹ := by
  have hs : Summable (fun n => slope n x) :=
    .of_norm_bounded base_summable (fun n => slope_bound n hx)
  constructor
  · refine hasSum_le (fun n => ?_) (telescope (x := x+1) (by positivity)) hs.hasSum
    unfold slope
    rw [show (n : ℝ) + (x+1) = n+1+x by ring,
        show (n : ℝ)+1+(x+1) = n+1+x+1 by ring]
    generalize ht : (n : ℝ)+1+x = t
    have ht0 : 0 < t := by rw [← ht]; positivity
    field_simp
    linarith
  · refine hasSum_le (fun n => ?_) hs.hasSum (telescope hx)
    unfold slope
    rw [show (n : ℝ)+1+x = n+x+1 by ring]
    generalize ht : (n : ℝ)+x = t
    have ht0 : 0 < t := by rw [← ht]; positivity
    field_simp
    linarith

lemma lower {x : ℝ} (hx : 0 < x) : log x + eulerMascheroniConstant ≤ H x := by
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt (fun z => H z - log z) (D y - y⁻¹) y :=
    (derivative hy).sub (Real.hasDerivAt_log hy.ne')
  have ha : AntitoneOn (fun y => H y - log y) (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (f' := fun y => D y - y⁻¹)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt
    · exact fun y hy => sub_nonpos.mpr (compare (interior_subset hy)).2
  rw [add_comm, ← le_sub_iff_add_le]
  apply le_of_tendsto tendsto_harmonic_sub_log
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  rw [← (at_nat n).tsum_eq]
  exact ha hx (hx.trans_le hn) hn

lemma gamma_bound : 53/100 < eulerMascheroniConstant := by
  apply lt_trans _ (eulerMascheroniSeq_lt_eulerMascheroniConstant 12)
  have eq : eulerMascheroniSeq 12 = 86021/27720 - log 13 := by
    rw [eulerMascheroniSeq]
    norm_num
  rw [eq, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', log_lt_iff_lt_exp (by positivity)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

lemma log_gain {s y : ℝ} (hs : 100 ≤ s) (hy : s + eulerMascheroniConstant ≤ y) :
    log s + (151/100)/s ≤ log y + y⁻¹ := by
  have hs0 : 0 < s := by linarith
  have hy0 : 0 < y := by linarith [gamma_bound]
  have hlog := one_sub_inv_le_log_of_pos (div_pos hy0 hs0)
  rw [Real.log_div hy0.ne' hs0.ne', inv_div] at hlog
  have aux : (151/100)/s ≤ 1 - s/y + y⁻¹ := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ s - 151/100 by linarith)
      (show 0 ≤ y - s - 53/100 by linarith [gamma_bound])]
  linarith

lemma absorb {s : ℝ} (hs : 100 ≤ s) :
    (exp s + 1) * (log s + (3/2)/s) ≤ exp s * (log s + (151/100)/s) := by
  have hs0 : 0 < s := by linarith
  have he : 100*s^2 ≤ exp s := by
    apply le_trans _ (Real.pow_div_factorial_le_exp s hs0.le 5)
    norm_num
    have hc : 12000 ≤ s^3 := by
      exact le_trans (by norm_num : (12000:ℝ) ≤ 100^3) (pow_le_pow_left₀ (by norm_num) hs 3)
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg s)]
  have hl : s*log s ≤ s*(s-1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs0) hs0.le
  field_simp
  nlinarith

lemma final_slope {s : ℝ} (hs : 100 ≤ s) :
    exp s * (exp eulerMascheroniConstant * (log s + (3/2)/s)) ≤
    D (exp s) * exp s + (exp (H (exp s)) * (D (exp s) * exp s) * log (H (exp s)) +
    exp (H (exp s)) * (D (exp s) * exp s / H (exp s))) := by
  have h := lower (exp_pos s)
  rw [log_exp] at h
  have hD := (compare (exp_pos s)).1
  have hd0 : 0 ≤ D (exp s) := le_trans (by positivity) hD
  have hlog : 0 ≤ log s := Real.log_nonneg (by linarith)
  have hx : 0 < s := by linarith
  have hgain := log_gain hs h
  have hg0 : 0 ≤ log s + (151/100)/s := by positivity
  have he : exp s * exp eulerMascheroniConstant ≤ exp (H (exp s)) := by
    rw [← exp_add]; exact exp_le_exp.mpr h
  calc
    _ ≤ exp s * exp eulerMascheroniConstant * ((exp s + 1)⁻¹ * exp s) *
        (log s + (151/100)/s) := by
      have ht : log s + (3/2)/s ≤ (exp s + 1)⁻¹ * (exp s * (log s + (151/100)/s)) :=
        (le_inv_mul_iff₀ (by positivity : 0 < exp s + 1)).mpr (absorb hs)
      rw [← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ exp s * exp eulerMascheroniConstant))
      exact le_of_eq (by ring)
    _ ≤ exp (H (exp s)) * (D (exp s) * exp s) * (log (H (exp s)) + (H (exp s))⁻¹) := by
      exact mul_le_mul (mul_le_mul he (mul_le_mul_of_nonneg_right hD (exp_pos s).le)
        (by positivity) (by positivity)) hgain hg0 (by positivity)
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      linarith only [mul_nonneg hd0 (exp_pos s).le]

end HarmonicExtension
open HarmonicExtension

theorem OMA.solution : OMA.R_oeis_a279609_R1.H4 := by
  let f : ℝ → ℝ := fun s => H (exp (max s 0))
  have fp (s : ℝ) : 0 < f s := by
    have h := lower (exp_pos (max s 0))
    rw [log_exp] at h
    exact lt_of_lt_of_le (by linarith [gamma_bound, le_max_right s (0:ℝ)]) h
  have fc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (derivative (exp_pos (max s 0))).continuousAt.comp (f := fun t : ℝ => exp (max t 0))
      (by fun_prop)
  refine ⟨fun s => f s + exp (f s) * log (f s), fc.add ((Real.continuous_exp.comp fc).mul
    (fc.log (fun s => (fp s).ne'))), ?_, ?_⟩
  · intro k hk
    have eq : f (log k) = (harmonic k : ℝ) := by
      dsimp [f]
      rw [max_eq_left (Real.log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k)),
        exp_log (by positivity), H, (at_nat k).tsum_eq]
    simp only [eq]
  · intro s hs
    have hs0 : 0 < s := by linarith
    have hf : HasDerivAt f (D (exp s) * exp s) s := by
      apply ((derivative (exp_pos s)).comp s (Real.hasDerivAt_exp s)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hs0] with t ht
      simp only [f, max_eq_left ht.le, Function.comp_apply]
    refine ⟨_, hf.add (hf.exp.mul (hf.log (fp s).ne')), ?_⟩
    simpa only [f, max_eq_left hs0.le] using final_slope hs
