import OMAStatements.S_mo_345872

open Set Filter Complex
open OMA.S_mo_345872
open scoped Topology

namespace TychSch

noncomputable def g (z : ℂ) : ℂ := Complex.exp (-(z⁻¹ ^ 2))
noncomputable def a (n : ℕ) (t : ℝ) : ℂ := if 0 < t then iteratedDeriv n g (t : ℂ) else 0

lemma g_analytic {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ g z := by unfold g; fun_prop

lemma g_disk {t : ℝ} (ht : 0 < t) : DiffContOnCl ℂ g (Metric.ball (t : ℂ) (t/4)) := by
  apply DifferentiableOn.diffContOnCl
  intro z h
  have hc : z ∈ Metric.closedBall (t : ℂ) (t/4) := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall h
  have hn : z ≠ 0 := by
    intro he
    subst z
    simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos ht] at hc
    linarith
  exact (g_analytic hn).differentiableAt.differentiableWithinAt

lemma g_bound {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z - (t : ℂ)‖ ≤ t/4) :
    ‖g z‖ ≤ Real.exp (-(1 / (8*t^2))) := by
  have hr := (Complex.abs_re_le_norm (z - (t : ℂ))).trans hz
  have hi := (Complex.abs_im_le_norm (z - (t : ℂ))).trans hz
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hr hi
  have hl : 3*t/4 ≤ z.re := by linarith [(abs_le.mp hr).1]
  have hq : z.im^2 ≤ (t/4)^2 := by
    have he := abs_le.mp hi
    nlinarith [mul_nonneg (sub_nonneg.mpr he.2) (show 0 ≤ t/4 + z.im by linarith [he.1])]
  have hreal : t^2/2 ≤ z.re^2-z.im^2 := by nlinarith [sq_nonneg (z.re-3*t/4), mul_nonneg (show 0 ≤ t by positivity) (sub_nonneg.mpr hl)]
  have hn : ‖z‖ ≤ 5*t/4 := calc
    ‖z‖ = ‖z-(t:ℂ)+(t:ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-(t:ℂ)‖ + ‖(t:ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; linarith
  have hns : (Complex.normSq z)^2 ≤ 4*t^4 := by
    rw [← Complex.sq_norm]
    calc
      _ ≤ ((5*t/4)^2)^2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hn 2) 2
      _ ≤ _ := by nlinarith [show 0 ≤ t^4 by positivity]
  have hne : z ≠ 0 := by intro he; simp [he] at hl; linarith
  rw [g, Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, neg_le_neg_iff,
    show z⁻¹ ^ 2 = z⁻¹ * z⁻¹ by ring, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  have hp : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
  rw [show z.re / Complex.normSq z * (z.re / Complex.normSq z) -
      (-z.im / Complex.normSq z) * (-z.im / Complex.normSq z) =
      (z.re^2 - z.im^2) / (Complex.normSq z)^2 by ring]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 4*t^4 := by simpa using hns
    _ = (t^2/2) * (8*t^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hreal (by positivity)

lemma a_cauchy (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖a n t‖ ≤ n.factorial * Real.exp (-(1 / (8*t^2))) / (t/4)^n := by
  rw [a, if_pos ht]
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) (g_disk ht)
  intro z hz
  exact g_bound ht (le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hz))

lemma a_deriv (n : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (a n) (a (n+1) t) t := by
  have ha : AnalyticAt ℂ (iteratedDeriv n g) (t : ℂ) := by
    rw [iteratedDeriv_eq_iterate]
    exact (g_analytic (by simp [ne_of_gt ht])).iterated_deriv n
  have hd := ha.differentiableAt.hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  rw [a, if_pos ht]
  apply hd.comp_ofReal |>.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact if_pos hs

lemma pow_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : x^n ≤ (n.factorial : ℝ) * Real.exp x := by
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))]
  exact Real.pow_div_factorial_le_exp x hx n

lemma a_bound (n : ℕ) (t A : ℝ) (hA : 0 < A) :
    ‖a n t‖ ≤ Real.exp (4*A^2) * (n.factorial : ℝ)^2 * (4/A)^n * expNegInvGlue (16*t^2) := by
  have hgl := expNegInvGlue.nonneg (16*t^2)
  by_cases ht : 0 < t
  · have he : Real.exp (-(1 / (8*t^2))) ≤ Real.exp (4*A^2) * expNegInvGlue (16*t^2) / Real.exp (A/t) := by
      rw [expNegInvGlue, if_neg (not_le.mpr (by positivity)), ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
      have this : 0 ≤ (4*A*t - 1/2)^2 := sq_nonneg _
      field_simp
      nlinarith
    have hb := pow_le_exp n (show 0 ≤ A/t by positivity)
    calc
      _ ≤ n.factorial * Real.exp (-(1 / (8*t^2))) / (t/4)^n := a_cauchy n ht
      _ ≤ n.factorial * (Real.exp (4*A^2) * expNegInvGlue (16*t^2) / Real.exp (A/t)) / (t/4)^n := by gcongr
      _ = (A/t)^n * (n.factorial * (Real.exp (4*A^2) * expNegInvGlue (16*t^2)) * (4/A)^n / Real.exp (A/t)) := by
        rw [div_pow, div_pow, div_pow]
        have ht' : t^n ≠ 0 := by positivity
        have hA' : A^n ≠ 0 := by positivity
        field_simp
      _ ≤ ((n.factorial : ℝ) * Real.exp (A/t)) * _ := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by field_simp
  · rw [a, if_neg ht, norm_zero]
    positivity

lemma glue_le_one (t : ℝ) : expNegInvGlue (16*t^2) ≤ 1 := by
  unfold expNegInvGlue
  split
  · norm_num
  · rw [← Real.exp_zero, Real.exp_le_exp]
    have : 0 ≤ (16*t^2 : ℝ)⁻¹ := by positivity
    linarith

lemma a_cont (n : ℕ) : Continuous (a n) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · apply (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ))).continuousAt.congr
    filter_upwards [gt_mem_nhds ht] with s hs
    exact (if_neg hs.not_gt).symm
  · rw [ContinuousAt, show a n 0 = 0 by simp [a]]
    apply squeeze_zero_norm (fun s => a_bound n s 1 zero_lt_one)
    have hc : Continuous (fun s : ℝ => Real.exp (4*(1:ℝ)^2) * (n.factorial : ℝ)^2 * (4/1)^n * expNegInvGlue (16*s^2)) := by
      have hg : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
      fun_prop
    simpa using hc.tendsto (0:ℝ)
  · exact (a_deriv n ht).continuousAt

noncomputable def term (j d n : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  (-Complex.I)^(n+j) * a (n+j) t * z^(2*n+d) / ((2*n+d).factorial : ℂ)

lemma fact_bound (n j d : ℕ) (hj : j ≤ 1) :
    ((n+j).factorial : ℝ)^2 ≤ ((2*n+d).factorial : ℝ) * 4^n := by
  have htwo : n+1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hf : (n+j).factorial ≤ n.factorial * 2^n := by
    apply (Nat.factorial_le (show n+j ≤ n+1 by omega)).trans
    rw [Nat.factorial_succ, mul_comm]
    exact Nat.mul_le_mul_left _ htwo
  have hs : n.factorial ^ 2 ≤ (2*n+d).factorial := by
    rw [pow_two]
    apply le_trans (b := (n+n).factorial)
    · apply le_trans (b := n.factorial * (n+1)^n) _ Nat.factorial_mul_pow_le_factorial
      exact Nat.mul_le_mul_left _ ((Nat.factorial_le_pow n).trans (by gcongr; omega))
    · exact Nat.factorial_le (by omega)
  have hf' : ((n+j).factorial : ℝ) ≤ (n.factorial : ℝ) * 2^n := by exact_mod_cast hf
  have hs' : (n.factorial : ℝ)^2 ≤ ((2*n+d).factorial : ℝ) := by exact_mod_cast hs
  calc
    _ ≤ ((n.factorial : ℝ) * 2^n)^2 := pow_le_pow_left₀ (by positivity) hf' 2
    _ = (n.factorial : ℝ)^2 * 4^n := by rw [mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul]; norm_num
    _ ≤ _ := by gcongr

noncomputable def B (R : ℝ) (j d n : ℕ) : ℝ :=
  Real.exp (4*(32*R^2)^2) * (4/(32*R^2))^j * R^d * (1/2)^n

lemma term_bound {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) (t : ℝ)
    (j d n : ℕ) (hj : j ≤ 1) : ‖term j d n t z‖ ≤ B R j d n := by
  let A : ℝ := 32*R^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hg := glue_le_one t
  have hnneg := expNegInvGlue.nonneg (16*t^2)
  have hf := fact_bound n j d hj
  have hb : ‖a (n+j) t‖ ≤ Real.exp (4*A^2) * ((2*n+d).factorial * 4^n) * (4/A)^(n+j) := calc
    _ ≤ Real.exp (4*A^2) * ((n+j).factorial : ℝ)^2 * (4/A)^(n+j) * expNegInvGlue (16*t^2) := a_bound _ _ _ hA
    _ ≤ Real.exp (4*A^2) * ((2*n+d).factorial * 4^n) * (4/A)^(n+j) * 1 := by gcongr
    _ = _ := mul_one _
  simp only [term, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_natCast]
  calc
    _ ≤ (Real.exp (4*A^2) * ((2*n+d).factorial * 4^n) * (4/A)^(n+j)) * R^(2*n+d) / (2*n+d).factorial := by gcongr
    _ = Real.exp (4*A^2) * (4/A)^j * R^d * (4 * (4/A) * R^2)^n := by
      simp only [pow_add, pow_mul, mul_pow]
      have hn : ((2*n+d).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    _ = B R j d n := by
      have he : 4 * (4/A) * R^2 = 1/2 := by dsimp [A]; field_simp; norm_num
      rw [he]
      rfl

lemma B_sum (R : ℝ) (j d : ℕ) : Summable (B R j d) := by
  change Summable (fun n : ℕ => Real.exp (4*(32*R^2)^2) * (4/(32*R^2))^j * R^d * (1/2)^n)
  exact (summable_geometric_of_norm_lt_one (x := (1/2 : ℝ)) (by norm_num)).mul_left
    (Real.exp (4*(32*R^2)^2) * (4/(32*R^2))^j * R^d)

noncomputable def S (j d : ℕ) (t : ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, term j d n t z

lemma term_sum (j d : ℕ) (hj : j ≤ 1) (t : ℝ) (z : ℂ) : Summable (fun n => term j d n t z) := by
  have hR : 0 < ‖z‖+1 := by positivity
  exact Summable.of_norm_bounded (B_sum (‖z‖+1) j d) (fun n => term_bound hR (by linarith) t j d n hj)

lemma U_split (t : ℝ) (z : ℂ) : S 0 0 t z = a 0 t + S 1 2 t z := by
  unfold S
  rw [(term_sum 0 0 (by omega) t z).tsum_eq_zero_add]
  congr 1
  simp [term]

lemma term_dx (j d n : ℕ) (t : ℝ) (z : ℂ) :
    HasDerivAt (term j (d+1) n t) (term j d n t z) z := by
  let m := 2*n+d
  let c := (-Complex.I)^(n+j) * a (n+j) t
  change HasDerivAt (fun w : ℂ => c * w^(m+1) / ((m+1).factorial : ℂ)) (c * z^m / (m.factorial : ℂ)) z
  have h := (((hasDerivAt_id z).pow (m+1)).const_mul c).div_const ((m+1).factorial : ℂ)
  have he : c * ((↑(m+1) : ℂ) * z^m) / ((m+1).factorial : ℂ) = c * z^m / (m.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hm : ((m+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    field_simp
  simpa only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one, he] using h

lemma S_dx (d : ℕ) (t : ℝ) (z : ℂ) : HasDerivAt (S 1 (d+1) t) (S 1 d t z) z := by
  let R := ‖z‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [Metric.mem_ball, R]
  exact hasDerivAt_tsum_of_isPreconnected (B_sum R 1 d) Metric.isOpen_ball
    (convex_ball (0:ℂ) R).isPreconnected (fun n w _ => term_dx 1 d n t w)
    (fun n w hw => term_bound hR (le_of_lt (by simpa using hw)) t 1 d n le_rfl)
    hz (term_sum 1 (d+1) le_rfl t z) hz

lemma U_dx (t : ℝ) (z : ℂ) : HasDerivAt (S 0 0 t) (S 1 1 t z) z := by
  have he : S 0 0 t = fun w => a 0 t + S 1 2 t w := funext (U_split t)
  rw [he]
  exact (S_dx 1 t z).const_add (a 0 t)

lemma term_dt (n : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun s => term 0 0 n s z) (Complex.I * term 1 0 n t z) t := by
  have he : Complex.I * term 1 0 n t z = (-Complex.I)^n * a (n+1) t * z^(2*n) / ((2*n).factorial : ℂ) := by
    have hi : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
    calc
      _ = (Complex.I * -Complex.I) * ((-Complex.I)^n * a (n+1) t * z^(2*n) / ((2*n).factorial : ℂ)) := by
        simp only [term, add_zero, pow_succ, div_eq_mul_inv]
        ring
      _ = _ := by rw [hi, one_mul]
  rw [he]
  exact (((a_deriv n ht).const_mul ((-Complex.I)^n)).mul_const (z^(2*n))).div_const ((2*n).factorial : ℂ)

lemma U_dt {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun s => S 0 0 s z) (Complex.I * S 1 0 t z) t := by
  let R := ‖z‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hz : ‖z‖ ≤ R := by dsimp [R]; linarith
  have h := hasDerivAt_tsum_of_isPreconnected (B_sum R 1 0) isOpen_Ioi
    (convex_Ioi (0:ℝ)).isPreconnected (fun n s hs => term_dt n hs z)
    (fun n s _ => by simpa only [norm_mul, Complex.norm_I, one_mul] using term_bound hR hz s 1 0 n le_rfl)
    ht (term_sum 0 0 (by omega) t z) ht
  simpa only [S, tsum_mul_left] using h

set_option maxHeartbeats 3000000 in
lemma S_cont (j d : ℕ) (hj : j ≤ 1) : Continuous (fun p : ℝ × ℂ => S j d p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let R := ‖p.2‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  let D : Set (ℝ × ℂ) := Prod.snd ⁻¹' Metric.ball (0:ℂ) R
  have ho : IsOpen D := Metric.isOpen_ball.preimage continuous_snd
  have hp : p ∈ D := by simp [D, R, Metric.mem_ball]
  have hc : ContinuousOn (fun w : ℝ × ℂ => ∑' n, term j d n w.1 w.2) D := by
    refine continuousOn_tsum (s := D) (u := B R j d) (f := fun n (p : ℝ × ℂ) => term j d n p.1 p.2) ?_ (B_sum R j d) ?_
    · intro n
      apply Continuous.continuousOn
      unfold term
      exact ((continuous_const.mul ((a_cont (n+j)).comp continuous_fst)).mul (continuous_snd.pow _)).div_const _
    · intro n w hw
      exact term_bound hR (le_of_lt (by simpa [D] using hw)) w.1 j d n hj
  exact hc.continuousAt (ho.mem_nhds hp)

lemma U_initial (z : ℂ) : S 0 0 0 z = 0 := by simp [S, term, a]

lemma U_nonzero : S 0 0 1 0 ≠ 0 := by
  rw [U_split]
  have h : S 1 2 1 0 = 0 := by
    unfold S
    have he : ∀ n, term 1 2 n 1 0 = 0 := by
      intro n
      unfold term
      rw [zero_pow (by omega), mul_zero, zero_div]
    simp [he]
  rw [h, add_zero]
  simp [a, g]

lemma real_dx (t s : ℝ) : HasDerivAt (fun x : ℝ => S 0 0 t (x : ℂ)) (S 1 1 t (s : ℂ)) s :=
  (U_dx t (s : ℂ)).comp_ofReal

lemma real_dxx (t s : ℝ) : HasDerivAt (fun x : ℝ => S 1 1 t (x : ℂ)) (S 1 0 t (s : ℂ)) s :=
  (S_dx 0 t (s : ℂ)).comp_ofReal

set_option maxHeartbeats 3000000 in
lemma real_smooth (t : ℝ) : ContDiff ℝ 2 (fun x : ℝ => S 0 0 t (x : ℂ)) := by
  change ContDiff ℝ (1+1) _
  rw [contDiff_succ_iff_deriv]
  have h1 : deriv (fun x : ℝ => S 0 0 t (x : ℂ)) = fun x : ℝ => S 1 1 t (x : ℂ) := funext fun s => (real_dx t s).deriv
  have h2 : deriv (fun x : ℝ => S 1 1 t (x : ℂ)) = fun x : ℝ => S 1 0 t (x : ℂ) := funext fun s => (real_dxx t s).deriv
  rw [h1, contDiff_one_iff_deriv, h2]
  refine ⟨fun s => (real_dx t s).differentiableAt, by simp, fun s => (real_dxx t s).differentiableAt, ?_⟩
  have hc : Continuous (fun s : ℝ => (t, (s : ℂ))) :=
    (continuous_const : Continuous (fun _ : ℝ => t)).prodMk Complex.continuous_ofReal
  exact (S_cont 1 0 le_rfl).comp hc

noncomputable def u (t : ℝ) (x : E 1) : ℂ := S 0 0 t (x 0 : ℝ)

lemma update_zero (x : E 1) (s : ℝ) : Function.update x 0 s 0 = s := by simp

set_option maxHeartbeats 3000000 in
lemma u_solves : Solves u 0 := by
  unfold Solves
  refine ⟨?_, ?_, ?_⟩
  · change ContinuousOn (fun p : ℝ × E 1 => S 0 0 p.1 (p.2 0 : ℝ)) _
    have hc : Continuous (fun p : ℝ × E 1 => (p.1, ((p.2 0 : ℝ) : ℂ))) := by fun_prop
    exact ((S_cont 0 0 (by omega)).comp hc).continuousOn
  · intro x
    simpa [u] using U_initial (x 0)
  · intro t ht
    constructor
    · change ContDiff ℝ 2 (fun x : E 1 => S 0 0 t (x 0 : ℝ))
      let P : E 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      exact (real_smooth t).comp P.contDiff
    · intro x
      have hfirst : deriv (fun s : ℝ => S 0 0 t (s : ℂ)) = fun s : ℝ => S 1 1 t (s : ℂ) := by
        funext s
        exact (real_dx t s).deriv
      have hl : lap (u t) x = S 1 0 t (x 0 : ℝ) := by
        simp only [lap, Fin.sum_univ_one, u, update_zero, hfirst]
        exact (real_dxx t (x 0)).deriv
      rw [hl]
      exact U_dt ht (x 0)

set_option maxHeartbeats 3000000 in
lemma zero_solves : Solves (fun (_ : ℝ) (_ : E 1) => 0) 0 := by
  unfold Solves
  refine ⟨?_, ?_, ?_⟩
  · change ContinuousOn (fun _ : ℝ × E 1 => (0 : ℂ)) _
    exact continuousOn_const
  · simp
  · intro t ht
    refine ⟨contDiff_const, ?_⟩
    intro x
    simpa [lap] using (hasDerivAt_const t (0 : ℂ))

end TychSch

set_option maxHeartbeats 3000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345872.main) := by
  intro h
  have he := h 1 (by omega) 0 TychSch.u (fun _ _ => 0) TychSch.u_solves TychSch.zero_solves 1 (by norm_num)
  exact TychSch.U_nonzero (by simpa only [TychSch.u, Pi.zero_apply, Complex.ofReal_zero] using congrFun he (0 : E 1))
