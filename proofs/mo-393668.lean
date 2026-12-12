import OMAStatements.S_mo_393668
import Mathlib

/-!
# A convergent diagnostic for the central oscillation and the high peaks

Use the Fourier expansion of (E₄³−E₆²) E₄² E₆ / 1728. A divisor bound and
a convolution bound suffice for the coefficients. Control the sine transforms
by integrable majorants, sum the geometric error, and compare with the
reflected first exponential before dividing by the gamma factor. In particular
the resulting central estimate uses an absolute error independent of t
except for the explicit gain. For the larger ordinates a three-point test
certifies a local maximum without differentiating a rapidly cancelling sum.
-/

namespace OMA.S_mo_393668
open Finset Real

def Bound (f : ℕ → ℝ) (d : ℕ) (c : ℝ) :=
  ∀ n : ℕ, |f n| ≤ c * (n+1 : ℝ)^d

lemma seriesBound (d : ℕ) (a : ℝ) (ha : |a| ≤ 1000) : Bound (series d a) (d+1) 1000 := by
  intro n
  unfold series
  split
  · subst n
    simp
  · rw [abs_mul, pow_succ]
    apply mul_le_mul ha _ (abs_nonneg _) (by norm_num)
    have h : (n.divisors.card : ℝ) ≤ (n:ℝ)+1 := by
      exact_mod_cast le_trans (Nat.card_divisors_le_self n) (Nat.le_succ n)
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ ∑ _ ∈ n.divisors, ((n:ℝ)+1)^d := by
        apply sum_le_sum
        intro m hm
        have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2) (Nat.mem_divisors.mp hm).1
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (le.trans (Nat.le_succ n))) _
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ ((n:ℝ)+1)^d by positivity)]

lemma join {f g : ℕ → ℝ} {d e : ℕ} {a b : ℝ}
    (hf : Bound f d a) (hg : Bound g e b) :
    Bound (conv f g) (d+e+1) (a*b) := by
  intro n
  have pa : 0 ≤ a := by simpa using (abs_nonneg _).trans (hf 0)
  have pb : 0 ≤ b := by simpa using (abs_nonneg _).trans (hg 0)
  unfold conv
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (n+1), (a*((n:ℝ)+1)^d) * (b*((n:ℝ)+1)^e) := by
      apply sum_le_sum
      intro i hi
      have h : i ≤ n := by simpa using mem_range.mp hi
      rw [abs_mul]
      apply mul_le_mul ((hf _).trans ?_) ((hg _).trans ?_) (abs_nonneg _) (by positivity)
      · gcongr
      · gcongr
        omega
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_range, pow_succ, pow_add]
      push_cast
      ring

lemma coeffBound : Bound coeff 31 (10^22) := by
  have hp : Bound P 4 1000 := seriesBound 3 240 (by norm_num)
  have hq : Bound Q 6 1000 := seriesBound 5 (-504) (by norm_num)
  have hd : Bound delta 14 (10^10) := by
    intro n
    unfold delta
    rw [abs_div]
    have e := (abs_sub_le (conv (conv P P) P n) 0 (conv Q Q n))
    have h1 : |conv (conv P P) P n| ≤ 1000*1000*1000*((n:ℝ)+1)^14 :=
      join (join hp hp) hp n
    have h2 : |conv Q Q n| ≤ 1000*1000*((n:ℝ)+1)^14 := by
      refine (join hq hq n).trans ?_
      gcongr <;> linarith
    simp only [sub_zero,zero_sub,abs_neg] at e
    rw [abs_of_pos (by norm_num : (0:ℝ)<1728)]
    linarith [show 0 ≤ ((n:ℝ)+1)^14 by positivity]
  intro n
  have h : |coeff n| ≤ 10^10*(1000*1000*1000)*((n:ℝ)+1)^31 :=
    join hd (join (join hp hp) hq) n
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end OMA.S_mo_393668

namespace OMA.S_mo_393668
open Real Set MeasureTheory Finset

lemma poly (n : ℕ) (hn : 128 ≤ n) : ((n:ℝ) + 1)^31 ≤ exp (3*n) := by
  have h1 : log 32 ≤ 4 := by
    rw [← exp_le_exp, exp_log (by norm_num), show (4:ℝ) = (↑(4:ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    have h : (5:ℝ)/2 ≤ exp 1 := by linarith [exp_one_gt_d9]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 4)
  have h2 := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/32 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h2
  have h3 : 128 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_pow, log_exp]
  push_cast
  linarith

lemma kernelEst (j : ℕ) (hj : 2 ≤ j) (y : ℝ) (hy : 1 ≤ y) :
    |kernel j y| ≤ exp (1-6*((j:ℝ)+1)) * exp (-y) := by
  have p : 0 < y := by linarith
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  unfold kernel
  rw [abs_of_pos (by positivity),← exp_add,← log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by positivity) (by positivity), log_exp, log_pow, log_exp]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right pi_gt_three.le
    (show 0 ≤ ((j:ℝ)+1)*y by positivity)
  have h2 := mul_nonneg (sub_nonneg.mpr j2) (sub_nonneg.mpr hy)
  linarith [log_le_sub_one_of_pos p]

lemma boundMoment (j : ℕ) (hj : 2 ≤ j) (t : ℝ) :
    |∫ y in Ioi (1:ℝ), kernel j y * sin (t * log y)| ≤ exp (-6*((j:ℝ)+1)) := by
  let c := exp (1-6*((j:ℝ)+1))
  have H : Integrable (fun y : ℝ => c * exp (-y)) (volume.restrict (Ioi (1:ℝ))) :=
    (integrableOn_exp_neg_Ioi 1).integrable.const_mul _
  rw [← Real.norm_eq_abs]
  have e : (∫ y : ℝ in Ioi (1:ℝ), c * exp (-y)) = exp (-6*((j:ℝ)+1)) := by
    rw [integral_const_mul, integral_exp_neg_Ioi]
    unfold c
    rw [← exp_add]
    congr 1
    ring
  rw [← e]
  apply norm_integral_le_of_norm_le H
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (kernelEst j hj y (le_of_lt hy))

lemma boundTerm (j : ℕ) (hj : 128 ≤ j) (t : ℝ) :
    ‖summand j t‖ ≤ (10:ℝ)^22 * exp (-3)^j := by
  rw [Real.norm_eq_abs,summand,abs_mul]
  refine (mul_le_mul (coeffBound (j+1)) (boundMoment j (by omega) t)
    (abs_nonneg _) (by positivity)).trans ?_
  have hp := poly (j+1) (by omega)
  push_cast at *
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (10:ℝ)^22))
    (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add, ← exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

end OMA.S_mo_393668

namespace OMA.S_mo_393668
open Finset Real Set MeasureTheory

lemma kerInt (j : ℕ) : IntegrableOn (kernel j) (Ioi 1) := by
  have ref : Integrable (fun y : ℝ => exp 12 * exp (-y)) (volume.restrict (Ioi (1:ℝ))) :=
    (integrableOn_exp_neg_Ioi 1).integrable.const_mul _
  refine ref.mono' (by unfold kernel; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  have p : 0 < y := lt_trans zero_lt_one hy
  have e : log 6 ≤ 2 := by
    rw [← exp_le_exp, exp_log (by norm_num),show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have l := log_le_sub_one_of_pos (show 0 < y/6 by positivity)
  rw [log_div p.ne' (by norm_num)] at l
  unfold kernel
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← exp_add,
      ← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (by positivity),
      log_exp, log_pow, log_exp]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right pi_gt_three.le (show 0 ≤ ((j:ℝ)+1)*y by positivity)
  linarith [show 0 ≤ (j:ℝ)*y by positivity]

lemma modInt : IntegrableOn model (Ioi 1) := by
  unfold model
  refine (kerInt _).sub ?_
  have h := integrableOn_Ioi_rpow_of_lt (show (-14:ℝ) < -1 by norm_num)
    (show (0:ℝ)<1 by norm_num)
  refine h.integrable.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  have p : 0 < y := lt_trans zero_lt_one hy
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) p.le))

lemma oscillatory {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1)) (t : ℝ) :
    IntegrableOn (fun y => f y * sin (t * log y)) (Ioi 1) := by
  refine hf.integrable.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop)) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_sin_le_one (t * log y))

lemma contTerm (j : ℕ) : Continuous (summand j) := by
  unfold summand
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun y => ‖kernel j y‖)
  · exact fun t => (oscillatory (kerInt _) t).aestronglyMeasurable
  · intro t
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_sin_le_one (t * log y))
  · exact (kerInt j).integrable.norm
  · filter_upwards with y
    fun_prop

lemma contGain : Continuous gain := by
  let s := fun t : ℝ => (13:ℂ) + t * Complex.I
  have hc : Continuous s := by unfold s; fun_prop
  have h (t : ℝ) : 0 < (s t).re := by simp [s]
  have hg : Continuous (fun t => Complex.Gamma (s t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine (Complex.differentiableAt_Gamma (s t) ?_).continuousAt.comp hc.continuousAt
    intro m e
    have a := h t
    rw [e] at a
    simp at a
    exact (Nat.cast_nonneg m) |>.not_gt a
  exact continuous_const.mul (Complex.continuous_re.comp
    ((Complex.continuous_exp.comp (continuous_const.mul hc)).div hg
      (fun t => Complex.Gamma_ne_zero_of_re_pos (h t))))

end OMA.S_mo_393668

namespace OMA.S_mo_393668
open Real Finset MeasureTheory Set

lemma gsum : Summable (fun j : ℕ => (10:ℝ)^22 * exp (-3)^j) :=
  (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num : (-3:ℝ)<0))).mul_left _

lemma contPlot : Continuous plot := by
  have g : Summable (fun j : ℕ => (10:ℝ)^22 * exp (-3)^(j+128)) :=
    (summable_nat_add_iff 128).mpr gsum
  have h : Continuous (fun t => ∑' j : ℕ, summand (j+128) t) :=
    continuous_tsum (fun j => contTerm _) g (fun j => boundTerm _ (by omega))
  have e : plot = fun t => gain t * ((∑ j ∈ range 128, summand j t) +
      ∑' j : ℕ, summand (j+128) t) := by
    funext t
    have h1 : Summable (fun j => summand j t) :=
      (summable_nat_add_iff 128).mp (g.of_norm_bounded (fun j => boundTerm _ (by omega) t))
    exact congrArg (gain t * ·) (h1.sum_add_tsum_nat_add 128).symm
  rw [e]
  exact contGain.mul ((continuous_finsetSum _ fun j _ => contTerm j).add h)

lemma trunc (N : ℕ) (hn : 128 ≤ N) (t : ℝ) :
    |plot t - approx N t| ≤ err N t := by
  let d := fun j : ℕ => (10:ℝ)^22 * exp (-3)^(j+N)
  have g : Summable d := (summable_nat_add_iff N).mpr gsum
  have h1 : Summable (fun j => summand j t) :=
    (summable_nat_add_iff N).mp (g.of_norm_bounded (fun j => boundTerm _ (by omega) t))
  have h2 : ∀ j, ‖summand (j+N) t‖ ≤ d j := fun j => boundTerm _ (by omega) t
  have h3 := g.of_nonneg_of_le (fun j => norm_nonneg _) h2
  unfold plot approx err
  rw [← h1.sum_add_tsum_nat_add N,← mul_sub,add_sub_cancel_left,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm h3).trans ((h3.tsum_le_tsum h2 g).trans ?_)
  have H : d = fun j : ℕ => (10:ℝ)^22 * exp (-3)^N * exp (-3)^j := by
    funext j
    unfold d
    rw [pow_add]
    ring
  rw [H,tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))]
  exact le_of_eq (div_eq_mul_inv _ _).symm

end OMA.S_mo_393668

namespace OMA.S_mo_393668
open Finset Real Set MeasureTheory

lemma deviation (N : ℕ) (t : ℝ) :
    |approx N t - wave t| ≤ |gain t| * discrepancy N := by
  let W (y : ℝ) := ∑ j ∈ range N, coeff (j+1) * kernel j y
  have iw : IntegrableOn W (Ioi 1) :=
    integrable_finsetSum _ (fun i _ => (kerInt i).integrable.const_mul _)
  have eq : approx N t = gain t * ∫ y in Ioi (1:ℝ), W y * sin (t * log y) := by
    unfold approx summand W
    simp only [sum_mul,mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun i _ => (oscillatory (kerInt i) t).integrable.const_mul _
  rw [eq, wave, ← mul_sub, ← integral_sub (oscillatory iw t) (oscillatory modInt t),abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  have hi : Integrable (fun y => |W y - model y|) (volume.restrict (Ioi (1:ℝ))) :=
    (iw.integrable.sub modInt.integrable).abs
  apply norm_integral_le_of_norm_le hi
  filter_upwards with y
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

lemma localPeak (N : ℕ) (hn : 128 ≤ N) (a b c : ℝ) (ha : a < b) (hc : b < c)
    (hl : approx N a + err N a < approx N b - err N b)
    (hr : approx N c + err N c < approx N b - err N b) :
    ∃ x ∈ Ioo a c, IsLocalMax plot x ∧ approx N b - err N b ≤ plot x := by
  have hb : b ∈ Icc a c := ⟨ha.le, hc.le⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨b,hb⟩ contPlot.continuousOn
  have hbx : plot b ≤ plot x := hm hb
  have lb : approx N b - err N b ≤ plot x := by linarith [(abs_le.mp (trunc N hn b)).1]
  have left : a < x := lt_of_le_of_ne hx.1 (by
    rintro rfl
    linarith [(abs_le.mp (trunc N hn a)).2])
  have right : x < c := lt_of_le_of_ne hx.2 (by
    rintro rfl
    linarith [(abs_le.mp (trunc N hn x)).2])
  exact ⟨x,⟨left,right⟩,hm.isLocalMax (Icc_mem_nhds left right),lb⟩

end OMA.S_mo_393668

open OMA.S_mo_393668

theorem OMA.solution : type_of% @OMA.S_mo_393668.main := by
  refine ⟨contPlot, fun N hn => ⟨trunc N hn, ?_, localPeak N hn⟩⟩
  intro t
  rw [mul_add]
  exact (abs_sub_le (plot t) (approx N t) (wave t)).trans (add_le_add (trunc N hn t) (deviation N t))
