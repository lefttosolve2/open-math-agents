import OMAStatements.S_mo_293820

/-!
Whole Gaussian counterexample to mkreisel's STFT concentration question.
Credit: @YevhenDiachenko0 #128623 for the exact statement. The entire Gaussian
transform, explicit envelopes, STFT identity and maximum-modulus obstruction
below form our own argument. Standard analysis ingredients come from Mathlib.
-/
open Real Set MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace STFT293820
open OMA.S_mo_293820

def W (t : ℝ) (z : ℂ) : ℂ := Complex.exp (-((t:ℂ)+z)^2)
def DW (t : ℝ) (z : ℂ) : ℂ := (-2)*((t:ℂ)+z)*W t z

lemma deriv_W (t : ℝ) (z : ℂ) : HasDerivAt (W t) (DW t z) z := by
  have h := ((((hasDerivAt_const z (t:ℂ)).add (hasDerivAt_id z)).pow 2).neg).cexp
  exact h.congr_deriv (by dsimp [W,DW]; ring)


lemma norm_W (t : ℝ) (z : ℂ) :
    ‖W t z‖ = Real.exp (-(t+z.re)^2+z.im^2) := by
  rw [W,Complex.norm_exp]
  congr 1
  simp only [Complex.neg_re,pow_two,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_add]
  ring

lemma bound_W (t : ℝ) {z : ℂ} {M : ℝ} (hM : 0≤M) (hz : ‖z‖≤M) :
    ‖W t z‖ ≤ Real.exp (M^2)*Real.exp (-t^2/2) := by
  rw [norm_W,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : z.re^2+z.im^2 ≤ M^2 := by
    have hh := sq_le_sq₀ (norm_nonneg z) hM |>.mpr hz
    rw [Complex.sq_norm,Complex.normSq_apply] at hh
    nlinarith
  nlinarith [sq_nonneg (t+2*z.re)]

lemma absorb_linear (t : ℝ) {M : ℝ} (hM : 0≤M) :
    (|t|+M)*Real.exp (-t^2/2) ≤
      (Real.exp 1+M)*Real.exp (-t^2/4) := by
  have ht : |t| ≤ t^2/4+1 := by nlinarith [sq_nonneg (|t|-2),sq_abs t]
  have he : |t| ≤ Real.exp (t^2/4+1) := by have hh := Real.add_one_le_exp (t^2/4+1);linarith
  have hfirst : |t| *Real.exp (-t^2/2) ≤ Real.exp 1*Real.exp (-t^2/4) := by
    calc
      _ ≤ Real.exp (t^2/4+1)*Real.exp (-t^2/2) := mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
      _ = _ := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
  have hsecond : M*Real.exp (-t^2/2) ≤ M*Real.exp (-t^2/4) := by
    apply mul_le_mul_of_nonneg_left _ hM
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg t]
  nlinarith

lemma bound_DW (t : ℝ) {z : ℂ} {M : ℝ} (hM : 0≤M) (hz : ‖z‖≤M) :
    ‖DW t z‖ ≤ 2*Real.exp (M^2)*(Real.exp 1+M)*Real.exp (-t^2/4) := by
  have htz : ‖(t:ℂ)+z‖ ≤ |t|+M :=
    (norm_add_le _ _).trans (by simpa only [Complex.norm_real,Real.norm_eq_abs] using add_le_add (le_refl |t|) hz)
  calc
    ‖DW t z‖ = 2*‖(t:ℂ)+z‖*‖W t z‖ := by simp [DW,norm_mul]
    _ ≤ 2*(|t|+M)*(Real.exp (M^2)*Real.exp (-t^2/2)) := by
      gcongr
      exact bound_W t hM hz
    _ = 2*Real.exp (M^2)*((|t|+M)*Real.exp (-t^2/2)) := by ring
    _ ≤ 2*Real.exp (M^2)*((Real.exp 1+M)*Real.exp (-t^2/4)) := by
      exact mul_le_mul_of_nonneg_left (absorb_linear t hM) (by positivity)
    _ = _ := by ring

abbrev V := EuclideanSpace ℝ (Fin 1)
lemma norm_sq (t : V) : ‖t‖^2 = (t 0)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq]
lemma gauss_integrable {b : ℝ} (hb : 0<b) :
    Integrable (fun t : V => Real.exp (-b*(t 0)^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := V) (b := (b:ℂ)) (by simpa using hb) 0 (0:V)).norm
  convert h using 1
  ext t
  simp [Complex.norm_exp, ←Complex.ofReal_pow, norm_sq]

lemma gauss_memLp {b : ℝ} (hb : 0<b) :
    MemLp (fun t : V => Real.exp (-b*(t 0)^2)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  convert gauss_integrable (b:=2*b) (by positivity) using 1
  ext t
  rw [←Real.exp_nat_mul]
  congr 1
  ring
lemma weighted_integrable (g : V → ℂ) (hg : MemLp g 2 volume) {b : ℝ} (hb : 0<b) :
    Integrable (fun t : V => Real.exp (-b*(t 0)^2)*‖g t‖) := by
  exact (gauss_memLp hb).integrable_mul hg.norm
def B (g : V → ℂ) (z : ℂ) : ℂ := ∫ t : V, W (t 0) z * star (g t)

lemma weighted_div (g : V → ℂ) (hg : MemLp g 2 volume) {b : ℝ} (hb : 0<b) :
    Integrable (fun t : V => Real.exp (-(t 0)^2/b)*‖g t‖) := by
  convert weighted_integrable g hg (b:=1/b) (by positivity) using 1
  ext t
  congr 2
  ring

lemma measurable_F (g : V → ℂ) (hg : MemLp g 2 volume) (z : ℂ) :
    AEStronglyMeasurable (fun t : V => W (t 0) z*star (g t)) volume := by
  have h : Continuous (fun t : V => W (t 0) z) := by unfold W;fun_prop
  exact h.aestronglyMeasurable.mul hg.aestronglyMeasurable.star

lemma integrable_F (g : V → ℂ) (hg : MemLp g 2 volume) (z : ℂ) :
    Integrable (fun t : V => W (t 0) z*star (g t)) volume := by
  apply Integrable.mono' ((weighted_div g hg (b:=2) (by norm_num)).const_mul (Real.exp (‖z‖^2)))
    (measurable_F g hg z)
  filter_upwards [] with t
  simp only [norm_mul,norm_star]
  calc
    _ ≤ (Real.exp (‖z‖^2)*Real.exp (-(t 0)^2/2))*‖g t‖ :=
      mul_le_mul_of_nonneg_right (bound_W _ (norm_nonneg z) le_rfl) (norm_nonneg _)
    _ = _ := by ring

lemma entire_B (g : V → ℂ) (hg : MemLp g 2 volume) : Differentiable ℂ (B g) := by
  intro z₀
  let M : ℝ := ‖z₀‖+1
  let C : ℝ := 2*Real.exp (M^2)*(Real.exp 1+M)
  have hM : 0≤M := by dsimp[M];positivity
  have hbound (z : ℂ) (hz : z ∈ Metric.ball z₀ 1) : ‖z‖≤M := by
    have hdist : ‖z-z₀‖<1 := by simpa [dist_eq_norm] using hz
    have h := norm_le_norm_sub_add z z₀
    dsimp [M]
    linarith
  have hmeasD : AEStronglyMeasurable (fun t : V => DW (t 0) z₀*star (g t)) volume := by
    have h : Continuous (fun t : V => DW (t 0) z₀) := by unfold DW W;fun_prop
    exact h.aestronglyMeasurable.mul hg.aestronglyMeasurable.star
  have hdom : Integrable (fun t : V => C*(Real.exp (-(t 0)^2/4)*‖g t‖)) volume :=
    (weighted_div g hg (b:=4) (by norm_num)).const_mul C
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=fun z (t:V) => W (t 0) z*star (g t))
    (F':=fun z (t:V) => DW (t 0) z*star (g t))
    (bound:=fun t : V => C*(Real.exp (-(t 0)^2/4)*‖g t‖))
    (Metric.ball_mem_nhds z₀ (by norm_num : (0:ℝ)<1))
    (Filter.Eventually.of_forall (measurable_F g hg))
    (integrable_F g hg z₀) hmeasD ?_ hdom ?_
  · exact hderiv.2.differentiableAt
  · filter_upwards [] with t
    intro z hz
    simp only [norm_mul,norm_star]
    calc
      _ ≤ (2*Real.exp (M^2)*(Real.exp 1+M)*Real.exp (-(t 0)^2/4))*‖g t‖ :=
        mul_le_mul_of_nonneg_right (bound_DW _ hM (hbound z hz)) (norm_nonneg _)
      _ = _ := by dsimp[C];ring
  · filter_upwards [] with t
    intro z hz
    exact (deriv_W (t 0) z).mul_const (star (g t))
def fV (t : V) : ℂ := W (t 0) 0
def tx (z : ℂ) : V := EuclideanSpace.single 0 z.re
def tf (z : ℂ) : V := EuclideanSpace.single 0 (z.im/Real.pi)

lemma exponent_identity (t : ℝ) (z : ℂ) :
    -((t+z.re:ℝ):ℂ)^2 + ((-2*(t+z.re)*z.im:ℝ):ℂ)*Complex.I =
      -(z.im:ℂ)^2-((t:ℂ)+z)^2 := by
  apply Complex.ext <;>
    simp [pow_two,Complex.mul_re,Complex.mul_im] <;> ring

lemma stft_B (g : V → ℂ) (z : ℂ) :
    stft fV g (tx z) (tf z) = Complex.exp (-(z.im:ℂ)^2)*B g z := by
  unfold stft
  rw [←integral_add_right_eq_self (fun t : V => fV t * (starRingEnd ℂ) (g (t-tx z)) *
    Complex.exp (((-(2*Real.pi*inner ℝ t (tf z)):ℝ):ℂ)*Complex.I)) (tx z)]
  rw [B,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  have hin : inner ℝ (t+tx z) (tf z) = (t 0+z.re)*(z.im/Real.pi) := by
    simp [tf,tx,EuclideanSpace.inner_single_right,mul_comm]
  simp only [add_sub_cancel_right,starRingEnd_apply, fV,W,add_zero]
  have ht : (t+tx z) 0 = t 0+z.re := by simp [tx]
  rw [ht,hin]
  have hphase : -(2*Real.pi*((t 0+z.re)*(z.im/Real.pi))) = -2*(t 0+z.re)*z.im := by
    field_simp
  rw [hphase]
  calc
    Complex.exp (-((t 0+z.re:ℝ):ℂ)^2)*star (g t)*
        Complex.exp (((-2*(t 0+z.re)*z.im:ℝ):ℂ)*Complex.I) =
      Complex.exp (-((t 0+z.re:ℝ):ℂ)^2+
        (((-2*(t 0+z.re)*z.im:ℝ):ℂ)*Complex.I))*star (g t) := by
          rw [Complex.exp_add];ring
    _ = Complex.exp (-(z.im:ℂ)^2)*
        (Complex.exp (-((t 0:ℂ)+z)^2)*star (g t)) := by
      rw [exponent_identity,sub_eq_add_neg,Complex.exp_add];ring

lemma norm_stft_B (g : V → ℂ) (z : ℂ) :
    ‖stft fV g (tx z) (tf z)‖ = Real.exp (-z.im^2)*‖B g z‖ := by
  rw [stft_B,norm_mul,Complex.norm_exp]
  congr 2
  simp [pow_two]

lemma outside {z : ℂ} (hz : ‖z‖=1) :
    (1/(2*(Real.pi+1)))^2 < ‖tx z‖^2+‖tf z‖^2 := by
  have hp := Real.pi_pos
  have hnorm : z.re^2+z.im^2=1 := by
    have h := congrArg (fun x : ℝ => x^2) hz
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    nlinarith
  simp only [tx,tf,PiLp.norm_single,Real.norm_eq_abs,sq_abs]
  have hφ : z.im^2=Real.pi^2*(z.im/Real.pi)^2 := by field_simp
  have hscale : (Real.pi+1)^2*(1/(2*(Real.pi+1)))^2 = 1/4 := by field_simp;ring
  have hc0 : 0≤(Real.pi+1)^2-1 := by nlinarith
  have hc1 : 0≤(Real.pi+1)^2-Real.pi^2 := by nlinarith
  by_contra! h
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (Real.pi+1))
  have hh0 := mul_nonneg hc0 (sq_nonneg z.re)
  have hh1 := mul_nonneg hc1 (sq_nonneg (z.im/Real.pi))
  nlinarith

lemma max_obstruction (g : V → ℂ) (hB : Differentiable ℂ (B g))
    {K : ℕ} (hK : Real.exp 1 < (K:ℝ))
    (hsmall : ∀ x ω : V, (1/(2*(Real.pi+1)))^2 < ‖x‖^2+‖ω‖^2 →
      ‖stft fV g x ω‖ < ‖B g 0‖/K) : False := by
  obtain ⟨z,hz,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm Metric.isBounded_ball
    (show (Metric.ball (0:ℂ) 1).Nonempty from ⟨0,by simp⟩) hB.diffContOnCl
  have hz1 : ‖z‖=1 := by
    have hh := Metric.frontier_ball_subset_sphere hz
    simpa [Metric.mem_sphere] using hh
  have hmax : ‖B g 0‖≤‖B g z‖ := hm (subset_closure (Metric.mem_ball_self (by norm_num : (0:ℝ)<1)))
  have h := hsmall (tx z) (tf z) (outside hz1)
  rw [norm_stft_B] at h
  have hzim : z.im^2≤1 := by
    have hh := sq_le_sq₀ (abs_nonneg z.im) (by norm_num : (0:ℝ)≤1) |>.mpr
      (by simpa [hz1] using Complex.abs_im_le_norm z)
    simpa using hh
  have hexp : Real.exp (z.im^2)≤Real.exp 1 := Real.exp_le_exp.mpr hzim
  have hmul := mul_lt_mul_of_pos_left h (Real.exp_pos (z.im^2))
  have hcancel : Real.exp (z.im^2)*(Real.exp (-z.im^2)*‖B g z‖)=‖B g z‖ := by
    rw [←mul_assoc,←Real.exp_add];simp
  rw [hcancel] at hmul
  have hKr : 0<(K:ℝ) := lt_trans (Real.exp_pos 1) hK
  have hle : Real.exp (z.im^2)*(‖B g 0‖/(K:ℝ))≤‖B g 0‖ := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hKr).mpr
    nlinarith [norm_nonneg (B g 0)]
  exact (not_lt_of_ge hle) (lt_of_le_of_lt hmax hmul)

lemma fV_memLp : MemLp fV 2 volume := by
  apply (memLp_norm_iff (f:=fV) (by unfold fV W;fun_prop)).mp
  have heq : (fun t : V => ‖fV t‖) = (fun t : V => Real.exp (-(t 0)^2)) := by
    funext t
    simp [fV,norm_W]
  rw [heq]
  simpa using gauss_memLp (b:=1) (by norm_num)

lemma fV_ne_zero : ¬ (fV =ᵐ[volume] 0) := by
  intro h
  obtain ⟨t,ht⟩ := h.exists
  exact (Complex.exp_ne_zero _) ht

end STFT293820

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293820.main) := by
  intro H
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp 1)
  have hKpos : 0<K := by
    have h : 0<(K:ℝ) := (Real.exp_pos 1).trans hK
    exact_mod_cast h
  let R : ℝ := 1/(2*(Real.pi+1))
  have hR : 0<R := by dsimp[R];positivity
  obtain ⟨g,hg,hs⟩ := H 1 STFT293820.fV STFT293820.fV_memLp STFT293820.fV_ne_zero K hKpos R hR
  apply STFT293820.max_obstruction g (STFT293820.entire_B g hg) hK
  intro x ω hout
  simpa only [R,STFT293820.B,STFT293820.fV,starRingEnd_apply] using hs x ω hout
