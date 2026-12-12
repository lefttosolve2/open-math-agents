import OMAStatements.S_mo_388583

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex
-- uses note #829412

namespace OMA.S_mo_388583
open Polynomial Filter
noncomputable section

lemma even_degree (m : ℕ) (e f d : ℂ) (hd : d ≠ 0) :
    (evenPoly m e f d).natDegree = 3*m ∧ (evenPoly m e f d).coeff (3*m) = d := by
  have hl (x : ℂ) : (linearProd m x).Monic :=
    monic_prod_of_monic (Finset.range m) (fun j => X - C ((j : ℂ) + 1 + x)) fun _ _ => monic_X_sub_C _
  have hr (x : ℂ) : (rhsProd (2*m) e f x).Monic :=
    (monic_X_sub_C (f+x/2)).mul ((monic_X_sub_C (e+x/2)).pow (2*m))
  have hdeg (x y : ℂ) :
      IsMonicOfDegree (linearProd m x * rhsProd (2*m) e f y) (3*m + 1) := by
    refine ⟨?_, (hl x).mul (hr y)⟩
    rw [natDegree_mul (hl x).ne_zero (hr y).ne_zero, linearProd, rhsProd,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _),
      natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _)), natDegree_pow]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have hc (x y : ℂ) :
      (linearProd m x * rhsProd (2*m) e f y).coeff (3*m) =
        (∑ j ∈ Finset.range m, -((j : ℂ) + 1)) - m*x - (f+y/2) - 2*m*(e+y/2) := by
    have heq := (hl x).nextCoeff_mul (hr y)
    rw [nextCoeff, (hdeg x y).natDegree_eq, if_neg (by omega), Nat.add_sub_cancel] at heq
    rw [heq, linearProd, Monic.nextCoeff_prod _ _ (fun _ _ => monic_X_sub_C _),
      rhsProd, Monic.nextCoeff_mul (monic_X_sub_C _) ((monic_X_sub_C _).pow _),
      Monic.nextCoeff_pow (monic_X_sub_C _)]
    simp only [nextCoeff_X_sub_C, neg_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hcoeff : (evenPoly m e f d).coeff (3*m) = d := by
    rw [evenPoly, coeff_sub, hc, hc]
    ring
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hcoeff]; exact hd), hcoeff⟩
  exact Nat.le_of_lt_succ ((hdeg d (-d)).natDegree_sub_lt (by omega) (hdeg (-d) d))


lemma uniform_taylor (f : ℂ → ℂ) (hf : Differentiable ℂ f) (R : ℝ) (hR : 0 < R) :
    TendstoUniformlyOn (trunc f) f atTop (Metric.closedBall (0 : ℂ) R) := by
  have H := hf.hasFPowerSeriesOnBall 0 (R := 1) one_pos
  let r : NNReal := ⟨R + 1, by positivity⟩
  have hr : R < (r : ℝ) := lt_add_one R
  have hu := H.tendstoUniformlyOn' (r' := r) ENNReal.coe_lt_top
  convert hu.mono (Metric.closedBall_subset_ball hr) using 1
  funext n z
  simp only [trunc, sub_zero, FormalMultilinearSeries.partialSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDeriv_eq_iteratedFDeriv, ← H.factorial_smul 1 j, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr j.factorial_ne_zero), mul_comm]
  simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] using
    ((cauchyPowerSeries f 0 (1 : NNReal) j).map_smul_univ (fun _ => z) (fun _ => 1)).symm


open Filter Metric
open scoped Topology

/-- The minimum modulus principle in the form needed below. -/
private lemma stable_has_zero {p : ℂ → ℂ} (hp : Differentiable ℂ p)
    (z : ℂ) {r : ℝ} (hr : 0 < r) (hmin : ∀ w ∈ sphere z r, ‖p z‖ < ‖p w‖) :
    ∃ w ∈ closedBall z r, p w = 0 := by
  by_contra! h
  have hi : DifferentiableOn ℂ (fun w => (p w)⁻¹) (closedBall z r) :=
    hp.differentiableOn.inv h
  have hz : z ∈ closedBall z r := mem_closedBall_self hr.le
  obtain ⟨w,hw,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_closedBall
    ⟨z,hz⟩ (isClosed_closedBall.diffContOnCl_iff.mpr hi)
  rw [frontier_closedBall z hr.ne'] at hw
  rw [closure_closedBall] at hmax
  have hle : ‖(p z)⁻¹‖ ≤ ‖(p w)⁻¹‖ := hmax hz
  rw [norm_inv, norm_inv] at hle
  exact (not_lt.mpr hle) ((inv_lt_inv₀ (norm_pos_iff.mpr (h w (sphere_subset_closedBall hw)))
    (norm_pos_iff.mpr (h z hz))).mpr (hmin w hw))

/-- The zeros of a locally uniform limit of entire functions are the limits of
zeros of the approximants, with an explicit condition for the zero function. -/
lemma root_stability (f : ℂ → ℂ) (g : ℕ → ℂ → ℂ) (hf : Differentiable ℂ f)
    (hg : ∀ n, Differentiable ℂ (g n))
    (hu : ∀ R : ℝ, 0 < R → TendstoUniformlyOn g f atTop (Metric.closedBall (0 : ℂ) R))
    (hzero : (∀ z, f z = 0) → ∀ n z, g n z = 0) :
    ∀ z : ℂ, f z = 0 ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ w : ℂ, dist w z < ε ∧ g n w = 0 := by
  intro z
  have hc (r : ℝ) (hr : 0 < r) : TendstoUniformlyOn g f atTop (closedBall z r) :=
    (hu (r + dist z 0) (add_pos_of_pos_of_nonneg hr dist_nonneg)).mono
      (closedBall_subset_closedBall' le_rfl)
  constructor
  · intro hz ε hε
    have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
    rcases (ha z (Set.mem_univ z)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z) h
      exact Eventually.of_forall fun n =>
        ⟨z, by simpa using hε, hzero (fun w => he (Set.mem_univ w)) n z⟩
    obtain ⟨δ,hδ,hne⟩ := Metric.mem_nhdsWithin_iff.mp h
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hε hδ)
    have hn (w : ℂ) (hw : w ∈ sphere z r) : f w ≠ 0 := by
      have hd : dist w z = r := mem_sphere.mp hw
      exact hne ⟨mem_ball.mpr (hd.trans_lt (lt_min_iff.mp hr').2),
        show w ≠ z from dist_pos.mp (hd.symm ▸ hr)⟩
    obtain ⟨x,hx,hmin⟩ := (isCompact_sphere z r).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr hr.le) hf.continuous.norm.continuousOn
    have hxpos := norm_pos_iff.mpr (hn x hx)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hc r hr) _ (half_pos hxpos)] with n hu'
    have hc₀ := hu' z (mem_closedBall_self hr.le)
    rw [hz, dist_zero_left] at hc₀
    have hbd (w : ℂ) (hw : w ∈ sphere z r) : ‖g n z‖ < ‖g n w‖ := by
      have hs := hu' w (sphere_subset_closedBall hw)
      have ht := dist_triangle (f w) (g n w) 0
      rw [dist_zero_right, dist_zero_right] at ht
      have hl : ‖f x‖ ≤ ‖f w‖ := hmin hw
      linarith
    obtain ⟨w,hw,hwg⟩ := stable_has_zero (hg n) z hr hbd
    exact ⟨w, (mem_closedBall.mp hw).trans_lt (lt_min_iff.mp hr').1, hwg⟩
  · intro h
    by_contra hz
    have hp := half_pos (norm_pos_iff.mpr hz)
    obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hf.continuous.continuousAt (x := z)) _ hp
    obtain ⟨n,⟨w,hw,hwg⟩,hu'⟩ := ((h r hr).and
      (Metric.tendstoUniformlyOn_iff.mp (hc r hr) _ hp)).exists
    have hs := hu' w (mem_closedBall.mpr hw.le)
    rw [hwg, dist_zero_right] at hs
    have ht := dist_triangle (f z) (f w) 0
    rw [dist_zero_right, dist_zero_right, dist_comm (f z)] at ht
    linarith [hr' hw]


private lemma entire (n : ℕ) (d e f : ℂ) : Differentiable ℂ (residual n d e f) := by
  have inv (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
      Differentiable ℂ (fun z => (Complex.Gamma (g z))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp hg
  have ha := inv (fun z => 1 - z + d) (by fun_prop)
  have hb := inv (fun z => 1 - z - d + n/2) (by fun_prop)
  have hc := inv (fun z => 1 - z - d) (by fun_prop)
  have hd := inv (fun z => 1 - z + d + n/2) (by fun_prop)
  exact (((rhsProd n e f (-d)).differentiable.mul ha).mul hb).sub
    (((rhsProd n e f d).differentiable.mul hc).mul hd)

private lemma trunc_zero (f : ℂ → ℂ) (h : ∀ z, f z = 0) : ∀ n z, trunc f n z = 0 := by
  have hz : ∀ j, iteratedDeriv j f = fun _ => 0 := by
    intro j
    induction j with
    | zero => rw [iteratedDeriv_zero]; exact funext h
    | succ j ih => rw [iteratedDeriv_succ, ih]; ext; simp
  intro n z
  simp [trunc, hz]

private lemma cleared (n : ℕ) (d e f z : ℂ) (h : admissible n d e f z) :
    solves n d e f z ↔
      (rhsProd n e f (-d)).eval z * Complex.Gamma (1-z-d) * Complex.Gamma (1-z+d+n/2) =
      (rhsProd n e f d).eval z * Complex.Gamma (1-z+d) * Complex.Gamma (1-z-d+n/2) := by
  obtain ⟨_,h₂,h₃,_,hf,he⟩ := h
  have hx := Complex.Gamma_ne_zero h₂
  have hy := Complex.Gamma_ne_zero h₃
  unfold solves
  simp only [rhsProd, eval_mul, eval_pow, eval_sub, eval_X, eval_C, neg_div, ← sub_eq_add_neg]
  rw [div_pow, ← mul_div_assoc, div_div, div_eq_div_iff (mul_ne_zero hx hy) (mul_ne_zero (pow_ne_zero n he) hf)]
  simp only [mul_assoc, mul_comm, mul_left_comm]

private lemma solution_entire (n : ℕ) (d e f z : ℂ) (h : admissible n d e f z) :
    solves n d e f z ↔ residual n d e f z = 0 := by
  rw [cleared n d e f z h, residual, sub_eq_zero]
  obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := h
  have hx := Complex.Gamma_ne_zero h₁
  have hy := Complex.Gamma_ne_zero h₂
  have hu := Complex.Gamma_ne_zero h₃
  have hv := Complex.Gamma_ne_zero h₄
  simp only [mul_assoc, ← div_eq_mul_inv, div_div]
  rw [div_eq_div_iff (mul_ne_zero hy hu) (mul_ne_zero hx hv)]

private lemma shift (m : ℕ) (d z : ℂ) (h : regular (1-z+d)) :
    Complex.Gamma (1-z+d + m) = Complex.Gamma (1-z+d) * (-1)^m *
      (linearProd m d).eval z := by
  induction m with
  | zero => simp [linearProd]
  | succ m ih =>
    have hp : 1-z+d+(m:ℂ) ≠ 0 := by
      intro hc
      exact h m (eq_neg_of_add_eq_zero_left hc)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hp, ih, pow_succ]
    unfold linearProd
    rw [Finset.prod_range_succ, eval_mul, eval_sub, eval_X, eval_C]
    ring

private lemma even_case (m : ℕ) (d e f z : ℂ) (h : admissible (2*m) d e f z) :
    solves (2*m) d e f z ↔ (evenPoly m e f d).eval z = 0 := by
  rw [cleared (2*m) d e f z h, evenPoly, eval_sub, eval_mul, eval_mul, sub_eq_zero]
  have hm : ((↑(2*m) : ℂ) / 2) = m := by push_cast; ring
  have hp := shift m d z h.2.1
  have hn := shift m (-d) z (by simpa only [sub_eq_add_neg] using h.1)
  rw [← sub_eq_add_neg] at hn
  rw [hm, hp, hn]
  have h₁ := Complex.Gamma_ne_zero h.1
  have h₂ := Complex.Gamma_ne_zero h.2.1
  field_simp



end
end OMA.S_mo_388583

open OMA.S_mo_388583

theorem OMA.solution : type_of% @OMA.S_mo_388583.main := by
  intro d e f _
  constructor
  · intro n _ z hz
    rw [solution_entire n d e f z hz]
    have ha := entire n d e f
    exact root_stability _ _ ha (fun j => by unfold trunc; fun_prop)
      (uniform_taylor _ ha) (trunc_zero _) z
  · intro m _
    exact ⟨fun z hz => even_case m d e f z hz, even_degree m e f d⟩
