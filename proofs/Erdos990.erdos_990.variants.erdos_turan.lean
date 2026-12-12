import FormalConjectures.ErdosProblems.«990»
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.PoissonSummation

namespace E990

section
open Polynomial Finset
open scoped Real

theorem twoLe (f : ℂ[X]) (h₀ : f.coeff 0 ≠ 0) (hd : 0 < f.natDegree) : 2 ≤ Erdos990.M f := by
  classical
  have hf : f ≠ 0 := fun h ↦ by simp [h] at h₀
  have ha := norm_pos_iff.mpr h₀; have hb := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf)
  have hsub : ({0, f.natDegree} : Finset ℕ) ⊆ range (f.natDegree + 1) := fun i hi ↦ by
    rcases mem_insert.mp hi with rfl | hi
    · simp
    · rw [mem_singleton.mp hi]; simp
  have hsum : ‖f.coeff 0‖ + ‖f.leadingCoeff‖ ≤ ∑ i ∈ range (f.natDegree + 1), ‖f.coeff i‖ := by
    simpa only [sum_insert (by simpa using hd.ne : 0 ∉ ({f.natDegree} : Finset ℕ)), sum_singleton, coeff_natDegree] using
      sum_le_sum_of_subset_of_nonneg (f := fun i ↦ ‖f.coeff i‖) hsub fun _ _ _ ↦ norm_nonneg _
  have hg : 2 * Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖) ≤ ‖f.coeff 0‖ + ‖f.leadingCoeff‖ :=
    by nlinarith only [Real.sq_sqrt (mul_nonneg ha.le hb.le), sq_nonneg (‖f.coeff 0‖ - ‖f.leadingCoeff‖),
      Real.sqrt_nonneg (‖f.coeff 0‖ * ‖f.leadingCoeff‖), ha, hb,
      sq_nonneg (‖f.coeff 0‖ + ‖f.leadingCoeff‖ - 2 * Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖))]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos ha hb))).mpr (hg.trans hsum)

noncomputable section

def ang (z : ℂ) : ℝ := if z.arg < 0 then z.arg + 2 * π else z.arg

theorem angRng (z : ℂ) : ang z / (2 * π) ∈ Set.Ico 0 1 := by
  have hp : 0 < 2 * π := by positivity
  have ha := Complex.neg_pi_lt_arg z; have hb := Complex.arg_le_pi z
  unfold ang; split <;> constructor
  all_goals first | apply div_nonneg _ hp.le | apply (div_lt_one hp).2
  all_goals linarith [Real.pi_pos]

theorem phs (z : ℂ) : fourier 1 ((ang z / (2 * π) : ℝ) : AddCircle (1 : ℝ)) = Complex.exp (z.arg * Complex.I) := by
  rw [fourier_coe_apply]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [show 2 * (π : ℂ) * Complex.I * 1 * ((ang z : ℂ) / (2 * π)) / 1 = (ang z : ℂ) * Complex.I by field_simp]
  unfold ang; split
  · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rfl

theorem rad (w u : ℂ) (r : ℝ) (hr : 0 ≤ r) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) :
    Real.sqrt r * ‖1 - w * star u‖ ≤ ‖w - r • u‖ := by
  have hunit : star u * u = 1 := by change (starRingEnd ℂ) u * u = 1; simp [Complex.conj_mul', hu]
  have he := congrArg norm (by rw [sub_mul, one_mul, mul_assoc, hunit, mul_one] : (1 - w * star u) * u = u - w)
  rw [norm_mul, hu, mul_one, norm_sub_rev u w] at he; rw [he]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
  rw [mul_pow, Real.sq_sqrt hr, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hw, hu]
  nlinarith [sq_nonneg (r - 1)]

theorem angs (f : ℂ[X]) (h₀ : f.coeff 0 ≠ 0) :
    ∃ x : Fin f.natDegree → ℝ, (∀ i, x i ∈ Set.Ico 0 1) ∧
      (∀ α β : ℝ, Erdos990.rootArgCount f (Set.Icc α β) =
        (univ.filter fun i ↦ x i ∈ Set.Icc (α / (2 * π)) (β / (2 * π))).card) ∧
      ∀ w : ℂ, ‖w‖ = 1 → ∏ i, ‖1 - w * star (fourier 1 ((x i : ℝ) : AddCircle (1 : ℝ)))‖ ≤ Erdos990.M f := by
  classical
  have sf := IsAlgClosed.splits f
  let e : Fin f.natDegree ≃ f.roots := (Fintype.equivFinOfCardEq (by simpa using sf.natDegree_eq_card_roots.symm)).symm
  let z (i : Fin f.natDegree) : ℂ := e i
  have hr : univ.val.map z = f.roots :=
    (show univ.val.map z = (univ.map e.toEmbedding).val.map fun i : f.roots ↦ (i : ℂ) by rw [map_val, Multiset.map_map]; rfl).trans
      (by rw [map_univ_equiv, Multiset.map_univ_coe])
  let x (i : Fin f.natDegree) := ang (z i) / (2 * π)
  refine ⟨x, fun i ↦ angRng (z i), fun α β ↦ ?_, fun w hw ↦ ?_⟩
  · unfold Erdos990.rootArgCount; rw [← hr, Multiset.countP_map]
    simp only [card, filter_val, x, ang, Set.mem_Icc, div_le_div_iff_of_pos_right (show 0 < 2 * π by positivity)]
  · have hp i : Real.sqrt ‖z i‖ * ‖1 - w * star (fourier 1 ((x i : ℝ) : AddCircle (1 : ℝ)))‖ ≤ ‖w - z i‖ := by
      dsimp only [x]; rw [phs]
      simpa only [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I] using
        rad w (Complex.exp ((z i).arg * Complex.I)) ‖z i‖ (norm_nonneg _) hw (by simp)
    have hpr := prod_le_prod (s := (univ : Finset (Fin f.natDegree)))
      (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) fun i _ ↦ hp i
    rw [prod_mul_distrib] at hpr
    have hev (t : ℂ) : ‖f.eval t‖ = ‖f.leadingCoeff‖ * ∏ i, ‖t - z i‖ := by
      rw [sf.eval_eq_prod_roots, ← hr, Multiset.map_map, norm_mul]; change _ * ‖∏ i, (t - z i)‖ = _; rw [norm_prod]
    have hz : ‖f.coeff 0‖ = ‖f.leadingCoeff‖ * ∏ i, ‖z i‖ := by simpa [coeff_zero_eq_eval_zero] using hev 0
    have hl : 0 < ‖f.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr fun he ↦ by simp [he] at h₀)
    have hdn : 0 < Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖) := Real.sqrt_pos.2 (mul_pos (norm_pos_iff.2 h₀) hl)
    have hdf : Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖) = ‖f.leadingCoeff‖ * ∏ i, Real.sqrt ‖z i‖ := by
      rw [hz, show ‖f.leadingCoeff‖ * (∏ i, ‖z i‖) * ‖f.leadingCoeff‖ = ‖f.leadingCoeff‖ ^ 2 * ∏ i, ‖z i‖ by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le, Real.sqrt_prod _ fun _ _ ↦ norm_nonneg _]
    have hs : ‖f.eval w‖ ≤ ∑ i ∈ range (f.natDegree + 1), ‖f.coeff i‖ := by
      rw [eval_eq_sum_range]; simpa [norm_mul, norm_pow, hw] using norm_sum_le (range (f.natDegree + 1)) fun i ↦ f.coeff i * w ^ i
    apply (le_div_iff₀ hdn).2; rw [hdf]
    calc _ = ‖f.leadingCoeff‖ * ((∏ i, Real.sqrt ‖z i‖) * ∏ i, ‖1 - w * star (fourier 1 ((x i : ℝ) : AddCircle (1 : ℝ)))‖) := by ring
      _ ≤ ‖f.leadingCoeff‖ * ∏ i, ‖w - z i‖ := mul_le_mul_of_nonneg_left hpr hl.le
      _ ≤ _ := (hev w).symm.le.trans hs

end
end

section
open Finset Complex Metric Polynomial
open scoped Real

theorem rotFac {k : ℕ} (hk : 0 < k) {s : ℂ} (hs : s ≠ 0) :
    ∏ ζ ∈ nthRootsFinset k (1 : ℂ), (1 - s * ζ) = 1 - s ^ k := by
  classical
  have hp := Complex.isPrimitiveRoot_exp k hk.ne'
  have ev := congrArg (Polynomial.eval s⁻¹) (X_pow_sub_one_eq_prod hk hp)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at ev
  calc _ = ∏ ζ ∈ nthRootsFinset k (1 : ℂ), s * (s⁻¹ - ζ) := prod_congr rfl fun ζ _ ↦ by rw [mul_sub, mul_inv_cancel₀ hs]
    _ = s ^ k * ((s⁻¹) ^ k - 1) := by rw [prod_mul_distrib, prod_const, hp.card_nthRootsFinset, ← ev]
    _ = _ := by rw [inv_pow, mul_sub, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]

theorem rotCap {n k : ℕ} (hk : 0 < k) (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    {M : ℝ} (cap : ∀ w : ℂ, ‖w‖ = 1 → ∏ i, ‖1 - w * v i‖ ≤ M) (z : ℂ) (hz : ‖z‖ = 1) :
    ∏ i, ‖1 - z * v i ^ k‖ ≤ M ^ k := by
  classical
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hk
  have hw1 : ‖w‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 (by rw [← norm_pow, hw, hz])
  let R := nthRootsFinset k (1 : ℂ)
  have cR : R.card = k := (Complex.isPrimitiveRoot_exp k hk.ne').card_nthRootsFinset
  have uR {ζ} (hζ : ζ ∈ R) : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1
    (by rw [← norm_pow, (mem_nthRootsFinset hk _).mp hζ, norm_one])
  calc _ = ∏ i : Fin n, ∏ ζ ∈ R, ‖1 - (w * ζ) * v i‖ := prod_congr rfl fun i _ ↦ by
        have hwi : w * v i ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_mul, hw1, hv, mul_one]; exact one_ne_zero)
        rw [← norm_prod, ← hw, ← mul_pow, ← rotFac hk hwi]
        congr 1; exact prod_congr rfl fun _ _ ↦ by ring
    _ = ∏ ζ ∈ R, ∏ i, ‖1 - (w * ζ) * v i‖ := prod_comm
    _ ≤ ∏ _ζ ∈ R, M := prod_le_prod (fun _ _ ↦ prod_nonneg fun _ _ ↦ norm_nonneg _) fun ζ hζ ↦
        cap (w * ζ) (by rw [norm_mul, hw1, uR hζ, mul_one])
    _ = M ^ k := by rw [prod_const, cR]

theorem logDeriv (F : ℂ → ℂ) {D : ℂ} {C : ℝ} (hC : 0 < C) (diff : DifferentiableOn ℂ F (ball 0 1))
    (der : HasDerivAt F D 0) (zero : F 0 = 0) (cap : ∀ z ∈ ball 0 1, (F z).re ≤ C) : ‖D‖ ≤ 2 * C := by
  let g := fun z ↦ F z / (2 * (C : ℂ) - F z)
  have den {z} (hz : z ∈ ball 0 1) : 2 * (C : ℂ) - F z ≠ 0 := fun h ↦ by
    have eq := congrArg Complex.re (sub_eq_zero.mp h); simp at eq; linarith [cap z hz]
  have dg : DifferentiableOn ℂ g (ball 0 1) := diff.div (diff.const_sub _) fun _ hz ↦ den hz
  have maps : Set.MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun z hz ↦ by
    have hn : ‖F z‖ ≤ ‖2 * (C : ℂ) - F z‖ := by
      rw [← sq_le_sq₀ (by positivity) (by positivity)]
      have b := cap z hz
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, mul_re, re_ofNat, ofReal_re,
        im_ofNat, zero_mul, sub_zero, sub_im, mul_im, ofReal_im, mul_zero, add_zero, zero_sub]
      nlinarith
    simpa [g, zero, norm_div] using div_le_one_of_le₀ hn (norm_nonneg _)
  have d0 : HasDerivAt g (D / (2 * (C : ℂ))) 0 := by
    have h := der.div (der.const_sub (2 * (C : ℂ))) (den (by simp))
    change HasDerivAt (F / (fun z ↦ 2 * (C : ℂ) - F z)) _ 0
    have cne : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    rwa [show (D * (2 * (C : ℂ) - F 0) - F 0 * -D) / (2 * (C : ℂ) - F 0) ^ 2 = D / (2 * (C : ℂ)) by rw [zero]; field_simp [cne]; ring] at h
  have h := Complex.norm_deriv_le_one_of_mapsTo_ball dg maps (by norm_num)
  rw [d0.deriv, norm_div, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC] at h
  exact (div_le_one (by positivity)).mp h

theorem powSum {n k : ℕ} (hk : 0 < k) (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ = 1) {M : ℝ} (hM : 1 < M)
    (cap : ∀ w : ℂ, ‖w‖ = 1 → ∏ i, ‖1 - w * v i‖ ≤ M) : ‖∑ i, v i ^ k‖ ≤ k * (2 * Real.log M) := by
  classical
  let u := fun i ↦ v i ^ k; let F := fun z : ℂ ↦ ∑ i, Complex.log (1 - z * u i)
  have hu : ∀ i, ‖u i‖ = 1 := fun i ↦ by simp [u, norm_pow, hv]
  have cut i z (hz : z ∈ ball 0 1) : 1 - z * u i ∈ Complex.slitPlane := Or.inl <| by
    simp only [sub_re, one_re]; have h := Complex.re_le_norm (z * u i); rw [norm_mul, hu, mul_one] at h
    linarith [mem_ball_zero_iff.mp hz]
  have hd (i : Fin n) (z : ℂ) : HasDerivAt (fun t : ℂ ↦ 1 - t * u i) (-u i) z := by
    simpa using ((hasDerivAt_id z).mul_const (u i)).const_sub 1
  have hF : DifferentiableOn ℂ F (ball 0 1) :=
    DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.clog (fun z _ ↦ (hd i z).differentiableAt.differentiableWithinAt) (cut i)
  have hder : HasDerivAt F (∑ i, -u i) 0 := HasDerivAt.fun_sum fun i _ ↦ by simpa using (hd i 0).clog (cut i 0 (by simp))
  have hcap z (hz : z ∈ ball 0 1) : (F z).re ≤ k * Real.log M := by
    have inn : ‖∏ i, (1 - z * u i)‖ ≤ M ^ k := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
        (f := fun t : ℂ ↦ ∏ i, (1 - t * u i)) (Differentiable.diffContOnCl (by fun_prop)) (fun t ht ↦ ?_) (subset_closure hz)
      rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at ht
      simpa [norm_prod] using rotCap hk v hv cap t ht
    have ps i : 0 < ‖1 - z * u i‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (cut i z hz))
    rw [norm_prod] at inn
    simpa only [F, Complex.re_sum, Complex.log_re, ← Real.log_prod fun i _ ↦ (ps i).ne', Real.log_pow] using
      Real.log_le_log (prod_pos fun i _ ↦ ps i) inn
  have h := logDeriv F (C := k * Real.log M) (mul_pos (by exact_mod_cast hk) (Real.log_pos hM)) hF hder (by simp [F]) hcap
  rw [sum_neg_distrib, norm_neg] at h; exact h.trans_eq (by ring)

theorem fModes {n : ℕ} (x : Fin n → ℝ) {M : ℝ} (hM : 1 < M)
    (cap : ∀ w : ℂ, ‖w‖ = 1 → ∏ i, ‖1 - w * star (fourier 1 ((x i : ℝ) : AddCircle (1 : ℝ)))‖ ≤ M)
    (k : ℕ) (hk : 0 < k) : ‖∑ i, fourier (k : ℤ) ((x i : ℝ) : AddCircle (1 : ℝ))‖ ≤ (k : ℝ) * (2 * Real.log M) := by
  let v := fun i ↦ star (fourier 1 ((x i : ℝ) : AddCircle (1 : ℝ)))
  have h := powSum hk v (fun i ↦ by rw [show v i = _ from rfl, norm_star]; exact Circle.norm_coe _) hM cap
  have eq i : v i ^ k = star (fourier (k : ℤ) ((x i : ℝ) : AddCircle (1 : ℝ))) := by simp [v, fourier_apply, AddCircle.toCircle_nsmul]
  simpa only [eq, ← star_sum, norm_star] using h

end

section
open Real Set MeasureTheory Complex
open scoped Convolution FourierTransform

noncomputable def bx (a b : ℝ) : ℝ → ℝ := (Icc a b).indicator 1
theorem bx_nn (a b x : ℝ) : 0 ≤ bx a b x := by by_cases h : x ∈ Icc a b <;> simp [bx, h]
theorem bx_int (a b : ℝ) : Integrable (bx a b) := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
theorem bx_cmp (a b : ℝ) : HasCompactSupport (bx a b) := HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_indicator_subset ..)
theorem bx_ms {a b : ℝ} (h : a ≤ b) : ∫ t, bx a b t = b - a := by rw [bx, integral_indicator_one measurableSet_Icc, volume_real_Icc_of_le h]

noncomputable def tn (h : ℝ) := bx 0 h ⋆ bx 0 h

theorem tn_eq (h x : ℝ) : tn h x = max (min h x - max 0 (x - h)) 0 := by
  change (∫ y, bx 0 h y * bx 0 h (x - y)) = _
  have e (y : ℝ) : bx 0 h y * bx 0 h (x - y) = bx (max 0 (x - h)) (min h x) y := by
    have m : y ∈ Icc (max 0 (x - h)) (min h x) ↔ y ∈ Icc 0 h ∧ x - y ∈ Icc 0 h := by
      simp only [mem_Icc, max_le_iff, le_min_iff]; constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> constructor <;> constructor <;> linarith
    by_cases p : y ∈ Icc 0 h <;> by_cases q : x - y ∈ Icc 0 h <;> simp [bx, m, p, q]
  simp_rw [e, bx]; rw [integral_indicator_one measurableSet_Icc, volume_real_Icc]

theorem tn_supp (h : ℝ) : Function.support (tn h) ⊆ Icc 0 (2 * h) := fun x hx ↦ by
  by_contra out; change tn h x ≠ 0 at hx; rw [tn_eq] at hx; apply hx; apply max_eq_right
  simp only [mem_Icc, not_and_or, not_le] at out
  rcases out with hn | hn <;> [linarith [min_le_right h x, le_max_left 0 (x - h)]; linarith [min_le_left h x, le_max_right 0 (x - h)]]

noncomputable def mj (a b h : ℝ) := tn h ⋆ bx (a - 2 * h) b
theorem mj_cmp (a b h : ℝ) : HasCompactSupport (mj a b h) := ((bx_cmp 0 h).convolution _ (bx_cmp 0 h)).convolution _ (bx_cmp ..)
theorem mj_cnt (a b h : ℝ) : Continuous (mj a b h) := by
  have htc : Continuous (tn h) := by simp_rw [funext (tn_eq h)]; fun_prop
  exact ((bx_cmp 0 h).convolution _ (bx_cmp 0 h)).continuous_convolution_left _ htc (bx_int ..).locallyIntegrable
theorem mj_nn (a b h x : ℝ) : 0 ≤ mj a b h x :=
  integral_nonneg fun y ↦ by change 0 ≤ tn h y * bx (a - 2 * h) b (x - y); rw [tn_eq]; exact mul_nonneg (le_max_right ..) (bx_nn ..)

theorem mj_eq {a b h x : ℝ} (hh : 0 ≤ h) (hx : x ∈ Icc a b) : mj a b h x = h ^ 2 := by
  have tm : ∫ x, tn h x = h ^ 2 := by
    rw [tn, integral_convolution _ (bx_int ..) (bx_int ..), bx_ms hh]
    change (h - 0) * (h - 0) = h ^ 2; ring
  rw [← tm]; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change tn h y * bx (a - 2 * h) b (x - y) = tn h y
  by_cases e : tn h y = 0
  · simp [e]
  · obtain ⟨hy, hy'⟩ := tn_supp h (show y ∈ Function.support (tn h) from e)
    simp [bx, show x - y ∈ Icc (a - 2 * h) b from ⟨by linarith [hx.1], by linarith [hx.2]⟩]

theorem castConv (f g : ℝ → ℝ) (x : ℝ) :
    ((f ⋆ g) x : ℂ) = ((fun y ↦ (f y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y ↦ (g y : ℂ))) x := by
  change ((∫ y, f y * g (x - y) : ℝ) : ℂ) = ∫ y, (f y : ℂ) * (g (x - y) : ℂ)
  rw [← integral_complex_ofReal]; simp

noncomputable def cbx (a b x : ℝ) : ℂ := bx a b x

theorem mj_ft (a b h ξ : ℝ) : 𝓕 (fun x ↦ (mj a b h x : ℂ)) ξ = (𝓕 (cbx 0 h) ξ) ^ 2 * 𝓕 (cbx (a - 2 * h) b) ξ := by
  have hi : Integrable (fun x ↦ (tn h x : ℂ)) := ((bx_int 0 h).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (bx_int 0 h)).ofReal
  have hb1 : Integrable (cbx (a - 2 * h) b) := (bx_int (a - 2 * h) b).ofReal
  have hb0 : Integrable (cbx 0 h) := (bx_int 0 h).ofReal
  have e1 : (fun x ↦ (mj a b h x : ℂ)) = (fun x ↦ (tn h x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] cbx (a - 2 * h) b := funext fun _ ↦ castConv _ _ _
  have e2 : (fun x ↦ (tn h x : ℂ)) = cbx 0 h ⋆[ContinuousLinearMap.mul ℂ ℂ] cbx 0 h := funext fun _ ↦ castConv _ _ _
  rw [e1, Real.fourier_mul_convolution_eq hi hb1 ξ, e2, Real.fourier_mul_convolution_eq hb0 hb0 ξ, sq]

theorem cbx_f {a b : ℝ} (ab : a ≤ b) (ξ : ℝ) :
    𝓕 (cbx a b) ξ = ∫ t in a..b, Complex.exp (((-2 * π * ξ : ℝ) : ℂ) * Complex.I * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le ab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases m : t ∈ Icc a b
  · simp only [cbx, bx, indicator_of_mem m, Pi.one_apply, ofReal_one, smul_eq_mul, mul_one]; congr 1; push_cast; ring
  · simp [cbx, bx, m]

theorem cbx_0 {a b : ℝ} (ab : a ≤ b) : 𝓕 (cbx a b) 0 = (b - a : ℝ) := by rw [cbx_f ab]; simp

theorem bx_dec {a b ξ : ℝ} (ab : a ≤ b) (nz : ξ ≠ 0) : ‖𝓕 (cbx a b) ξ‖ ≤ 1 / |ξ| := by
  let c : ℂ := ((-2 * π * ξ : ℝ) : ℂ) * Complex.I
  have nc : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (by exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) nz) Complex.I_ne_zero
  have u (t : ℝ) : ‖Complex.exp (c * t)‖ = 1 := by simp [c, Complex.norm_exp, mul_re, mul_im]
  rw [cbx_f ab, integral_exp_mul_complex nc, norm_div]
  calc _ ≤ 2 / ‖c‖ := div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [u, u]; norm_num)) (norm_nonneg _)
    _ ≤ _ := by
      simp only [c, norm_mul, Complex.norm_real, norm_eq_abs, abs_neg, abs_of_pos pi_pos, Complex.norm_I, mul_one]
      rw [div_le_div_iff₀ (by positivity) (abs_pos.mpr nz), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), one_mul]
      nlinarith [mul_nonneg (show 0 ≤ π - 1 by linarith [pi_gt_three]) (abs_nonneg ξ)]

theorem mj_zero {a b h : ℝ} (ab : a ≤ b) (hh : 0 ≤ h) :
    𝓕 (fun x ↦ (mj a b h x : ℂ)) 0 = ((h ^ 2 * (b - a + 2 * h) : ℝ) : ℂ) := by
  rw [mj_ft, cbx_0 hh, cbx_0 (by linarith : a - 2 * h ≤ b)]; push_cast; ring

theorem mj_bds {a b h ξ : ℝ} (ab : a ≤ b) (hh : 0 ≤ h) (nz : ξ ≠ 0) :
    ‖𝓕 (fun x ↦ (mj a b h x : ℂ)) ξ‖ ≤ min (h ^ 2 / |ξ|) (1 / |ξ| ^ 3) := by
  rw [mj_ft, norm_mul, norm_pow]
  have A := bx_dec (show a - 2 * h ≤ b by linarith) nz; have H := bx_dec hh nz
  have H' : ‖𝓕 (cbx 0 h) ξ‖ ≤ h := by
    calc ‖𝓕 (cbx 0 h) ξ‖ ≤ 1 * |h - 0| := by
          rw [cbx_f hh]
          exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by simp [Complex.norm_exp, mul_re, mul_im]
      _ = h := by rw [one_mul, sub_zero, abs_of_nonneg hh]
  have p := abs_pos.mpr nz; apply le_min
  · convert mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) H' 2) A (norm_nonneg _) (sq_nonneg h) using 1; ring
  · convert mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) H 2) A (norm_nonneg _) (sq_nonneg _) using 1; ring

end

section
open Finset

noncomputable def wt (m : ℕ) (k : ℤ) : ℝ := min ((1 / (m : ℝ)) ^ 2 / |(k : ℝ)|) (1 / |(k : ℝ)| ^ 3)

theorem wt_bd (m : ℕ) (hm : 0 < m) :
    Summable (wt m) ∧ Summable (fun k : ℤ ↦ |(k : ℝ)| * wt m k) ∧ (∑' k : ℤ, |(k : ℝ)| * wt m k) ≤ 4 * (1 / (m : ℝ)) := by
  let h := 1 / (m : ℝ); let F (k : ℤ) := |(k : ℝ)| * wt m k; let g (n : ℕ) := F ((n : ℤ) + 1)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have gw (n : ℕ) : g n = ((n : ℝ) + 1) * min (h ^ 2 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1) ^ 3) := by
    simp [g, F, wt, h, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  have hg (n : ℕ) : 0 ≤ g n := by rw [gw]; positivity
  have hd (n : ℕ) : g n ≤ h ^ 2 := by rw [gw]; exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by field_simp)
  have tl' (j : ℕ) : g (m + j) ≤ 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + j + 1) := by
    rw [gw, Nat.cast_add]; have hv : 0 < (m : ℝ) + j := by positivity
    generalize (m : ℝ) + j = v at hv ⊢; have hv' : 0 < v + 1 := by positivity
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hv'.le).trans (by field_simp; nlinarith [sq_nonneg v])
  have tl (l : ℕ) : ∑ j ∈ range l, g (m + j) ≤ h - 1 / ((m : ℝ) + l) := by
    induction l with
    | zero => simp [h]
    | succ l ih => rw [sum_range_succ]; push_cast; rw [← add_assoc (m : ℝ)]; linarith [tl' l]
  have pt (n : ℕ) : ∑ j ∈ range n, g j ≤ 2 * h := by
    calc _ ≤ ∑ j ∈ range (m + n), g j := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ hg _
      _ = (∑ j ∈ range m, g j) + ∑ j ∈ range n, g (m + j) := sum_range_add g _ _
      _ ≤ (∑ _ ∈ range m, h ^ 2) + (h - 1 / ((m : ℝ) + n)) := add_le_add (sum_le_sum fun j _ ↦ hd j) (tl n)
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        rw [show (m : ℝ) * h ^ 2 = h by dsimp [h]; field_simp]; linarith [show 0 ≤ 1 / ((m : ℝ) + n) by positivity]
  have hs : Summable g := summable_of_sum_range_le hg pt
  have hts := Real.tsum_le_of_sum_range_le hg pt
  have hng (j : ℤ) : F (-j) = F j := by simp [F, wt]
  have hs' : Summable (fun n : ℕ ↦ F (-((n : ℤ) + 1))) := by simpa only [hng] using hs
  have hF : Summable F := Summable.of_add_one_of_neg_add_one hs hs'
  refine ⟨Summable.of_nonneg_of_le (fun k ↦ by unfold wt; positivity) (fun k ↦ ?_) hF, hF, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [F, wt]
    · exact le_mul_of_one_le_left (by unfold wt; positivity) (by exact_mod_cast Int.one_le_abs hk)
  · change (∑' k, F k) ≤ 4 * h; rw [tsum_of_add_one_of_neg_add_one hs hs']
    simp only [hng, show F 0 = 0 by simp [F], add_zero]; change (∑' n, g n) + (∑' n, g n) ≤ 4 * h; linarith

end

section
open Asymptotics Filter Function MeasureTheory
open scoped FourierTransform Topology

theorem zOff (f : C(ℝ, ℂ)) (hf : HasCompactSupport f) : (f : ℝ → ℂ) =ᶠ[cocompact ℝ] (fun _ ↦ 0) := by
  have z := hasCompactSupport_iff_eventuallyEq.mp hf; rwa [coclosedCompact_eq_cocompact] at z

theorem ser (f : C(ℝ, ℂ)) (hf : HasCompactSupport f) (hs : Summable fun n : ℤ ↦ 𝓕 (f : ℝ → ℂ) (n : ℝ)) (x : ℝ) :
    HasSum (fun n : ℤ ↦ 𝓕 (f : ℝ → ℂ) (n : ℝ) * fourier n (x : UnitAddCircle)) (∑' k : ℤ, f (x + k)) := by
  have dc : (f : ℝ → ℂ) =O[cocompact ℝ] fun x : ℝ ↦ |x| ^ (-(2 : ℝ)) :=
    (isBigO_congr (zOff f hf) .rfl).mpr (isBigO_zero _ _)
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable f.continuous (by norm_num : (1 : ℝ) < 2) dc hs]
  exact (Summable.of_norm (by simpa only [norm_mul, show ∀ n : ℤ, ‖fourier n (x : UnitAddCircle)‖ = 1 from fun _ ↦ Circle.norm_coe _, mul_one] using hs.norm)).hasSum

theorem trLe (f : C(ℝ, ℂ)) (hf : HasCompactSupport f) (nn : ∀ y, 0 ≤ (f y).re) (x : ℝ) (j : ℤ) :
    (f (x + j)).re ≤ (∑' k : ℤ, f (x + k)).re := by
  have zz := zOff (f.comp ⟨Homeomorph.addLeft x, (Homeomorph.addLeft x).continuous⟩) (hf.comp_homeomorph (Homeomorph.addLeft x))
  have t : Summable fun n : ℤ ↦ f (x + n) := summable_of_hasFiniteSupport (zz.comp_tendsto Int.tendsto_coe_cofinite)
  rw [Complex.re_tsum t]; exact (Complex.reCLM.hasSum t.hasSum).summable.le_tsum j fun k _ ↦ nn (x + k)

end

section
open Finset Set Complex
open scoped FourierTransform ComplexConjugate Classical

theorem zModes {n : ℕ} (x : Fin n → ℝ) {L : ℝ} (ct : ∀ k : ℕ, 0 < k → ‖∑ i, fourier (k : ℤ) ((x i : ℝ) : UnitAddCircle)‖ ≤ k * L)
    {k : ℤ} (nz : k ≠ 0) : ‖∑ i, fourier k ((x i : ℝ) : UnitAddCircle)‖ ≤ |(k : ℝ)| * L := by
  cases k with
  | ofNat k => exact (by simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.abs_cast] using ct k (Nat.pos_of_ne_zero fun h ↦ nz (by subst h; rfl)))
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega]
    simpa only [fourier_neg, ← map_sum, norm_conj, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast] using ct (k + 1) (by omega)

theorem est {n : ℕ} (x : Fin n → ℝ) {L a b : ℝ} (hL : 0 ≤ L) (ab : a ≤ b)
    (ct : ∀ k : ℕ, 0 < k → ‖∑ i, fourier (k : ℤ) ((x i : ℝ) : UnitAddCircle)‖ ≤ k * L) {m : ℕ} (hm : 0 < m) :
    (1 / (m : ℝ)) ^ 2 * ((univ.filter fun i ↦ x i ∈ Icc a b).card : ℝ) ≤ (n : ℝ) * (1 / (m : ℝ)) ^ 2 * (b - a + 2 * (1 / (m : ℝ))) + 4 * (1 / (m : ℝ)) * L := by
  let h := 1 / (m : ℝ); have hh : 0 ≤ h := by dsimp [h]; positivity
  obtain ⟨hB, wB, cap⟩ := wt_bd m hm
  let f : C(ℝ, ℂ) := ⟨fun t ↦ (mj a b h t : ℂ), continuous_ofReal.comp (mj_cnt a b h)⟩
  have fc : HasCompactSupport f := (mj_cmp a b h).comp_left (by simp : ((0 : ℝ) : ℂ) = 0)
  have fn (t : ℝ) : 0 ≤ (f t).re := mj_nn ..
  let c (k : ℤ) := 𝓕 (f : ℝ → ℂ) (k : ℝ); let E (k : ℤ) := ∑ i, fourier k ((x i : ℝ) : UnitAddCircle)
  have c0 : c 0 = ((h ^ 2 * (b - a + 2 * h) : ℝ) : ℂ) := by simpa only [c, f, ContinuousMap.coe_mk, Int.cast_zero] using mj_zero ab hh
  have bd (k : ℤ) (nz : k ≠ 0) : ‖c k‖ ≤ wt m k := mj_bds ab hh (by exact_mod_cast nz : (k : ℝ) ≠ 0)
  have cs : Summable c := Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (f := fun k ↦ wt m k + if k = 0 then ‖c 0‖ else 0)
    (fun k ↦ by
      by_cases eq : k = 0
      · subst k; simp [show (0 : ℝ) ≤ wt m 0 by unfold wt; positivity]
      · simpa [eq] using bd k eq)
    (hB.add (hasSum_ite_eq 0 _).summable))
  let V (i : Fin n) := ∑' k : ℤ, f (x i + k)
  have sums : HasSum (fun k ↦ c k * E k) (∑ i, V i) := by
    simpa only [c, E, mul_sum] using hasSum_sum (s := univ) fun i _ ↦ ser f fc cs (x i)
  have ex := sums.sub (hasSum_ite_eq (0 : ℤ) (c 0 * E 0))
  have cmp (k : ℤ) : (c k * E k - if k = 0 then c 0 * E 0 else 0).re ≤ (|(k : ℝ)| * wt m k) * L := by
    by_cases nz : k = 0
    · simp [nz]
    rw [if_neg nz, sub_zero]
    calc _ ≤ ‖c k * E k‖ := (le_abs_self _).trans (abs_re_le_norm _)
      _ = ‖c k‖ * ‖E k‖ := norm_mul _ _
      _ ≤ wt m k * (|(k : ℝ)| * L) := mul_le_mul (bd k nz) (zModes x ct nz) (norm_nonneg _) (by unfold wt; positivity)
      _ = _ := by ring
  have err := hasSum_le cmp (reCLM.hasSum ex) (wB.hasSum.mul_right L)
  have Ez : E 0 = (n : ℂ) := by simp [E]
  change ((∑ i, V i) - c 0 * E 0).re ≤ (∑' k : ℤ, |(k : ℝ)| * wt m k) * L at err
  rw [c0, Ez] at err
  simp only [sub_re, mul_re, natCast_re, natCast_im, ofReal_re, ofReal_im, zero_mul, sub_zero, re_sum] at err
  have cut : h ^ 2 * ((univ.filter fun i ↦ x i ∈ Icc a b).card : ℝ) ≤ ∑ i, (V i).re := by
    rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases ins : x i ∈ Icc a b
    · simp only [if_pos ins, Nat.cast_one, mul_one]
      have lo := trLe f fc fn (x i) 0; rw [Int.cast_zero, add_zero] at lo
      change mj a b h (x i) ≤ _ at lo; rwa [mj_eq hh ins] at lo
    · simpa [ins, V] using (fn _).trans (trLe f fc fn (x i) 0)
  change h ^ 2 * ((univ.filter fun i ↦ x i ∈ Icc a b).card : ℝ) ≤ (n : ℝ) * h ^ 2 * (b - a + 2 * h) + 4 * h * L
  linarith [mul_le_mul_of_nonneg_right cap hL]

theorem upp {n : ℕ} (x : Fin n → ℝ) {L a b : ℝ} (hn : 0 < n) (hL : 0 < L) (ab : a ≤ b)
    (ct : ∀ k : ℕ, 0 < k → ‖∑ i, fourier (k : ℤ) ((x i : ℝ) : UnitAddCircle)‖ ≤ k * L) :
    ((univ.filter fun i ↦ x i ∈ Icc a b).card : ℝ) ≤ (b - a) * n + 10 * Real.sqrt (n * L) := by
  let K : ℝ := (univ.filter fun i ↦ x i ∈ Icc a b).card
  have kn : K ≤ n := by dsimp [K]; exact_mod_cast (card_filter_le univ fun i ↦ x i ∈ Icc a b).trans_eq (Fintype.card_fin n)
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases sm : (n : ℝ) ≤ L
  · have := (Real.le_sqrt np.le (mul_nonneg np.le hL.le)).mpr (by nlinarith [mul_le_mul_of_nonneg_left sm np.le])
    change K ≤ _; linarith [mul_nonneg (sub_nonneg.mpr ab) np.le]
  let t := Real.sqrt (n / L); have ts : t ^ 2 = (n : ℝ) / L := Real.sq_sqrt (div_nonneg np.le hL.le)
  have tp : 0 < t := Real.sqrt_pos.mpr (div_pos np hL)
  have ni : (n : ℝ) = L * t ^ 2 := by rw [ts]; field_simp
  have t1 : 1 ≤ t := by have h1 : 1 ≤ (n : ℝ) / L := (le_div_iff₀ hL).mpr (by linarith); nlinarith
  let m := ⌈t⌉₊; have tlo : t ≤ m := Nat.le_ceil t; have mp : 0 < m := by exact_mod_cast tp.trans_le tlo
  have mup : (m : ℝ) ≤ 2 * t := by linarith [show (m : ℝ) < t + 1 from Nat.ceil_lt_add_one tp.le]
  let h := 1 / (m : ℝ); have hp : 0 < h := one_div_pos.mpr (by exact_mod_cast mp)
  have es := est x hL.le ab ct mp; change h ^ 2 * K ≤ (n : ℝ) * h ^ 2 * (b - a + 2 * h) + 4 * h * L at es
  have mh : (m : ℝ) * h = 1 := by dsimp [h]; field_simp
  have lo : K ≤ (n : ℝ) * (b - a) + 2 * n * h + 4 * m * L :=
    le_of_mul_le_mul_left (es.trans_eq (by linear_combination -4 * h * L * mh)) (sq_pos_of_pos hp)
  have fst : (n : ℝ) * h ≤ L * t := by
    change (n : ℝ) * (1 / (m : ℝ)) ≤ L * t; rw [mul_one_div, div_le_iff₀ (by exact_mod_cast mp : (0 : ℝ) < m), ni]
    nlinarith [mul_le_mul_of_nonneg_left tlo (mul_nonneg hL.le tp.le)]
  have eq : Real.sqrt (n * L) = L * t := by rw [ni, show L * t ^ 2 * L = (L * t) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hL.le tp.le)]
  change K ≤ _; rw [eq]; nlinarith [mul_le_mul_of_nonneg_right mup hL.le]

theorem disc {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) (hx : ∀ i, 0 ≤ x i ∧ x i < 1) {L : ℝ} (hL : 0 < L)
    (ct : ∀ k : ℕ, 0 < k → ‖∑ i, fourier (k : ℤ) ((x i : ℝ) : UnitAddCircle)‖ ≤ k * L)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |((univ.filter fun i ↦ x i ∈ Icc a b).card : ℝ) - (b - a) * n| ≤ 20 * Real.sqrt (n * L) := by
  let cnt (u v : ℝ) := (univ.filter fun i ↦ x i ∈ Icc u v).card
  have cov : n ≤ cnt 0 a + cnt a b + cnt b 1 := by
    change n ≤ (univ.filter _).card + (univ.filter _).card + (univ.filter _).card
    simp only [card_filter, ← sum_add_distrib]
    exact (by simp : n = ∑ _i : Fin n, 1).trans_le <| sum_le_sum fun i _ ↦ by
      obtain ⟨lo, hi⟩ := hx i
      by_cases h : x i ≤ a
      · simp only [if_pos (show x i ∈ Icc 0 a from ⟨lo, h⟩)]; omega
      · by_cases h' : x i ≤ b
        · simp only [if_pos (show x i ∈ Icc a b from ⟨le_of_not_ge h, h'⟩)]; omega
        · simp only [if_pos (show x i ∈ Icc b 1 from ⟨le_of_not_ge h', hi.le⟩)]; omega
  have up u v (huv : u ≤ v) : (cnt u v : ℝ) ≤ (v - u) * n + 10 * Real.sqrt (n * L) := upp x hn hL huv ct
  have cov' : (n : ℝ) ≤ (cnt 0 a : ℝ) + cnt a b + cnt b 1 := by exact_mod_cast cov
  change |(cnt a b : ℝ) - (b - a) * n| ≤ _
  exact abs_le.mpr ⟨by linarith [up 0 a ha, up b 1 hb], by linarith [up a b hab, Real.sqrt_nonneg ((n : ℝ) * L)]⟩

end
end E990

open scoped Real in
theorem OMA.solution : type_of% @Erdos990.erdos_990.variants.erdos_turan := by
  classical
  refine ⟨20 * Real.sqrt 2, fun f h₀ α β hα hαβ hβ ↦ ?_⟩
  obtain ⟨x, hx, cnt, cap⟩ := E990.angs f h₀; rw [cnt]
  by_cases hn : 0 < f.natDegree
  · have hp : 0 < 2 * π := by positivity
    have hM : 1 < Erdos990.M f := lt_of_lt_of_le (by norm_num) (E990.twoLe f h₀ hn)
    have h := E990.disc x hn hx (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.log_pos hM))
      (E990.fModes x hM cap) (α / (2 * π)) (β / (2 * π)) (div_nonneg hα hp.le)
      (div_le_div_of_nonneg_right hαβ hp.le) ((div_le_one hp).2 hβ)
    rw [← sub_div] at h
    exact h.trans_eq (by rw [show (f.natDegree : ℝ) * (2 * Real.log (Erdos990.M f)) = 2 * ((f.natDegree : ℝ) * Real.log (Erdos990.M f)) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc])
  · have hz : f.natDegree = 0 := by omega
    have : IsEmpty (Fin f.natDegree) := hz ▸ Fin.isEmpty'
    simp [hz]
