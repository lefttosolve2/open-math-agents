import OMAReductions.R_oeis_a335319_R1
import Mathlib

open scoped BigOperators
open MeasureTheory Set

namespace A335319

theorem finite_geometric_remainder {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (K : ℕ) :
    let truncated := ∑ j ∈ Finset.range K, ((1 - x) / 2)^j / 2
    0 ≤ 1 / (1 + x) - truncated ∧
      1 / (1 + x) - truncated ≤ (1 / 2 : ℝ)^K := by
  let r := (1 - x) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hr₁ : r ≤ 1 / 2 := by dsimp [r]; linarith
  have hpos : 0 < 1 + x := by linarith
  have hsum : (∑ j ∈ Finset.range K, r^j / 2) * (1 + x) = 1 - r^K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      dsimp [r]
      ring
  change 0 ≤ 1 / (1 + x) - (∑ j ∈ Finset.range K, r^j / 2) ∧ _
  have heq : 1 / (1 + x) - (∑ j ∈ Finset.range K, r^j / 2) =
      r^K / (1 + x) := by
    apply (eq_div_iff hpos.ne').mpr
    rw [sub_mul, hsum, div_mul_cancel₀ _ hpos.ne']
    ring
  rw [heq]
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ hpos).mpr
  calc
    r^K ≤ (1 / 2 : ℝ)^K := pow_le_pow_left₀ hr hr₁ _
    _ ≤ (1 / 2 : ℝ)^K * (1 + x) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]

theorem gamma_moment (s k : ℕ) :
    (∫ t : ℝ in Ioi 0, t^s * Real.exp (-((k + 1 : ℕ) : ℝ) * t)) =
      (s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (s : ℝ) + 1) (r := ((k + 1 : ℕ) : ℝ)) (by positivity) (by positivity)
  have hg : Real.Gamma ((s : ℝ) + 1) = s.factorial := by
    exact_mod_cast Real.Gamma_nat_eq_factorial s
  rw [hg, add_sub_cancel_right] at h
  rw [← Nat.cast_add_one] at h
  simp only [Real.rpow_natCast, one_div, inv_pow] at h
  rw [div_eq_mul_inv, mul_comm (s.factorial : ℝ)]
  simpa only [neg_mul] using h

noncomputable def gammaWeight (s : ℕ) (t : ℝ) : ℝ :=
  t^s * Real.exp (-t)

theorem gammaWeight_integrable (s : ℕ) :
    IntegrableOn (gammaWeight s) (Ioi (0 : ℝ)) := by
  have h := Real.GammaIntegral_convergent (s := (s : ℝ) + 1) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  change IntegrableOn (fun t : ℝ => t^s * Real.exp (-t)) (Ioi 0)
  simpa only [mul_comm] using h

noncomputable def signedMoment (s k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ)^k * (t^s * Real.exp (-((k + 1 : ℕ) : ℝ) * t))

theorem signedMoment_norm {s k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ‖signedMoment s k t‖ = t^s * Real.exp (-((k + 1 : ℕ) : ℝ) * t) := by
  rw [signedMoment, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity)]

theorem signedMoment_integrable (s k : ℕ) :
    IntegrableOn (signedMoment s k) (Ioi (0 : ℝ)) := by
  refine (gammaWeight_integrable s).mono' (by unfold signedMoment; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [signedMoment_norm ht', gammaWeight]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg ht' _)
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith

theorem signedMoment_tsum (s : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑' k : ℕ, signedMoment s k t) = gammaWeight s t / (1 + Real.exp (-t)) := by
  have hlt : ‖-Real.exp (-t)‖ < 1 := by simp [Real.exp_lt_one_iff, ht]
  have h := (hasSum_geometric_of_norm_lt_one hlt).mul_left (gammaWeight s t)
  convert h.tsum_eq using 1
  · congr 1
    ext k
    unfold signedMoment gammaWeight
    have he : Real.exp (-((k + 1 : ℕ) : ℝ) * t) =
        Real.exp (-t) * Real.exp (-t)^k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [he, show -Real.exp (-t) = (-1) * Real.exp (-t) by ring, mul_pow]
    ring
  · simp [div_eq_mul_inv]

theorem gamma_eta_identity {s : ℕ} (hs : 1 ≤ s) :
    (∫ t : ℝ in Ioi 0, gammaWeight s t / (1 + Real.exp (-t))) =
      (∑' k : ℕ, (-1 : ℝ)^k *
        ((s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1))) := by
  have hnorm (k : ℕ) :
      (∫ t : ℝ in Ioi 0, ‖signedMoment s k t‖) =
        (s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1) := by
    refine (setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
      signedMoment_norm (mem_Ioi.mp ht).le)).trans (gamma_moment s k)
  have hsummable : Summable fun k : ℕ => ∫ t : ℝ in Ioi 0, ‖signedMoment s k t‖ := by
    simp_rw [hnorm, div_eq_mul_inv]
    apply Summable.mul_left
    have hsum : Summable fun k : ℕ => (1 : ℝ) / (k : ℝ)^(s + 1) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    simpa [one_div] using (summable_nat_add_iff 1).mpr hsum
  calc
    _ = ∫ t : ℝ in Ioi 0, ∑' k : ℕ, signedMoment s k t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        (signedMoment_tsum s (mem_Ioi.mp ht)).symm
    _ = ∑' k : ℕ, ∫ t : ℝ in Ioi 0, signedMoment s k t :=
      (integral_tsum_of_summable_integral_norm (signedMoment_integrable s) hsummable).symm
    _ = _ := by
      apply tsum_congr
      intro k
      unfold signedMoment
      rw [integral_const_mul, gamma_moment]

theorem shifted_alternating_sum {g : ℕ → ℝ} (hg : Summable g) (hzero : g 0 = 0) :
    (∑' k : ℕ, (-1 : ℝ)^k * g (k + 1)) =
      (∑' k : ℕ, g k) - 2 * ∑' k : ℕ, g (2 * k) := by
  let e (k : ℕ) := g (2*k)
  let o (k : ℕ) := g (2*k+1)
  have he : Summable e := hg.comp_injective (by intro a b h; omega)
  have ho : Summable o := hg.comp_injective (by
    intro a b h
    change 2*a+1 = 2*b+1 at h
    omega)
  have he' : Summable fun k : ℕ => e (k+1) := (summable_nat_add_iff 1).mpr he
  have hs : (∑' k : ℕ, e (k+1)) = ∑' k : ℕ, e k := by
    simpa [e, hzero] using he.sum_add_tsum_nat_add 1
  let a (k : ℕ) := (-1 : ℝ)^k * g (k+1)
  have hae (k : ℕ) : a (2*k) = o k := by
    simp [a, o, (show Even (2*k) from ⟨k, by omega⟩).neg_one_pow]
  have hao (k : ℕ) : a (2*k+1) = -e (k+1) := by
    simp [a, e, (show Odd (2*k+1) from ⟨k, by omega⟩).neg_one_pow,
      show 2*k+1+1 = 2*(k+1) by omega]
  have ha := tsum_even_add_odd (f := a) (ho.congr (fun k => (hae k).symm))
    (he'.neg.congr (fun k => (hao k).symm))
  simp_rw [hae, hao] at ha
  rw [tsum_neg, hs] at ha
  have htotal := tsum_even_add_odd he ho
  change (∑' k, e k) + (∑' k, o k) = ∑' k, g k at htotal
  change (∑' k, a k) = (∑' k, g k) - 2 * ∑' k, e k
  linarith

theorem gamma_zeta_identity {s : ℕ} (hs : 1 ≤ s) :
    (∫ t : ℝ in Ioi 0, gammaWeight s t / (1 + Real.exp (-t))) =
      (s.factorial : ℝ) * (1 - 2 / (2 : ℝ)^(s+1)) *
        ∑' k : ℕ, 1 / (k : ℝ)^(s+1) := by
  let g (k : ℕ) : ℝ := ((k : ℝ)^(s+1))⁻¹
  have hg : Summable g := Real.summable_nat_pow_inv.mpr (by omega)
  have hzero : g 0 = 0 := by simp [g]
  have hshift : Summable fun k : ℕ => (-1 : ℝ)^k * g (k+1) := by
    apply Summable.of_norm
    have hnorm (k : ℕ) : ‖(-1 : ℝ)^k * g (k+1)‖ = g (k+1) := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (by dsimp [g]; positivity)]
    simp_rw [hnorm]
    exact (summable_nat_add_iff 1).mpr hg
  rw [gamma_eta_identity hs]
  simp_rw [div_eq_mul_inv, one_mul]
  change (∑' k : ℕ, (-1 : ℝ)^k * ((s.factorial : ℝ) * g (k+1))) = _
  simp_rw [mul_left_comm ((-1 : ℝ)^_)]
  rw [hshift.tsum_mul_left, shifted_alternating_sum hg hzero]
  have he (k : ℕ) : g (2*k) = (1 / (2 : ℝ)^(s+1)) * g k := by
    simp [g, Nat.cast_mul, mul_pow, one_div, mul_comm]
  simp_rw [he]
  rw [hg.tsum_mul_left]
  ring

noncomputable def etaPolynomial (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range K, ((1 - x) / 2)^j / 2

theorem etaPolynomial_bounds {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (K : ℕ) :
    0 ≤ etaPolynomial K x ∧ etaPolynomial K x ≤ 1 / (1 + x) ∧
      1 / (1 + x) ≤ etaPolynomial K x + (1 / 2 : ℝ)^K := by
  obtain ⟨hl, hu⟩ := finite_geometric_remainder hx hx₁ K
  change 0 ≤ 1 / (1 + x) - etaPolynomial K x at hl
  change 1 / (1 + x) - etaPolynomial K x ≤ (1 / 2 : ℝ)^K at hu
  refine ⟨?_, by linarith, by linarith⟩
  unfold etaPolynomial
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem gammaWeight_nonneg (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gammaWeight s t :=
  mul_nonneg (pow_nonneg ht _) (Real.exp_pos _).le

theorem weighted_integrable (s : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ 1) :
    IntegrableOn (fun t => gammaWeight s t * f t) (Ioi (0 : ℝ)) := by
  refine (gammaWeight_integrable s).mono' (by unfold gammaWeight; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hw := gammaWeight_nonneg s (mem_Ioi.mp ht).le
  rw [norm_mul, Real.norm_of_nonneg hw]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb t (mem_Ioi.mp ht)) hw

theorem eta_integral_enclosure (s K : ℕ) :
    let low := ∫ t : ℝ in Ioi 0, gammaWeight s t * etaPolynomial K (Real.exp (-t))
    let value := ∫ t : ℝ in Ioi 0, gammaWeight s t / (1 + Real.exp (-t))
    low ≤ value ∧ value ≤ low + (s.factorial : ℝ) * (1 / 2 : ℝ)^K := by
  let f (t : ℝ) := etaPolynomial K (Real.exp (-t))
  let g (t : ℝ) := 1 / (1 + Real.exp (-t))
  have hg (t : ℝ) : 0 ≤ g t ∧ g t ≤ 1 := by
    refine ⟨by dsimp [g]; positivity, ?_⟩
    dsimp [g]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-t)])
  have hf (t : ℝ) (ht : 0 < t) :
      0 ≤ f t ∧ f t ≤ g t ∧ g t ≤ f t + (1 / 2 : ℝ)^K :=
    etaPolynomial_bounds (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)) K
  have hfi := weighted_integrable s (f := f) (by unfold f etaPolynomial; fun_prop)
    (fun t ht => by rw [Real.norm_of_nonneg (hf t ht).1]; exact (hf t ht).2.1.trans (hg t).2)
  have hgi := weighted_integrable s (f := g) (by
    unfold g
    apply continuous_const.div (by fun_prop)
    intro t
    positivity) (fun t _ => by rw [Real.norm_of_nonneg (hg t).1]; exact (hg t).2)
  have hconstant : IntegrableOn (fun t => (1 / 2 : ℝ)^K * gammaWeight s t) (Ioi (0 : ℝ)) :=
    (gammaWeight_integrable s).const_mul _
  have hsum : (∫ t : ℝ in Ioi 0, gammaWeight s t) = s.factorial := by
    unfold gammaWeight
    simpa using gamma_moment s 0
  have hlow : (∫ t : ℝ in Ioi 0, gammaWeight s t * f t) ≤
      ∫ t : ℝ in Ioi 0, gammaWeight s t * g t := by
    apply setIntegral_mono_on hfi hgi measurableSet_Ioi
    intro t ht
    exact mul_le_mul_of_nonneg_left (hf t (mem_Ioi.mp ht)).2.1
      (gammaWeight_nonneg s (mem_Ioi.mp ht).le)
  have hhigh : (∫ t : ℝ in Ioi 0, gammaWeight s t * g t) ≤
      ∫ t : ℝ in Ioi 0, (gammaWeight s t * f t + (1 / 2 : ℝ)^K * gammaWeight s t) := by
    apply setIntegral_mono_on hgi (hfi.add hconstant) measurableSet_Ioi
    intro t ht
    have h := mul_le_mul_of_nonneg_left (hf t (mem_Ioi.mp ht)).2.2
      (gammaWeight_nonneg s (mem_Ioi.mp ht).le)
    change gammaWeight s t * g t ≤
      gammaWeight s t * f t + (1 / 2 : ℝ)^K * gammaWeight s t
    linarith only [h, mul_add (gammaWeight s t) (f t) ((1 / 2 : ℝ)^K)]
  rw [integral_add hfi hconstant, integral_const_mul, hsum, mul_comm ((1 / 2 : ℝ)^K)] at hhigh
  simpa only [f, g, one_div, div_eq_mul_inv, one_mul] using And.intro hlow hhigh

noncomputable def etaCoefficient (j k : ℕ) : ℝ :=
  (-1 : ℝ)^k * (j.choose k : ℝ) / 2^(j+1)

theorem etaPolynomial_expand (K : ℕ) (x : ℝ) :
    etaPolynomial K x =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1), etaCoefficient j k * x^k := by
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow, div_div, ← pow_succ, show 1 - x = -x + 1 by ring, add_pow,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [show -x = (-1)*x by ring, mul_pow, one_pow]
  unfold etaCoefficient
  ring

theorem gamma_exp_pow_integrable (s k : ℕ) :
    IntegrableOn (fun t => gammaWeight s t * Real.exp (-t)^k) (Ioi (0 : ℝ)) := by
  apply weighted_integrable s (by fun_prop)
  intro t ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

theorem gamma_exp_pow_integral (s k : ℕ) :
    (∫ t : ℝ in Ioi 0, gammaWeight s t * Real.exp (-t)^k) =
      (s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1) := by
  refine (setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)).trans (gamma_moment s k)
  unfold gammaWeight
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem eta_integral_eq_finite_sum (s K : ℕ) :
    (∫ t : ℝ in Ioi 0, gammaWeight s t * etaPolynomial K (Real.exp (-t))) =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1),
        etaCoefficient j k * ((s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1)) := by
  have hi (j k : ℕ) : IntegrableOn (fun t => etaCoefficient j k *
      (gammaWeight s t * Real.exp (-t)^k)) (Ioi (0 : ℝ)) :=
    (gamma_exp_pow_integrable s k).const_mul _
  calc
    _ = ∫ t : ℝ in Ioi 0, ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1),
          etaCoefficient j k * (gammaWeight s t * Real.exp (-t)^k) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp_rw [etaPolynomial_expand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun k _ => hi j k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_const_mul, gamma_exp_pow_integral]

noncomputable def etaTruncation (s K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1),
    etaCoefficient j k / ((k + 1 : ℕ) : ℝ)^s

theorem zeta_enclosure {s : ℕ} (hs : 2 ≤ s) (K : ℕ) :
    let scale : ℝ := 1 - 2 / (2 : ℝ)^s
    let low := etaTruncation s K
    low / scale ≤ (∑' k : ℕ, 1 / (k : ℝ)^s) ∧
      (∑' k : ℕ, 1 / (k : ℝ)^s) ≤ (low + (1 / 2 : ℝ)^K) / scale := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s-1, by omega⟩
  let z : ℝ := ∑' k : ℕ, 1 / (k : ℝ)^(r+1)
  let c : ℝ := 1 - 2 / (2 : ℝ)^(r+1)
  have hc : 0 < c := by
    dsimp [c]
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    calc
      (2 : ℝ) < 2 ^ (2 : ℕ) := by norm_num
      _ ≤ 2 ^ (r+1) := pow_le_pow_right₀ (by norm_num) hs
  have h := eta_integral_enclosure r K
  dsimp only at h
  have hfinite : (∫ t : ℝ in Ioi 0, gammaWeight r t * etaPolynomial K (Real.exp (-t))) =
      (r.factorial : ℝ) * etaTruncation (r+1) K := by
    rw [eta_integral_eq_finite_sum, etaTruncation]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hfinite, gamma_zeta_identity (by omega : 1 ≤ r)] at h
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  change etaTruncation (r+1) K / c ≤ z ∧ z ≤ (etaTruncation (r+1) K + _) / c
  constructor
  · apply (div_le_iff₀ hc).mpr
    apply le_of_mul_le_mul_left _ hf
    change (r.factorial : ℝ) * etaTruncation (r+1) K ≤ (r.factorial : ℝ) * (z * c)
    rw [mul_comm z c]
    simpa [z, c, mul_assoc, mul_left_comm] using h.1
  · apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_left _ hf
    change (r.factorial : ℝ) * (z * c) ≤
      (r.factorial : ℝ) * (etaTruncation (r+1) K + (1 / 2 : ℝ)^K)
    rw [mul_comm z c]
    simpa [z, c, mul_add, mul_assoc, mul_left_comm] using h.2

def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

def etaTruncationRat (s K : ℕ) : ℚ :=
  ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1),
    (-1 : ℚ)^k * (fastChoose j k : ℚ) / 2^(j+1) / ((k + 1 : ℕ) : ℚ)^s

theorem etaTruncationRat_cast (s K : ℕ) :
    (etaTruncationRat s K : ℝ) = etaTruncation s K := by
  simp only [etaTruncationRat, etaTruncation, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k hk
  have hkj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [etaCoefficient, fastChoose, if_pos hkj, ← Nat.choose_eq_factorial_div_factorial hkj]

def zetaLower (s K : ℕ) : ℚ :=
  etaTruncationRat s K / (1 - 2 / (2 : ℚ)^s)

def zetaUpper (s K : ℕ) : ℚ :=
  (etaTruncationRat s K + (1 / 2 : ℚ)^K) / (1 - 2 / (2 : ℚ)^s)

theorem zeta_rat_enclosure {s : ℕ} (hs : 2 ≤ s) (K : ℕ) :
    (zetaLower s K : ℝ) ≤ (∑' k : ℕ, 1 / (k : ℝ)^s) ∧
      (∑' k : ℕ, 1 / (k : ℝ)^s) ≤ (zetaUpper s K : ℝ) := by
  simpa only [zetaLower, zetaUpper, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
    Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, etaTruncationRat_cast] using zeta_enclosure hs K

def poweredLower {R : Type*} [DivInvMonoid R] (l u : R) (n : ℤ) : R :=
  (if 0 ≤ n then l else u)^n

def poweredUpper {R : Type*} [DivInvMonoid R] (l u : R) (n : ℤ) : R :=
  (if 0 ≤ n then u else l)^n

theorem powered_interval {l x u : ℝ} (hl : 0 < l) (hlx : l ≤ x) (hxu : x ≤ u) (n : ℤ) :
    0 ≤ poweredLower l u n ∧ poweredLower l u n ≤ x^n ∧ x^n ≤ poweredUpper l u n := by
  have hx : 0 < x := hl.trans_le hlx
  have hu : 0 < u := hx.trans_le hxu
  by_cases hn : 0 ≤ n
  · simp only [poweredLower, poweredUpper, if_pos hn]
    exact ⟨by positivity, zpow_le_zpow_left₀ hn hl.le hlx,
      zpow_le_zpow_left₀ hn hx.le hxu⟩
  · simp only [poweredLower, poweredUpper, if_neg hn]
    have hneg : 0 ≤ -n := by omega
    refine ⟨by positivity, ?_, ?_⟩
    · have h := zpow_le_zpow_left₀ hneg hx.le hxu
      have hi := inv_anti₀ (zpow_pos hx _) h
      simpa only [zpow_neg, inv_inv] using hi
    · have h := zpow_le_zpow_left₀ hneg hl.le hlx
      have hi := inv_anti₀ (zpow_pos hl _) h
      simpa only [zpow_neg, inv_inv] using hi

theorem powered_product_interval {ι : Type*} (S : Finset ι) (l x u : ι → ℝ)
    (n : ι → ℤ) (hl : ∀ i ∈ S, 0 < l i) (hlx : ∀ i ∈ S, l i ≤ x i)
    (hxu : ∀ i ∈ S, x i ≤ u i) :
    (∏ i ∈ S, poweredLower (l i) (u i) (n i)) ≤ (∏ i ∈ S, x i ^ n i) ∧
    (∏ i ∈ S, x i ^ n i) ≤ (∏ i ∈ S, poweredUpper (l i) (u i) (n i)) := by
  have h i hi := powered_interval (hl i hi) (hlx i hi) (hxu i hi) (n i)
  refine ⟨Finset.prod_le_prod (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1),
    Finset.prod_le_prod ?_ (fun i hi => (h i hi).2.2)⟩
  intro i hi
  exact (h i hi).1.trans (h i hi).2.1

def etaWeight (K k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, 2^(K-(j+1)) * fastChoose j k

theorem etaTruncationRat_grouped (s K : ℕ) :
    etaTruncationRat s K =
      ∑ k ∈ Finset.range K,
        (-1 : ℚ)^k * (etaWeight K k : ℚ) / (2^K * ((k + 1 : ℕ) : ℚ)^s) := by
  unfold etaTruncationRat
  calc
    _ = ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (-1 : ℚ)^k * (fastChoose j k : ℚ) / 2^(j+1) / ((k + 1 : ℕ) : ℚ)^s := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_subset
      · exact Finset.range_mono (Finset.mem_range.mp hj)
      · intro k _ hkj
        have hn : ¬ k ≤ j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hkj
        simp [fastChoose, hn]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [etaWeight, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hpow : (2 : ℚ)^K = 2^(K-(j+1))*2^(j+1) := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hj)]
      rw [hpow]
      have h2 : (2 : ℚ)^(K-(j+1)) ≠ 0 := by positivity
      have hk : (((k + 1 : ℕ) : ℚ)^s) ≠ 0 := by positivity
      field_simp

theorem fastChoose_eq_choose (n k : ℕ) : fastChoose n k = n.choose k := by
  by_cases hk : k ≤ n
  · rw [fastChoose, if_pos hk, Nat.choose_eq_factorial_div_factorial hk]
  · rw [fastChoose, if_neg hk, Nat.choose_eq_zero_of_lt (by omega)]

theorem etaWeight_succ (K k : ℕ) :
    etaWeight (K+1) k = 2 * etaWeight K k + K.choose k := by
  unfold etaWeight
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul, fastChoose_eq_choose]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have he : K + 1 - (j + 1) = (K - (j + 1)) + 1 := by
    have := Finset.mem_range.mp hj
    omega
  rw [he, pow_succ]
  ring

theorem choose_prefix_succ (K k : ℕ) :
    (∑ i ∈ Finset.range (k+1), (K+1).choose i) + K.choose k =
      2 * ∑ i ∈ Finset.range (k+1), K.choose i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (f := fun i => (K+1).choose i) (n := k+1),
      Finset.sum_range_succ (f := fun i => K.choose i) (n := k+1), Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega

theorem etaWeight_add_prefix (K k : ℕ) :
    etaWeight K k + (∑ i ∈ Finset.range (k+1), K.choose i) = 2^K := by
  induction K with
  | zero =>
    simp only [etaWeight, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simpa only [Nat.choose_zero_succ, add_zero] using ih
  | succ K ih =>
    rw [etaWeight_succ, pow_succ]
    have h := choose_prefix_succ K k
    omega

theorem etaWeight_eq_sub_prefix (K k : ℕ) :
    etaWeight K k = 2^K - ∑ i ∈ Finset.range (k+1), fastChoose K i := by
  simp_rw [fastChoose_eq_choose]
  have h := etaWeight_add_prefix K k
  omega

def roundedEtaTerm (s scale k weight : ℕ) : ℤ :=
  ((-1 : ℤ)^k * (weight : ℤ) * (scale : ℤ)) / ((k + 1 : ℤ)^s)

def roundedEtaAcc (s K scale : ℕ) : ℕ → ℕ × ℤ
  | 0 => (2^K, 0)
  | k+1 =>
    let previous := roundedEtaAcc s K scale k
    let weight := previous.1 - fastChoose K k
    (weight, previous.2 + roundedEtaTerm s scale k weight)

theorem roundedEtaAcc_spec (s K scale k : ℕ) :
    roundedEtaAcc s K scale k =
      (2^K - ∑ i ∈ Finset.range k, fastChoose K i,
        ∑ i ∈ Finset.range k, roundedEtaTerm s scale i (etaWeight K i)) := by
  induction k with
  | zero => simp [roundedEtaAcc]
  | succ k ih =>
    rw [roundedEtaAcc, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      ← Nat.sub_add_eq, ← Finset.sum_range_succ, ← etaWeight_eq_sub_prefix]

theorem roundedEtaTerm_bounds (s scale k weight : ℕ) :
    let exactTerm := ((-1 : ℚ)^k * (weight : ℚ) * (scale : ℚ)) / ((k + 1 : ℚ)^s)
    (roundedEtaTerm s scale k weight : ℚ) ≤ exactTerm ∧
      exactTerm ≤ (roundedEtaTerm s scale k weight : ℚ) + 1 := by
  dsimp only
  let a : ℤ := (-1 : ℤ)^k * (weight : ℤ) * (scale : ℤ)
  let b : ℤ := (k + 1 : ℤ)^s
  have hb : 0 < b := by dsimp [b]; positivity
  have hcast : ((-1 : ℚ)^k * (weight : ℚ) * (scale : ℚ)) / ((k + 1 : ℚ)^s) =
      (a : ℚ) / (b : ℚ) := by simp [a, b]
  rw [hcast]
  change ((a / b : ℤ) : ℚ) ≤ (a : ℚ) / (b : ℚ) ∧ _
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hbq).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · change (a : ℚ) / (b : ℚ) ≤ ((a / b : ℤ) : ℚ) + 1
    apply (div_le_iff₀ hbq).mpr
    have h := Int.emod_add_mul_ediv a b
    have hm := Int.emod_lt_of_pos a hb
    have hi : a ≤ ((a / b) + 1) * b := by
      rw [add_mul, one_mul, mul_comm (a / b) b]
      omega
    exact_mod_cast hi

theorem roundedEta_bounds (s K scale : ℕ) (hscale : 0 < scale) :
    let den : ℚ := (scale : ℚ) * 2^K
    let low : ℚ := ((roundedEtaAcc s K scale K).2 : ℚ)
    low / den ≤ etaTruncationRat s K ∧
      etaTruncationRat s K ≤ (low + K) / den := by
  dsimp only
  rw [roundedEtaAcc_spec, etaTruncationRat_grouped]
  simp only [Int.cast_sum]
  have hden : 0 < (scale : ℚ) * 2^K := by positivity
  have hsum : (∑ k ∈ Finset.range K, (-1 : ℚ)^k * (etaWeight K k : ℚ) /
          (2^K * ((k + 1 : ℕ) : ℚ)^s)) * ((scale : ℚ) * 2^K) =
        ∑ k ∈ Finset.range K,
          (-1 : ℚ)^k * (etaWeight K k : ℚ) * (scale : ℚ) / ((k + 1 : ℚ)^s) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    have htwo : (2 : ℚ)^K ≠ 0 := by positivity
    have hk : ((k + 1 : ℚ)^s) ≠ 0 := by positivity
    field_simp
  constructor
  · rw [div_le_iff₀ hden, hsum]
    exact Finset.sum_le_sum fun k _ => (roundedEtaTerm_bounds s scale k (etaWeight K k)).1
  · rw [le_div_iff₀ hden, hsum]
    have h := Finset.sum_le_sum (s := Finset.range K) fun k _ =>
      (roundedEtaTerm_bounds s scale k (etaWeight K k)).2
    simpa [Finset.sum_add_distrib] using h

def roundedEtaFast (s K scale : ℕ) : ℕ → ℕ × ℕ × ℤ
  | 0 => (1, 2^K, 0)
  | k+1 =>
    let previous := roundedEtaFast s K scale k
    let weight := previous.2.1 - previous.1
    (previous.1 * (K-k) / (k+1), weight,
      previous.2.2 + roundedEtaTerm s scale k weight)

theorem roundedEtaFast_spec (s K scale k : ℕ) :
    roundedEtaFast s K scale k = (K.choose k, roundedEtaAcc s K scale k) := by
  induction k with
  | zero => simp [roundedEtaFast, roundedEtaAcc]
  | succ k ih =>
    rw [roundedEtaFast, ih, roundedEtaAcc, fastChoose_eq_choose,
      ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

def zetaRoundedLower (s K scale : ℕ) : ℚ :=
    ((roundedEtaFast s K scale K).2.2 : ℚ) /
      ((scale : ℚ) * 2^K * (1 - 2 / (2 : ℚ)^s))

def zetaRoundedUpper (s K scale : ℕ) : ℚ :=
    (((roundedEtaFast s K scale K).2.2 : ℚ) + K + scale) /
      ((scale : ℚ) * 2^K * (1 - 2 / (2 : ℚ)^s))

theorem zeta_rounded_enclosure {s : ℕ} (hs : 2 ≤ s) (K : ℕ)
    {scale : ℕ} (hscale : 0 < scale) :
    (zetaRoundedLower s K scale : ℝ) ≤ (∑' k : ℕ, 1 / (k : ℝ)^s) ∧
      (∑' k : ℕ, 1 / (k : ℝ)^s) ≤ (zetaRoundedUpper s K scale : ℝ) := by
  let c : ℚ := 1 - 2 / (2 : ℚ)^s
  have hc : 0 < c := by
    dsimp [c]
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    calc
      (2 : ℚ) < 2 ^ (2 : ℕ) := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  obtain ⟨hl, hu⟩ := roundedEta_bounds s K scale hscale
  have hlo : zetaRoundedLower s K scale ≤ zetaLower s K := by
    unfold zetaRoundedLower zetaLower
    rw [roundedEtaFast_spec, ← div_div]
    exact div_le_div_of_nonneg_right hl hc.le
  have hhi : zetaUpper s K ≤ zetaRoundedUpper s K scale := by
    unfold zetaUpper zetaRoundedUpper
    rw [roundedEtaFast_spec, ← div_div]
    apply div_le_div_of_nonneg_right _ hc.le
    have hex : (1 / 2 : ℚ)^K = scale / ((scale : ℚ) * 2^K) := by
      have hh : (scale : ℚ) ≠ 0 := by positivity
      have htwo : (2 : ℚ)^K ≠ 0 := by positivity
      rw [div_pow, one_pow]
      field_simp
    rw [hex, add_div]
    exact add_le_add hu le_rfl
  obtain ⟨ha, hb⟩ := zeta_rat_enclosure hs K
  exact ⟨(by exact_mod_cast hlo : (zetaRoundedLower s K scale : ℝ) ≤ zetaLower s K).trans ha,
    hb.trans (by exact_mod_cast hhi)⟩

end A335319
open scoped BigOperators

namespace A335319

def certificatePrecision : ℕ := 10^150

def primesCutoff : Finset ℕ := Nat.primesBelow 128

def exponents : List ℤ :=
  [0,0,1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,
    3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,
    -44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,
    -345,223,826,1146,920,111,-990,-1870]

def exponentAt (s : ℕ) : ℤ := exponents[s]?.getD 0

def primeCorrection (s : ℕ) : ℚ :=
  ∏ p ∈ primesCutoff, (1 - 1 / (p : ℚ)^s)

def initialFactor : ℚ :=
  ∏ p ∈ primesCutoff, (1 + (p : ℚ)/(((p : ℚ)-1)^2*((p : ℚ)+1)))

def smallZetaLower (s : ℕ) : ℚ :=
  zetaRoundedLower s 380 certificatePrecision * primeCorrection s

def smallZetaUpper (s : ℕ) : ℚ :=
  zetaRoundedUpper s 380 certificatePrecision * primeCorrection s

noncomputable def smallZeta (s : ℕ) : ℝ :=
  (∑' n : ℕ, 1 / (n : ℝ)^s) * (primeCorrection s : ℝ)

theorem primeCorrection_pos {s : ℕ} (hs : 2 ≤ s) : 0 < primeCorrection s := by
  apply Finset.prod_pos
  intro p hp
  have hp' : Nat.Prime p := Nat.prime_of_mem_primesBelow hp
  have hple : (1 : ℚ) < p := by exact_mod_cast hp'.one_lt
  apply sub_pos.mpr
  apply (div_lt_one (by positivity)).mpr
  exact one_lt_pow₀ hple (by omega)

theorem smallZeta_bounds {s : ℕ} (hs : 2 ≤ s) :
    (smallZetaLower s : ℝ) ≤ smallZeta s ∧ smallZeta s ≤ (smallZetaUpper s : ℝ) := by
  obtain ⟨hl, hh⟩ := zeta_rounded_enclosure hs 380
    (scale := certificatePrecision) (by unfold certificatePrecision; positivity)
  have hc : (0 : ℝ) ≤ (primeCorrection s : ℝ) := by
    exact_mod_cast (primeCorrection_pos hs).le
  simpa only [smallZetaLower, smallZetaUpper, smallZeta, Rat.cast_mul] using
    And.intro (mul_le_mul_of_nonneg_right hl hc) (mul_le_mul_of_nonneg_right hh hc)

def roundDown (a : ℚ) : ℚ :=
  (⌊a * certificatePrecision⌋ : ℚ) / certificatePrecision

def roundUp (a : ℚ) : ℚ :=
  ((⌊a * certificatePrecision⌋ : ℚ) + 1) / certificatePrecision

theorem roundDown_bounds {a : ℚ} (ha : 0 ≤ a) : 0 ≤ roundDown a ∧ roundDown a ≤ a := by
  have hd : (0 : ℚ) < certificatePrecision := by unfold certificatePrecision; positivity
  exact ⟨div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg ha hd.le)) hd.le,
    (div_le_iff₀ hd).mpr (Int.floor_le _)⟩

theorem le_roundUp (a : ℚ) : a ≤ roundUp a := by
  have hd : (0 : ℚ) < certificatePrecision := by unfold certificatePrecision; positivity
  exact (le_div_iff₀ hd).mpr (Int.lt_floor_add_one _).le

def powWithRounding (round : ℚ → ℚ) (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => round (powWithRounding round a k * a)

theorem powWithRounding_lower {a : ℚ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ powWithRounding roundDown (roundDown a) n ∧
      powWithRounding roundDown (roundDown a) n ≤ a^n := by
  obtain ⟨hb, hba⟩ := roundDown_bounds ha
  induction n with
  | zero => simp [powWithRounding]
  | succ n ih =>
    rw [powWithRounding, pow_succ]
    have h := roundDown_bounds (mul_nonneg ih.1 hb)
    exact ⟨h.1, h.2.trans (mul_le_mul ih.2 hba hb (pow_nonneg ha _))⟩

theorem powWithRounding_upper {a : ℚ} (ha : 0 ≤ a) (n : ℕ) :
    a^n ≤ powWithRounding roundUp (roundUp a) n := by
  have hb := le_roundUp a
  induction n with
  | zero => simp [powWithRounding]
  | succ n ih =>
    rw [powWithRounding, pow_succ]
    exact (mul_le_mul ih hb ha ((pow_nonneg ha _).trans ih)).trans (le_roundUp _)

def lowerBase (l u : ℚ) (n : ℤ) : ℚ := if 0 ≤ n then l else u⁻¹

def upperBase (l u : ℚ) (n : ℤ) : ℚ := if 0 ≤ n then u else l⁻¹

theorem lowerBase_pow (l u : ℚ) (n : ℤ) :
    lowerBase l u n ^ n.natAbs = poweredLower l u n := by
  by_cases hn : 0 ≤ n
  · rw [lowerBase, poweredLower, if_pos hn, if_pos hn, ← zpow_natCast, Int.natAbs_of_nonneg hn]
  · rw [lowerBase, poweredLower, if_neg hn, if_neg hn, inv_pow, ← zpow_natCast,
      ← zpow_neg, ← Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)]

theorem upperBase_pow (l u : ℚ) (n : ℤ) :
    upperBase l u n ^ n.natAbs = poweredUpper l u n := by
  by_cases hn : 0 ≤ n
  · rw [upperBase, poweredUpper, if_pos hn, if_pos hn, ← zpow_natCast, Int.natAbs_of_nonneg hn]
  · rw [upperBase, poweredUpper, if_neg hn, if_neg hn, inv_pow, ← zpow_natCast,
      ← zpow_neg, ← Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)]

def targetFactorLower (s : ℕ) : ℚ :=
  if exponentAt s = 0 then 1 else
    powWithRounding roundDown
      (roundDown (lowerBase (smallZetaLower s) (smallZetaUpper s) (exponentAt s)))
      (exponentAt s).natAbs

def targetFactorUpper (s : ℕ) : ℚ :=
  if exponentAt s = 0 then 1 else
    powWithRounding roundUp
      (roundUp (upperBase (smallZetaLower s) (smallZetaUpper s) (exponentAt s)))
      (exponentAt s).natAbs

theorem targetFactor_bounds {s : ℕ} (hs : 2 ≤ s)
    (hpos : exponentAt s ≠ 0 → 0 < smallZetaLower s) :
    0 ≤ (targetFactorLower s : ℝ) ∧
      (targetFactorLower s : ℝ) ≤ smallZeta s ^ exponentAt s ∧
      smallZeta s ^ exponentAt s ≤ (targetFactorUpper s : ℝ) := by
  by_cases hn : exponentAt s = 0
  · simp [targetFactorLower, targetFactorUpper, hn]
  have hl : (0 : ℝ) < (smallZetaLower s : ℝ) := by exact_mod_cast hpos hn
  obtain ⟨hlo, hhi⟩ := smallZeta_bounds hs
  obtain ⟨_, h1, h2⟩ := powered_interval hl hlo hhi (exponentAt s)
  have hcastL : ((poweredLower (smallZetaLower s) (smallZetaUpper s) (exponentAt s) : ℚ) : ℝ) =
      poweredLower (smallZetaLower s : ℝ) (smallZetaUpper s : ℝ) (exponentAt s) := by
    by_cases h : 0 ≤ exponentAt s <;> simp [poweredLower, h]
  have hcastU : ((poweredUpper (smallZetaLower s) (smallZetaUpper s) (exponentAt s) : ℚ) : ℝ) =
      poweredUpper (smallZetaLower s : ℝ) (smallZetaUpper s : ℝ) (exponentAt s) := by
    by_cases h : 0 ≤ exponentAt s <;> simp [poweredUpper, h]
  have hu : 0 < smallZetaUpper s := by
    exact_mod_cast hl.trans_le (hlo.trans hhi)
  have hlbase : 0 ≤ lowerBase (smallZetaLower s) (smallZetaUpper s) (exponentAt s) := by
    unfold lowerBase
    split
    · exact (hpos hn).le
    · positivity
  have hubase : 0 ≤ upperBase (smallZetaLower s) (smallZetaUpper s) (exponentAt s) := by
    unfold upperBase
    split
    · exact hu.le
    · exact inv_nonneg.mpr (hpos hn).le
  obtain ⟨hL0, hL⟩ := powWithRounding_lower hlbase (exponentAt s).natAbs
  have hU := powWithRounding_upper hubase (exponentAt s).natAbs
  rw [lowerBase_pow] at hL
  rw [upperBase_pow] at hU
  simp only [targetFactorLower, targetFactorUpper, if_neg hn]
  refine ⟨by exact_mod_cast hL0, ?_, ?_⟩
  · have hb := (Rat.cast_mono (K := ℝ) hL)
    rw [hcastL] at hb
    exact hb.trans h1
  · have hb := (Rat.cast_mono (K := ℝ) hU)
    rw [hcastU] at hb
    exact h2.trans hb

end A335319

namespace A335319

def certificateLower : ℚ :=
  initialFactor * ∏ s ∈ Finset.Icc 2 80, targetFactorLower s

def certificateUpper : ℚ :=
  initialFactor * ∏ s ∈ Finset.Icc 2 80, targetFactorUpper s

def certificateCenter : ℚ :=
  22038565964378597878728283164800896625671731937878586341704955448716688681185269549757266041901395625 / 10^100

def certificateTolerance : ℚ := 1 / 10^100

theorem certificate_sound
    (hpos : ∀ s ∈ Finset.Icc 2 80, exponentAt s ≠ 0 → 0 < smallZetaLower s)
    (hlo : certificateCenter - certificateTolerance ≤ certificateLower)
    (hhi : certificateUpper ≤ certificateCenter + certificateTolerance) :
    |(initialFactor : ℝ) * (∏ s ∈ Finset.Icc 2 80, smallZeta s ^ exponentAt s) -
       (certificateCenter : ℝ)| ≤ (certificateTolerance : ℝ) := by
  let S := Finset.Icc 2 80
  have hb (s : ℕ) (hs : s ∈ S) :=
    targetFactor_bounds (Finset.mem_Icc.mp hs).1 (hpos s hs)
  have hi : (0 : ℝ) ≤ (initialFactor : ℝ) := by
    unfold initialFactor
    rw [Rat.cast_prod]
    apply Finset.prod_nonneg
    intro p _
    push_cast
    positivity
  have hL : (certificateLower : ℝ) ≤
      (initialFactor : ℝ) * ∏ s ∈ S, smallZeta s ^ exponentAt s := by
    rw [certificateLower, Rat.cast_mul, Rat.cast_prod]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun s hs => (hb s hs).1) (fun s hs => (hb s hs).2.1)) hi
  have hU : (initialFactor : ℝ) * (∏ s ∈ S, smallZeta s ^ exponentAt s) ≤
      (certificateUpper : ℝ) := by
    rw [certificateUpper, Rat.cast_mul, Rat.cast_prod]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun s hs => (hb s hs).1.trans (hb s hs).2.1)
        (fun s hs => (hb s hs).2.2)) hi
  have hLo := Rat.cast_mono (K := ℝ) hlo
  have hHi := Rat.cast_mono (K := ℝ) hhi
  push_cast at hLo hHi
  exact abs_le.mpr ⟨by linarith only [hLo, hL], by linarith only [hHi, hU]⟩

end A335319
namespace A335319

def factorTable : List (ℕ × ℕ) := [
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1001315394909343641756491656714878148627995495023274326893518713275451748582573254378033994847139007778605986563674108647, 1001315394909343641756491656714878148627995495023274326893518713275451748582573254378033994847139007778605986563674603021),
  (1000005486466614884171591394389638340261158282944520504859920370528691188086765827840758738933297544674886515897177891708, 1000005486466614884171591394389638340261158282944520504859920370528691188086765827840758738933297544674886515897178342129),
  (1000000029236086286782398485369766572376897217644287389678350128201906607256587518323622896197845659190199450833171041790, 1000000029236086286782398485369766572376897217644287389678350128201906607256587518323622896197845659190199450833171470573),
  (1000000000173014658062131924728853541334625197303909019071880444939561207336844234847892097702947896548055414631071880496, 1000000000173014658062131924728853541334625197303909019071880444939561207336844234847892097702947896548055414631072298213),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (999999999999999952636596172612777113271732814303530751531307795307414879604445334622682932555282006567918499239403628793, 999999999999999952636596172612777113271732814303530751531307795307414879604445334622682932555282006567918499239404036400),
  (999999999999999999676795702766223100621427020352050538687881681286100478305523860668354817880850654737622464732639130155, 999999999999999999676795702766223100621427020352050538687881681286100478305523860668354817880850654737622464732639537002),
  (999999999999999999997761138614214376239014796093095424144531291064703841134582479937279286415652105694319823799298699002, 999999999999999999997761138614214376239014796093095424144531291064703841134582479937279286415652105694319823799299105464),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1000000000000000000000000000792516624762021972829533680285104951102405573607902993979653176252625516309921233111215563305, 1000000000000000000000000000792516624762021972829533680285104951102405573607902993979653176252625516309921233111215969426),
  (1000000000000000000000000000005692107570389907657866235177163360188977463103492804374560397236105095990844586277058609367, 1000000000000000000000000000005692107570389907657866235177163360188977463103492804374560397236105095990844586277059015464),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (999999999999999999999999999999999997824735468227408908716552452683718043387547212655619917113101847978888084300156427632, 999999999999999999999999999999999997824735468227408908716552452683718043387547212655619917113101847978888084300156833707),
  (999999999999999999999999999999999999984085985515609342847264815449258148835341532378536798611666841669567303756595964023, 999999999999999999999999999999999999984085985515609342847264815449258148835341532378536798611666841669567303756596370096),
  (999999999999999999999999999999999999999883197573084647105404474831917760070429946848526932904163555255963177497785731182, 999999999999999999999999999999999999999883197573084647105404474831917760070429946848526932904163555255963177497786137255),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1000000000000000000000000000000000000000000006344385928768028401215861823631526037786864057488047365074275650723349784520, 1000000000000000000000000000000000000000000006344385928768028401215861823631526037786864057488047365074275650723350190592),
  (1000000000000000000000000000000000000000000000093849841312495168542614725275357300217284245254888932103724889140219269329, 1000000000000000000000000000000000000000000000093849841312495168542614725275357300217284245254888932103724889140220081472),
  (1000000000000000000000000000000000000000000000000695568827943984345654175498436360695387553185213501813362483893331310124, 1000000000000000000000000000000000000000000000000695568827943984345654175498436360695387553185213501813362483893332122266),
  (1000000000000000000000000000000000000000000000000002582403803008156402350784382362248494136027234884625557512334139878089, 1000000000000000000000000000000000000000000000000002582403803008156402350784382362248494136027234884625557512334140284161),
  (999999999999999999999999999999999999999999999999999980792451538693518113098724554064381140473203692297912933000590285395, 999999999999999999999999999999999999999999999999999980792451538693518113098724554064381140473203692297912933000590691467),
  (999999999999999999999999999999999999999999999999999999570749761803513284387208691251182571946071158547614780229304404424, 999999999999999999999999999999999999999999999999999999570749761803513284387208691251182571946071158547614780229305622637),
  (999999999999999999999999999999999999999999999999999999996797852727036417717304466533209599599431255369111815430595139249, 999999999999999999999999999999999999999999999999999999996797852727036417717304466533209599599431255369111815430596357462),
  (999999999999999999999999999999999999999999999999999999999976081382499701325749506585992973754379573640253214135997164241, 999999999999999999999999999999999999999999999999999999999976081382499701325749506585992973754379573640253214135998382454),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1000000000000000000000000000000000000000000000000000000000000001339207892876048837211800197853764969154798033999300276150, 1000000000000000000000000000000000000000000000000000000000000001339207892876048837211800197853764969154798033999301494363),
  (1000000000000000000000000000000000000000000000000000000000000000016727869458622969936249276088635469746562548213271938231, 1000000000000000000000000000000000000000000000000000000000000000016727869458622969936249276088635469746562548213273968585),
  (1000000000000000000000000000000000000000000000000000000000000000000125487563581680517630845066945064114149878495419107403, 1000000000000000000000000000000000000000000000000000000000000000000125487563581680517630845066945064114149878495421137757),
  (1000000000000000000000000000000000000000000000000000000000000000000000376885221011412497860513118804872963869384412237017, 1000000000000000000000000000000000000000000000000000000000000000000000376885221011412497860513118804872963869384413049160),
  (999999999999999999999999999999999999999999999999999999999999999999999997167820271291887673472739399952060412079206467575, 999999999999999999999999999999999999999999999999999999999999999999999997167820271291887673472739399952060412079207279717),
  (999999999999999999999999999999999999999999999999999999999999999999999999925451126643330612053577673847056889334267663602, 999999999999999999999999999999999999999999999999999999999999999999999999925451126643330612053577673847056889334270506098),
  (999999999999999999999999999999999999999999999999999999999999999999999999999358782896691615251223230680919805682550862370, 999999999999999999999999999999999999999999999999999999999999999999999999999358782896691615251223230680919805682554110936),
  (999999999999999999999999999999999999999999999999999999999999999999999999999996378075666977161047519738785707975259714228, 999999999999999999999999999999999999999999999999999999999999999999999999999996378075666977161047519738785707975262150653),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000004549302040583282734733617187202768009983, 1000000000000000000000000000000000000000000000000000000000000000000000000000000004549302040583282734733617187202768416054),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000274447408220130741223490081727793340172, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000274447408220130741223490081727796588738),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000003623886681353657273453447408767322758, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000003623886681353657273453447408773007749),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000025404276292536569448687563876074751, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000025404276292536569448687563881353671),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059042841197373752636199560830377, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059042841197373752636199562454661),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999107606936837122262601910071547, 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999107606936837122262601913320114),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982288772386464976675518231994, 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982288772386464976675526759479),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999846892033299027221985869201, 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999846892033299027221995614899),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999179313909094857040172290, 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999179313909094857047075492),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001096393468905249437759, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001096393468905250655972),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069194119903919365181, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069194119903929516949),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000838749259345703187, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000838749259361946016),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005879877843943567, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005879877858968183),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457274307853, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014457279180703),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999771586566547, 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999771596718316),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995841464923, 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995865829165),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999964237273, 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999991850081),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999824358, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017691470),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993909394, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000455),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999967514362, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951271516, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957362577, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989442161, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035328151),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076341291),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084868776),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050758837),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999977260041, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999897264114, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999850565984, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999874118084, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975635758, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117354431),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000237145286),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000255824538),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140094390),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999909446235, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999664585606, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999534642984, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999626414961, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999954926152, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000402009988),
  (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000759352198)
]

def tableLower (s : ℕ) : ℚ := ((factorTable[s]?.getD (0, 0)).1 : ℚ) / 10^120

def tableUpper (s : ℕ) : ℚ := ((factorTable[s]?.getD (0, 0)).2 : ℚ) / 10^120

def FactorCheck (s : ℕ) : Prop :=
  (exponentAt s ≠ 0 → 0 < smallZetaLower s) ∧
  tableLower s ≤ targetFactorLower s ∧ targetFactorUpper s ≤ tableUpper s

instance (s : ℕ) : Decidable (FactorCheck s) := by
  unfold FactorCheck
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck2 : FactorCheck 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck3 : FactorCheck 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck4 : FactorCheck 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck5 : FactorCheck 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck6 : FactorCheck 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck7 : FactorCheck 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck8 : FactorCheck 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck9 : FactorCheck 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck10 : FactorCheck 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck11 : FactorCheck 11 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck12 : FactorCheck 12 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck13 : FactorCheck 13 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck14 : FactorCheck 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck15 : FactorCheck 15 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck16 : FactorCheck 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck17 : FactorCheck 17 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck18 : FactorCheck 18 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck19 : FactorCheck 19 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck20 : FactorCheck 20 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck21 : FactorCheck 21 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck22 : FactorCheck 22 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck23 : FactorCheck 23 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck24 : FactorCheck 24 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck25 : FactorCheck 25 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck26 : FactorCheck 26 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck27 : FactorCheck 27 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck28 : FactorCheck 28 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck29 : FactorCheck 29 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck30 : FactorCheck 30 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck31 : FactorCheck 31 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck32 : FactorCheck 32 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck33 : FactorCheck 33 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck34 : FactorCheck 34 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck35 : FactorCheck 35 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck36 : FactorCheck 36 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck37 : FactorCheck 37 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck38 : FactorCheck 38 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck39 : FactorCheck 39 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck40 : FactorCheck 40 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck41 : FactorCheck 41 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck42 : FactorCheck 42 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck43 : FactorCheck 43 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck44 : FactorCheck 44 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck45 : FactorCheck 45 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck46 : FactorCheck 46 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck47 : FactorCheck 47 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck48 : FactorCheck 48 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck49 : FactorCheck 49 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck50 : FactorCheck 50 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck51 : FactorCheck 51 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck52 : FactorCheck 52 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck53 : FactorCheck 53 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck54 : FactorCheck 54 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck55 : FactorCheck 55 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck56 : FactorCheck 56 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck57 : FactorCheck 57 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck58 : FactorCheck 58 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck59 : FactorCheck 59 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck60 : FactorCheck 60 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck61 : FactorCheck 61 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck62 : FactorCheck 62 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck63 : FactorCheck 63 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck64 : FactorCheck 64 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck65 : FactorCheck 65 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck66 : FactorCheck 66 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck67 : FactorCheck 67 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck68 : FactorCheck 68 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck69 : FactorCheck 69 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck70 : FactorCheck 70 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck71 : FactorCheck 71 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck72 : FactorCheck 72 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck73 : FactorCheck 73 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck74 : FactorCheck 74 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck75 : FactorCheck 75 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck76 : FactorCheck 76 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck77 : FactorCheck 77 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck78 : FactorCheck 78 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck79 : FactorCheck 79 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck80 : FactorCheck 80 := by decide +kernel

theorem factorCheck_all {s : ℕ} (hs : s ∈ Finset.Icc 2 80) : FactorCheck s := by
  obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hs
  interval_cases s
  · exact factorCheck2
  · exact factorCheck3
  · exact factorCheck4
  · exact factorCheck5
  · exact factorCheck6
  · exact factorCheck7
  · exact factorCheck8
  · exact factorCheck9
  · exact factorCheck10
  · exact factorCheck11
  · exact factorCheck12
  · exact factorCheck13
  · exact factorCheck14
  · exact factorCheck15
  · exact factorCheck16
  · exact factorCheck17
  · exact factorCheck18
  · exact factorCheck19
  · exact factorCheck20
  · exact factorCheck21
  · exact factorCheck22
  · exact factorCheck23
  · exact factorCheck24
  · exact factorCheck25
  · exact factorCheck26
  · exact factorCheck27
  · exact factorCheck28
  · exact factorCheck29
  · exact factorCheck30
  · exact factorCheck31
  · exact factorCheck32
  · exact factorCheck33
  · exact factorCheck34
  · exact factorCheck35
  · exact factorCheck36
  · exact factorCheck37
  · exact factorCheck38
  · exact factorCheck39
  · exact factorCheck40
  · exact factorCheck41
  · exact factorCheck42
  · exact factorCheck43
  · exact factorCheck44
  · exact factorCheck45
  · exact factorCheck46
  · exact factorCheck47
  · exact factorCheck48
  · exact factorCheck49
  · exact factorCheck50
  · exact factorCheck51
  · exact factorCheck52
  · exact factorCheck53
  · exact factorCheck54
  · exact factorCheck55
  · exact factorCheck56
  · exact factorCheck57
  · exact factorCheck58
  · exact factorCheck59
  · exact factorCheck60
  · exact factorCheck61
  · exact factorCheck62
  · exact factorCheck63
  · exact factorCheck64
  · exact factorCheck65
  · exact factorCheck66
  · exact factorCheck67
  · exact factorCheck68
  · exact factorCheck69
  · exact factorCheck70
  · exact factorCheck71
  · exact factorCheck72
  · exact factorCheck73
  · exact factorCheck74
  · exact factorCheck75
  · exact factorCheck76
  · exact factorCheck77
  · exact factorCheck78
  · exact factorCheck79
  · exact factorCheck80

end A335319

namespace A335319

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem tableLower_checked :
    certificateCenter - certificateTolerance ≤
      initialFactor * ∏ s ∈ Finset.Icc 2 80, tableLower s := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem tableUpper_checked :
    initialFactor * (∏ s ∈ Finset.Icc 2 80, tableUpper s) ≤
      certificateCenter + certificateTolerance := by decide +kernel

theorem h2_checked :
    |(initialFactor : ℝ) * (∏ s ∈ Finset.Icc 2 80, smallZeta s ^ exponentAt s) -
       (certificateCenter : ℝ)| ≤ (certificateTolerance : ℝ) := by
  have hinit : 0 ≤ initialFactor := by
    apply Finset.prod_nonneg
    intro p _
    positivity
  apply certificate_sound (fun s hs => (factorCheck_all hs).1)
  · refine tableLower_checked.trans (mul_le_mul_of_nonneg_left ?_ hinit)
    apply Finset.prod_le_prod
    · intro s _
      unfold tableLower
      positivity
    · intro s hs
      exact (factorCheck_all hs).2.1
  · refine (mul_le_mul_of_nonneg_left ?_ hinit).trans tableUpper_checked
    apply Finset.prod_le_prod
    · intro s hs
      have h := targetFactor_bounds (Finset.mem_Icc.mp hs).1 (factorCheck_all hs).1
      exact (Rat.cast_nonneg (K := ℝ)).mp (h.1.trans (h.2.1.trans h.2.2))
    · intro s hs
      exact (factorCheck_all hs).2.2

end A335319

theorem OMA.solution : OMA.R_oeis_a335319_R1.H2 := by
  simpa [OMA.R_oeis_a335319_R1.H2, A335319.initialFactor, A335319.primesCutoff,
    A335319.smallZeta, A335319.primeCorrection, A335319.exponentAt, A335319.exponents,
    A335319.certificateCenter, A335319.certificateTolerance, Rat.cast_prod] using
    A335319.h2_checked
