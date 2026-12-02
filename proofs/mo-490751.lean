import OMAStatements.S_mo_490751
import Mathlib

open Complex Filter Topology

namespace P490751

noncomputable def A (c : ℂ) : ℕ → ℂ := fun n => c ^ padicValNat 2 n

lemma two_cpow_norm_lt {s : ℂ} (hs : 1 < s.re) : ‖(2:ℂ) ^ (-s)‖ < 1 / 2 := by
  have h : ‖(2:ℂ) ^ (-s)‖ = (2:ℝ) ^ (-s.re) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < 2 by norm_num) (-s)
    simpa using this
  rw [h]
  have h1 : (2:ℝ) ^ (-s.re) < (2:ℝ) ^ (-1:ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_neg_one] at h1
  linarith

lemma term_even (c s : ℂ) (m : ℕ) :
    LSeries.term (A c) s (2 * m) = c * (2:ℂ) ^ (-s) * LSeries.term (A c) s m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : m ≠ 0 := hm.ne'
    rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hm']
    have hv : padicValNat 2 (2 * m) = padicValNat 2 m + 1 := by
      rw [padicValNat.mul (by norm_num) hm', padicValNat_self]; ring
    have hc : ((2 * m : ℕ) : ℂ) ^ s = (2:ℂ) ^ s * (m:ℂ) ^ s := by
      have := Complex.natCast_mul_natCast_cpow 2 m s
      simpa using this
    simp only [A, hv, pow_succ, hc, Complex.cpow_neg]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

lemma term_odd (c s : ℂ) (m : ℕ) :
    LSeries.term (A c) s (2 * m + 1) = LSeries.term 1 s (2 * m + 1) := by
  rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (by omega)]
  have h : padicValNat 2 (2 * m + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simp [A, h]

lemma sum_two_mul (u : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), u i = ∑ j ∈ Finset.range N, (u (2 * j) + u (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma summ (c s : ℂ) (hc : ‖c‖ ≤ 2) (hs : 1 < s.re) : LSeriesSummable (A c) s := by
  have hz : Summable (fun n => ‖LSeries.term 1 s n‖) := (LSeriesSummable_one_iff.2 hs).norm
  have hr1 : ‖c * (2:ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    have := two_cpow_norm_lt hs
    nlinarith [norm_nonneg ((2:ℂ) ^ (-s)), norm_nonneg c]
  have hodd : Summable (fun j => ‖LSeries.term 1 s (2 * j + 1)‖) :=
    hz.comp_injective (fun a b h => by simpa using h)
  refine Summable.of_norm (summable_of_sum_range_le
    (c := (∑' j, ‖LSeries.term 1 s (2 * j + 1)‖) / (1 - ‖c * (2:ℂ) ^ (-s)‖))
    (fun n => norm_nonneg _) ?_)
  intro N
  have h1 : ∑ i ∈ Finset.range N, ‖LSeries.term (A c) s i‖
      ≤ ∑ i ∈ Finset.range (2 * N), ‖LSeries.term (A c) s i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => norm_nonneg _)
  have h2 : ∑ i ∈ Finset.range (2 * N), ‖LSeries.term (A c) s i‖
      = ‖c * (2:ℂ) ^ (-s)‖ * ∑ j ∈ Finset.range N, ‖LSeries.term (A c) s j‖
        + ∑ j ∈ Finset.range N, ‖LSeries.term 1 s (2 * j + 1)‖ := by
    rw [sum_two_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [term_even, norm_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [term_odd]
  have h3 : ∑ j ∈ Finset.range N, ‖LSeries.term 1 s (2 * j + 1)‖
      ≤ ∑' j, ‖LSeries.term 1 s (2 * j + 1)‖ :=
    hodd.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma closed (c s : ℂ) (hc : ‖c‖ ≤ 2) (hs : 1 < s.re) :
    LSeries (A c) s * (1 - c * (2:ℂ) ^ (-s)) = ∑' j, LSeries.term 1 s (2 * j + 1) := by
  have hS := summ c s hc hs
  have he : Summable (fun k => LSeries.term (A c) s (2 * k)) :=
    hS.comp_injective (fun a b h => by simpa using h)
  have ho : Summable (fun k => LSeries.term (A c) s (2 * k + 1)) :=
    hS.comp_injective (fun a b h => by simpa using h)
  have h := tsum_even_add_odd he ho
  have h1 : ∑' k, LSeries.term (A c) s (2 * k) = c * (2:ℂ) ^ (-s) * LSeries (A c) s := by
    simp only [term_even]
    rw [tsum_mul_left]
    rfl
  have h2 : ∑' k, LSeries.term (A c) s (2 * k + 1) = ∑' j, LSeries.term 1 s (2 * j + 1) := by
    simp only [term_odd]
  rw [h1, h2] at h
  have h' : LSeries (A c) s = ∑' k, LSeries.term (A c) s k := rfl
  rw [← h'] at h
  linear_combination (-1 : ℂ) * h

lemma closed' (c s : ℂ) (hc : ‖c‖ ≤ 2) (hs : 1 < s.re) :
    LSeries (A c) s * (1 - c * (2:ℂ) ^ (-s)) = riemannZeta s * (1 - (2:ℂ) ^ (-s)) := by
  have hA : A 1 = 1 := by funext n; simp [A]
  have h1 := closed 1 s (by simp) hs
  rw [hA, LSeries_one_eq_riemannZeta hs, one_mul] at h1
  rw [closed c s hc hs, h1]

lemma zeta_order :
    MeromorphicAt riemannZeta 1 ∧ meromorphicOrderAt riemannZeta 1 = ((-1:ℤ) : WithTop ℤ) := by
  set h : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1 with hh
  have hcont : ContinuousAt h 1 := by
    rw [hh, continuousAt_update_same]; exact riemannZeta_residue_one
  have hd : ∀ᶠ z in 𝓝[≠] (1:ℂ), DifferentiableAt ℂ h z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 1 := hz
    have he : h =ᶠ[𝓝 z] fun s => (s - 1) * riemannZeta s := by
      filter_upwards [isOpen_ne.mem_nhds hz'] with w hw
      simp [hh, Function.update_of_ne hw]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ he
    exact (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz')
  have han : AnalyticAt ℂ h 1 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hcont
  have heq : ∀ᶠ z in 𝓝[≠] (1:ℂ), riemannZeta z = (z - 1) ^ (-1:ℤ) • h z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 1 := hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 hz'
    simp only [hh, Function.update_of_ne hz', zpow_neg, zpow_one, smul_eq_mul]
    field_simp
  have hm : MeromorphicAt riemannZeta 1 := by
    have hm' : MeromorphicAt (fun z => (z - 1) ^ (-1:ℤ) • h z) 1 :=
      (((MeromorphicAt.id (1:ℂ)).sub (MeromorphicAt.const 1 1)).zpow (-1)).smul han.meromorphicAt
    exact hm'.congr (heq.mono fun z hz => hz.symm)
  exact ⟨hm, (meromorphicOrderAt_eq_int_iff hm).2 ⟨h, han, by simp [hh], heq⟩⟩

lemma order_zero {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 1) (h1 : u 1 ≠ 0) :
    meromorphicOrderAt u 1 = ((0:ℤ) : WithTop ℤ) :=
  (meromorphicOrderAt_eq_int_iff hu.meromorphicAt).2
    ⟨u, hu, h1, Eventually.of_forall fun z => by simp⟩

lemma diff_pow : Differentiable ℂ (fun z : ℂ => (2:ℂ) ^ (-z)) :=
  (differentiable_id.neg).const_cpow (Or.inl two_ne_zero)

lemma two_cpow_neg_one : (2:ℂ) ^ (-(1:ℂ)) = 1 / 2 := by
  rw [Complex.cpow_neg, Complex.cpow_one]; norm_num

lemma log_two_ne : Complex.log 2 ≠ 0 := by
  have h : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  rw [h]
  exact_mod_cast (Real.log_pos (by norm_num)).ne'

lemma order_k : meromorphicOrderAt (fun z : ℂ => 1 - 2 * (2:ℂ) ^ (-z)) 1 = ((1:ℤ) : WithTop ℤ) := by
  have hd : Differentiable ℂ (fun z : ℂ => 1 - 2 * (2:ℂ) ^ (-z)) :=
    (differentiable_const 1).sub ((differentiable_const 2).mul diff_pow)
  have han : AnalyticAt ℂ (fun z : ℂ => 1 - 2 * (2:ℂ) ^ (-z)) 1 := hd.analyticAt 1
  have h0 : (fun z : ℂ => 1 - 2 * (2:ℂ) ^ (-z)) 1 = 0 := by
    simp only [two_cpow_neg_one]; norm_num
  have hder : HasDerivAt (fun z : ℂ => 1 - 2 * (2:ℂ) ^ (-z))
      (0 - 2 * ((2:ℂ) ^ (-(1:ℂ)) * Complex.log 2 * (-1))) 1 :=
    (hasDerivAt_const 1 1).sub
      ((((hasDerivAt_id (1:ℂ)).neg).const_cpow (Or.inl two_ne_zero)).const_mul 2)
  have hne : deriv (fun z : ℂ => 1 - 2 * (2:ℂ) ^ (-z)) 1 ≠ 0 := by
    rw [hder.deriv, two_cpow_neg_one]
    have := log_two_ne
    intro h
    apply this
    linear_combination h
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hne]
  rfl

end P490751

open P490751 in
theorem OMA.solution : type_of% @OMA.S_mo_490751.main := by
  refine ⟨A (-2), by simp [A], ?_, fun s hs => summ (-2) s (by simp) hs, ?_, ?_⟩
  · intro m n hm hn
    simp only [A]
    rw [padicValNat.mul hm hn, pow_add]
  · obtain ⟨hm, ho⟩ := zeta_order
    have hu : AnalyticAt ℂ (fun z : ℂ => (1 - (2:ℂ) ^ (-z)) * (1 + 2 * (2:ℂ) ^ (-z))⁻¹) 1 := by
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => (1 - (2:ℂ) ^ (-z))) 1 :=
        ((differentiable_const 1).sub diff_pow) 1
      have hd2 : Differentiable ℂ (fun z : ℂ => (1 + 2 * (2:ℂ) ^ (-z))) :=
        (differentiable_const 1).add ((differentiable_const 2).mul diff_pow)
      have a1 : AnalyticAt ℂ (fun z : ℂ => (1 - (2:ℂ) ^ (-z))) 1 :=
        ((differentiable_const 1).sub diff_pow).analyticAt 1
      have a2 : AnalyticAt ℂ (fun z : ℂ => (1 + 2 * (2:ℂ) ^ (-z))) 1 := hd2.analyticAt 1
      exact a1.mul (a2.inv (by simp only [two_cpow_neg_one]; norm_num))
    have hu1 : (fun z : ℂ => (1 - (2:ℂ) ^ (-z)) * (1 + 2 * (2:ℂ) ^ (-z))⁻¹) 1 ≠ 0 := by
      simp only [two_cpow_neg_one]; norm_num
    refine ⟨riemannZeta * (fun z : ℂ => (1 - (2:ℂ) ^ (-z)) * (1 + 2 * (2:ℂ) ^ (-z))⁻¹),
      hm.mul hu.meromorphicAt, ?_, ?_⟩
    · rw [meromorphicOrderAt_mul hm hu.meromorphicAt, ho, order_zero hu hu1]
      rfl
    · intro s hs
      have hc := closed' (-2) s (by simp) hs
      have hne : (1 + 2 * (2:ℂ) ^ (-s)) ≠ 0 := by
        intro h
        have h2 : (2:ℂ) ^ (-s) = -1 / 2 := by linear_combination h / 2
        have h3 := two_cpow_norm_lt hs
        rw [h2] at h3
        norm_num at h3
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ← hc]
      field_simp
      ring
  · obtain ⟨hm, ho⟩ := zeta_order
    have a1 : AnalyticAt ℂ (fun z : ℂ => (1 - (2:ℂ) ^ (-z))) 1 :=
      ((differentiable_const 1).sub diff_pow).analyticAt 1
    have a11 : (fun z : ℂ => (1 - (2:ℂ) ^ (-z))) 1 ≠ 0 := by
      simp only [two_cpow_neg_one]; norm_num
    have ak : AnalyticAt ℂ (fun z : ℂ => 1 - 2 * (2:ℂ) ^ (-z)) 1 :=
      ((differentiable_const 1).sub ((differentiable_const 2).mul diff_pow)).analyticAt 1
    have hnorm : (fun n => ((‖A (-2) n‖ : ℝ) : ℂ)) = A 2 := by
      funext n
      simp [A]
    refine ⟨riemannZeta * ((fun z : ℂ => (1 - (2:ℂ) ^ (-z))) * (fun z : ℂ => 1 - 2 * (2:ℂ) ^ (-z))⁻¹),
      hm.mul (a1.meromorphicAt.mul ak.meromorphicAt.inv), ?_, ?_⟩
    · rw [meromorphicOrderAt_mul hm (a1.meromorphicAt.mul ak.meromorphicAt.inv), ho,
        meromorphicOrderAt_mul a1.meromorphicAt ak.meromorphicAt.inv, order_zero a1 a11,
        meromorphicOrderAt_inv, order_k]
      rfl
    · intro s hs
      rw [hnorm]
      have hc := closed' 2 s (by simp) hs
      have hne : (1 - 2 * (2:ℂ) ^ (-s)) ≠ 0 := by
        intro h
        have h2 : (2:ℂ) ^ (-s) = 1 / 2 := by linear_combination -h / 2
        have h3 := two_cpow_norm_lt hs
        rw [h2] at h3
        norm_num at h3
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [← mul_assoc, ← hc]
      field_simp
