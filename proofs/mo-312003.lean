import OMAStatements.S_mo_312003
import Mathlib

open MeasureTheory OMA.S_mo_312003
open scoped ENNReal

private lemma edge312003 (a b : ℂ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/10)
    (a1 : 1 < a.re) (a2 : a.re < 11/10) (a3 : 0 < a.im) (a4 : a.im < 1/10)
    (b1 : r < b.re) (b2 : b.re < 2*r) (b3 : 0 < b.im) (b4 : b.im < r) :
    1/(6*r) ≤ ‖a - b‖^2 / (‖a‖ * ‖b‖) := by
  have ha : 0 < ‖a‖ := norm_pos_iff.2 fun h => by
    rw [h, Complex.zero_re] at a1; linarith
  have hb : 0 < ‖b‖ := norm_pos_iff.2 fun h => by
    rw [h, Complex.zero_re] at b1; linarith
  have h1 : ‖a‖ ≤ 12/10 := (Complex.norm_le_abs_re_add_abs_im a).trans (by
    rw [abs_of_pos (by linarith : 0 < a.re), abs_of_pos a3]; linarith)
  have h2 : ‖b‖ ≤ 3*r := (Complex.norm_le_abs_re_add_abs_im b).trans (by
    rw [abs_of_pos (by linarith : 0 < b.re), abs_of_pos b3]; linarith)
  have h3 : 8/10 ≤ ‖a - b‖ :=
    le_trans (by rw [Complex.sub_re]; linarith) (Complex.re_le_norm (a - b))
  rw [div_le_div_iff₀ (by positivity) (mul_pos ha hb), one_mul]
  have h4 := mul_le_mul h1 h2 hb.le (by norm_num)
  have h5 : (8/10 : ℝ)^2 ≤ ‖a - b‖^2 := pow_le_pow_left₀ (by norm_num) h3 2
  nlinarith [mul_le_mul_of_nonneg_right h5 (show 0 ≤ 6*r by linarith)]

set_option maxHeartbeats 2000000 in
private lemma box312003 (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/10) :
    ∃ S : Set (Space 3), MeasurableSet S ∧ S ⊆ annulus 3 ∧
      (∀ z ∈ S, r < z (1, 0) ∧ z (1, 0) < 2*r) ∧
      ENNReal.ofReal (1/360000) ≤ ∫⁻ z in S, ‖integrand {s(0,1), s(1,2)} ∅ z‖ₑ := by
  let lo : Fin 3 × Fin 2 → ℝ := fun p => ![![1, 0], ![r, 0], ![1, 0]] p.1 p.2
  let hi : Fin 3 × Fin 2 → ℝ := fun p =>
    ![![11/10, 1/10], ![2*r, r], ![11/10, 1/10]] p.1 p.2
  have hm0 : MeasurableSet (Set.univ.pi fun p => Set.Ioo (lo p) (hi p)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have h0 : ∀ p ∈ Finset.univ, 0 ≤ hi p - lo p := by
    intro p _
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> norm_num [lo, hi] <;> linarith
  let S : Set (Space 3) := (WithLp.ofLp : Space 3 → Fin 3 × Fin 2 → ℝ) ⁻¹'
    (Set.univ.pi fun p => Set.Ioo (lo p) (hi p))
  have hm : MeasurableSet S :=
    hm0.preimage (PiLp.volume_preserving_ofLp (Fin 3 × Fin 2)).measurable
  have hv : volume S = ENNReal.ofReal (r^2/10000) := by
    refine ((PiLp.volume_preserving_ofLp (Fin 3 × Fin 2)).measure_preimage
      hm0.nullMeasurableSet).trans ?_
    rw [Real.volume_pi_Ioo, ← ENNReal.ofReal_prod_of_nonneg h0, Fintype.prod_prod_type]
    congr 1
    simp [Fin.prod_univ_three, Fin.prod_univ_two, lo, hi] <;> ring
  have key : ∀ z ∈ S, z ∈ annulus 3 ∧ (r < z (1, 0) ∧ z (1, 0) < 2*r) ∧
      1/(36*r^2) ≤ ‖integrand {s(0,1), s(1,2)} ∅ z‖ := by
    intro z hz
    have h : ∀ p, lo p < z p ∧ z p < hi p := fun p => hz p (Set.mem_univ p)
    have a : 1 < z (0, 0) ∧ z (0, 0) < 11/10 := h (0, 0)
    have a' : 0 < z (0, 1) ∧ z (0, 1) < 1/10 := h (0, 1)
    have b : r < z (1, 0) ∧ z (1, 0) < 2*r := h (1, 0)
    have b' : 0 < z (1, 1) ∧ z (1, 1) < r := h (1, 1)
    have c : 1 < z (2, 0) ∧ z (2, 0) < 11/10 := h (2, 0)
    have c' : 0 < z (2, 1) ∧ z (2, 1) < 1/10 := h (2, 1)
    have hre : ∀ i, (coord z i).re = z (i, 0) := fun i => by simp [coord]
    have him : ∀ i, (coord z i).im = z (i, 1) := fun i => by simp [coord]
    have pos : ∀ i : Fin 3, 0 < z (i, 0)
      | 0 => lt_trans one_pos a.1
      | 1 => lt_trans hr b.1
      | 2 => lt_trans one_pos c.1
    have hne : ∀ i, coord z i ≠ 0 := fun i h0 => by
      have h1 := pos i
      rw [← hre, h0, Complex.zero_re] at h1
      exact lt_irrefl _ h1
    refine ⟨?_, b, ?_⟩
    · have hn : ‖z‖^2 = z (0,0)^2 + z (0,1)^2 + z (1,0)^2 + z (1,1)^2
          + z (2,0)^2 + z (2,1)^2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_three, Fin.sum_univ_two]
        ring
      have s : ∀ p (d : ℝ), 0 < z p → z p < d → z p ^ 2 < d ^ 2 :=
        fun p d h1 h2 => pow_lt_pow_left₀ h2 h1.le two_ne_zero
      have s1 := s (0,0) (11/10) (pos 0) a.2
      have s2 := s (2,0) (11/10) (pos 2) c.2
      have s3 := s (0,1) (1/5) a'.1 (by linarith [a'.2])
      have s4 := s (1,0) (1/5) (pos 1) (by linarith [b.2])
      have s5 := s (1,1) (1/5) b'.1 (by linarith [b'.2])
      have s6 := s (2,1) (1/5) c'.1 (by linarith [c'.2])
      have s0 : 1 < z (0,0)^2 := one_lt_pow₀ a.1 two_ne_zero
      have low : 1 < ‖z‖^2 := by
        linarith only [hn, s0, sq_nonneg (z (0,1)), sq_nonneg (z (1,0)), sq_nonneg (z (1,1)),
          sq_nonneg (z (2,0)), sq_nonneg (z (2,1))]
      have up : ‖z‖^2 < 4 := by linarith only [hn, s1, s2, s3, s4, s5, s6]
      show 1 < ‖z‖ ∧ ‖z‖ < 2
      constructor
      · exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg z) (by rwa [one_pow])
      · exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (up.trans_eq (by norm_num))
    · have q : ∀ i j, pairQuotient z s(i, j)
          = (coord z i - coord z j)^2 / (coord z i * coord z j) := by
        intro i j
        have hi' := hne i
        have hj' := hne j
        show coord z i / coord z j + coord z j / coord z i - 2 = _
        field_simp
        try ring
      have e1 := edge312003 (coord z 0) (coord z 1) r hr hr'
        (by rw [hre]; exact a.1) (by rw [hre]; exact a.2)
        (by rw [him]; exact a'.1) (by rw [him]; exact a'.2)
        (by rw [hre]; exact b.1) (by rw [hre]; exact b.2)
        (by rw [him]; exact b'.1) (by rw [him]; exact b'.2)
      have e2 := edge312003 (coord z 2) (coord z 1) r hr hr'
        (by rw [hre]; exact c.1) (by rw [hre]; exact c.2)
        (by rw [him]; exact c'.1) (by rw [him]; exact c'.2)
        (by rw [hre]; exact b.1) (by rw [hre]; exact b.2)
        (by rw [him]; exact b'.1) (by rw [him]; exact b'.2)
      have h12 : (s(0,1) : Sym2 (Fin 3)) ≠ s(1,2) := by decide
      rw [integrand, if_pos hne]
      simp only [Finset.prod_pair h12, Finset.prod_empty, mul_one, q]
      simp only [norm_mul, norm_div, norm_pow]
      rw [norm_sub_rev (coord z 1) (coord z 2), mul_comm ‖coord z 1‖ ‖coord z 2‖]
      calc 1/(36*r^2) = 1/(6*r) * (1/(6*r)) := by ring
        _ ≤ _ := mul_le_mul e1 e2 (by positivity) (by positivity)
  refine ⟨S, hm, fun z hz => (key z hz).1, fun z hz => (key z hz).2.1, ?_⟩
  calc ENNReal.ofReal (1/360000)
      = ENNReal.ofReal (1/(36*r^2)) * volume S := by
        rw [hv, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : r ≠ 0 := hr.ne'
        field_simp
        try ring
    _ = ∫⁻ _ in S, ENNReal.ofReal (1/(36*r^2)) := (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' hm fun z hz =>
        (ENNReal.ofReal_le_ofReal (key z hz).2.2).trans_eq (ofReal_norm_eq_enorm _)

theorem OMA.solution : type_of% @OMA.S_mo_312003.main := by
  refine ⟨3, by norm_num, {s(0,1), s(1,2)}, ∅, by decide, by simp, by simp [Matching], ?_⟩
  apply integral_undef
  intro hint
  have hr : ∀ k : ℕ, (0 : ℝ) < (1/4)^k/10 := fun k => by positivity
  have hr' : ∀ k : ℕ, ((1 : ℝ)/4)^k/10 ≤ 1/10 := fun k => by
    have : ((1 : ℝ)/4)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  choose S hm hsub hx hb using fun k => box312003 _ (hr k) (hr' k)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    refine (pairwise_disjoint_on S).2 fun j k hjk => ?_
    rw [Set.disjoint_left]
    intro z hj hk
    have h1 := (hx j z hj).1
    have h2 := (hx k z hk).2
    have h3 : ((1 : ℝ)/4)^k ≤ (1/4)^(j+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hjk)
    rw [pow_succ] at h3
    have h4 : (0 : ℝ) < (1/4)^j := by positivity
    linarith
  have h := lintegral_mono_set (μ := volume)
    (f := fun z => ‖integrand {s(0,1), s(1,2)} ∅ z‖ₑ) (Set.iUnion_subset hsub)
  rw [lintegral_iUnion hm hdisj] at h
  have h5 := lt_of_le_of_lt ((ENNReal.tsum_le_tsum hb).trans h) hint.hasFiniteIntegral
  rw [ENNReal.tsum_const_eq_top_of_ne_zero
    (ENNReal.ofReal_pos.2 (by norm_num)).ne'] at h5
  exact lt_irrefl _ h5
