import OMAStatements.S_mo_441273
import Mathlib

open Filter Topology
open scoped ContDiff

noncomputable def G6w (v t : ℝ) : ℝ :=
  Real.smoothTransition ((1 + v) - t) +
    Real.smoothTransition (0 - t) * (Real.smoothTransition v * Real.sin v)

theorem G6_bound (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y, |iteratedDeriv n Real.smoothTransition y| ≤ M := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun y => ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg y)]
    exact Real.smoothTransition.le_one y
  · have hc : Continuous (iteratedDeriv n Real.smoothTransition) :=
      ContDiff.continuous_iteratedDeriv' n (contDiff_infty.mp hsm n)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨|C| + 1, by positivity, fun y => ?_⟩
    by_cases hy : y ∈ Set.Icc (0:ℝ) 1
    · have h1 := hC y hy
      rw [Real.norm_eq_abs] at h1
      linarith [le_abs_self C]
    · have hz : iteratedDeriv n Real.smoothTransition y = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with hy | hy
        · have he : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
            filter_upwards [Iio_mem_nhds hy] with z hz
            exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
          rw [he.iteratedDeriv_eq n, iteratedDeriv_const, if_neg hn.ne']
        · have he : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (1:ℝ) := by
            filter_upwards [Ioi_mem_nhds hy] with z hz
            exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
          rw [he.iteratedDeriv_eq n, iteratedDeriv_const, if_neg hn.ne']
      rw [hz, abs_zero]
      positivity

theorem G6_cutoff : OMA.S_mo_441273.Cutoff 1 G6w := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold OMA.S_mo_441273.Cutoff
  refine ⟨fun v => ?_, fun t => ?_, fun v t h1 h2 => ?_, fun v t h1 => ?_, fun n => ?_⟩
  · show ContDiff ℝ ∞ (fun t => Real.smoothTransition ((1 + v) - t) +
      Real.smoothTransition (0 - t) * (Real.smoothTransition v * Real.sin v))
    exact (hsm.comp (contDiff_const.sub contDiff_id)).add
      ((hsm.comp (contDiff_const.sub contDiff_id)).mul contDiff_const)
  · show ContDiff ℝ ∞ (fun v => Real.smoothTransition ((1 + v) - t) +
      Real.smoothTransition (0 - t) * (Real.smoothTransition v * Real.sin v))
    exact (hsm.comp ((contDiff_const.add contDiff_id).sub contDiff_const)).add
      (contDiff_const.mul (hsm.mul Real.contDiff_sin))
  · simp only [G6w]
    rw [Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 1 + v - t by linarith),
      Real.smoothTransition.zero_of_nonpos (show 0 - t ≤ 0 by linarith)]
    ring
  · simp only [G6w]
    rw [Real.smoothTransition.zero_of_nonpos (show 1 + v - t ≤ 0 by linarith)]
    by_cases hv : v ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos hv]; ring
    · rw [Real.smoothTransition.zero_of_nonpos (show 0 - t ≤ 0 by linarith)]; ring
  · obtain ⟨M, hM, hb⟩ := G6_bound n
    refine ⟨2 * M, by positivity, fun v t => ?_⟩
    simp only [one_pow, div_one]
    set c : ℝ := Real.smoothTransition v * Real.sin v with hc
    have hsn : ContDiff ℝ n Real.smoothTransition := contDiff_infty.mp hsm n
    have e : G6w v = (fun z => Real.smoothTransition ((1 + v) - z)) +
        (fun z => Real.smoothTransition (0 - z) * c) := by
      funext z; rfl
    have key : iteratedDeriv n (G6w v) t =
        (-1 : ℝ) ^ n • iteratedDeriv n Real.smoothTransition ((1 + v) - t) +
        ((-1 : ℝ) ^ n • iteratedDeriv n Real.smoothTransition (0 - t)) * c := by
      have c1 : ContDiffAt ℝ n (fun z : ℝ => Real.smoothTransition ((1 + v) - z)) t :=
        (hsn.comp (contDiff_const.sub contDiff_id)).contDiffAt
      have c2 : ContDiffAt ℝ n (fun z : ℝ => Real.smoothTransition (0 - z) * c) t :=
        ((hsn.comp (contDiff_const.sub contDiff_id)).mul contDiff_const).contDiffAt
      rw [e, iteratedDeriv_add c1 c2,
        iteratedDeriv_mul_const_field, iteratedDeriv_comp_const_sub,
        iteratedDeriv_comp_const_sub]
    have h1 : ∀ y, |(-1 : ℝ) ^ n • iteratedDeriv n Real.smoothTransition y| ≤ M := by
      intro y
      rw [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hb y
    have h3 : |c| ≤ 1 := by
      rw [hc, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg v)]
      have ha := Real.smoothTransition.le_one v
      have hb' := Real.abs_sin_le_one v
      have hn := Real.smoothTransition.nonneg v
      nlinarith [abs_nonneg (Real.sin v)]
    rw [key, Real.norm_eq_abs]
    have h4 := abs_add_le ((-1 : ℝ) ^ n • iteratedDeriv n Real.smoothTransition ((1 + v) - t))
      (((-1 : ℝ) ^ n • iteratedDeriv n Real.smoothTransition (0 - t)) * c)
    rw [abs_mul] at h4
    have h5 := h1 ((1 + v) - t)
    have h6 := h1 (0 - t)
    have h7 : |(-1 : ℝ) ^ n • iteratedDeriv n Real.smoothTransition (0 - t)| * |c| ≤ M * 1 :=
      mul_le_mul h6 h3 (abs_nonneg _) hM.le
    linarith

open OMA.S_mo_441273 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro h
  obtain ⟨C, hC, hb⟩ := h 1 one_pos G6w G6_cutoff
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 1)
  have hk1 : (1:ℝ) < k := lt_of_le_of_lt (le_max_right C 1) hk
  have hkC : C < k := lt_of_le_of_lt (le_max_left C 1) hk
  set v : ℝ := 2 * Real.pi * k with hv
  have hvk : (k:ℝ) < v := by rw [hv]; nlinarith [Real.pi_gt_three]
  have hv1 : (1:ℝ) < v := by linarith
  have hd : HasDerivAt (fun x => G6w x (-1)) 1 v := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + Real.sin x) (Real.cos v) v :=
      (Real.hasDerivAt_sin v).const_add 1
    have hcos : Real.cos v = 1 := by
      rw [show v = (k:ℝ) * (2 * Real.pi) by rw [hv]; ring]
      exact Real.cos_nat_mul_two_pi k
    rw [hcos] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv1] with x hx
    have hx' : (1:ℝ) < x := hx
    simp only [G6w]
    rw [Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 1 + x - (-1) by linarith),
      Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 0 - (-1) by norm_num),
      Real.smoothTransition.one_of_one_le hx'.le]
    ring
  have h2 := hb v (-1) hv1
  rw [hd.deriv, norm_one] at h2
  have h3 : C / v < 1 := (div_lt_one (by linarith)).2 (by linarith)
  linarith
