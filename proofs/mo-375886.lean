import OMAStatements.S_mo_375886
import Mathlib
namespace OMA.Aux375886
open Complex

noncomputable def em_Lam (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) ^ (-s) + ((n : ℂ) + 1) ^ (-s)) / 2 - ((n : ℂ) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (s - 1)
    - (-s * ((n : ℂ) + 1) ^ (-s - 1) + s * (n : ℂ) ^ (-s - 1)) / 12

noncomputable def em_hpow (r : ℂ) (hr : r ≠ 0) {x : ℝ} (hx : 0 < x) (r' : ℂ) (hr' : r - 1 = r') :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (x : ℂ) ^ r') x := by
  rw [← hr']; exact hasDerivAt_ofReal_cpow_const hx.ne' hr

noncomputable def em_ne (s : ℂ) (hs : 0 < s.im) (k : ℝ) : -s - k ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

noncomputable def em_poly (n : ℝ) (x : ℝ) (q : ℂ → ℂ) (q' : ℂ) (h : HasDerivAt q q' ((x : ℂ) - n)) :
    HasDerivAt (fun y : ℝ => q ((y : ℂ) - n)) q' x := by
  have h1 : HasDerivAt (fun z : ℂ => q (z - n)) q' (x : ℂ) := by
    have := HasDerivAt.comp (x : ℂ) h ((hasDerivAt_id (x : ℂ)).sub_const (n : ℂ))
    rw [mul_one] at this; exact this
  exact h1.comp_ofReal

noncomputable def em_H (s : ℂ) (n : ℝ) (x : ℝ) : ℂ :=
  let t : ℂ := (x : ℂ) - n
  (-(t ^ 2 * (1 - t) ^ 2) / 24) * (-s * (s + 1) * (s + 2) * (x : ℂ) ^ (-s - 3))
  - (-(t * (1 - t) * (1 - 2 * t)) / 12) * (s * (s + 1) * (x : ℂ) ^ (-s - 2))
  + (-(1 - 6 * t + 6 * t ^ 2) / 12) * (-s * (x : ℂ) ^ (-s - 1))
  - ((1 - 2 * t) / 2) * (x : ℂ) ^ (-s) - (x : ℂ) ^ (1 - s) / (1 - s)

noncomputable def em_H_deriv (s : ℂ) (hs : 0 < s.im) (n : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (em_H s n)
      ((-(((x : ℂ) - n) ^ 2 * (1 - ((x : ℂ) - n)) ^ 2) / 24) *
        (s * (s + 1) * (s + 2) * (s + 3)) * (x : ℂ) ^ (-s - 4)) x := by
  have h0 := em_hpow (-s) (by simpa using em_ne s hs 0) hx (-s - 1) (by ring)
  have h1 := em_hpow (-s - 1) (by simpa using em_ne s hs 1) hx (-s - 2) (by ring)
  have h2 := em_hpow (-s - 2) (by simpa using em_ne s hs 2) hx (-s - 3) (by ring)
  have h3 := em_hpow (-s - 3) (by simpa using em_ne s hs 3) hx (-s - 4) (by ring)
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hg := em_hpow (1 - s) hs1 hx (-s) (by ring)
  have p0 := em_poly n x (fun t => -(t ^ 2 * (1 - t) ^ 2) / 24) _
    ((((hasDerivAt_id' ((x : ℂ) - n)).fun_pow 2).fun_mul (((hasDerivAt_id' ((x : ℂ) - n)).const_sub 1).fun_pow 2)).fun_neg.div_const 24)
  have p1 := em_poly n x (fun t => -(t * (1 - t) * (1 - 2 * t)) / 12) _
    (((((hasDerivAt_id' ((x : ℂ) - n)).fun_mul ((hasDerivAt_id' ((x : ℂ) - n)).const_sub 1)).fun_mul
      (((hasDerivAt_id' ((x : ℂ) - n)).const_mul 2).const_sub 1))).fun_neg.div_const 12)
  have p2 := em_poly n x (fun t => -(1 - 6 * t + 6 * t ^ 2) / 12) _
    (((((hasDerivAt_id' ((x : ℂ) - n)).const_mul 6).const_sub 1).fun_add
      (((hasDerivAt_id' ((x : ℂ) - n)).fun_pow 2).const_mul 6)).fun_neg.div_const 12)
  have p3 := em_poly n x (fun t => (1 - 2 * t) / 2) _
    ((((hasDerivAt_id' ((x : ℂ) - n)).const_mul 2).const_sub 1).div_const 2)
  have hH := ((((p0.mul (h3.const_mul (-s * (s + 1) * (s + 2)))).sub
    (p1.mul (h2.const_mul (s * (s + 1))))).add (p2.mul (h1.const_mul (-s)))).sub
    (p3.mul (em_hpow (-s) (by simpa using em_ne s hs 0) hx (-s - 1) (by ring)))).sub
    (hg.div_const (1 - s))
  refine HasDerivAt.congr_deriv (f := em_H s n) hH ?_
  rw [mul_div_cancel_left₀ _ hs1]
  generalize (x : ℂ) - (n : ℂ) = T
  ring

noncomputable def em_Lam_int (s : ℂ) (hs : 0 < s.im) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (n : ℝ)..(n : ℝ) + 1, (-(((x : ℂ) - (n : ℝ)) ^ 2 * (1 - ((x : ℂ) - (n : ℝ))) ^ 2) / 24) *
        (s * (s + 1) * (s + 2) * (s + 3)) * (x : ℂ) ^ (-s - 4) = em_Lam s n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ x ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1), 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := em_H s n)
    (fun x hx => em_H_deriv s hs n (hpos x hx))]
  · simp only [em_H, em_Lam]
    push_cast
    have e1 : ((n : ℂ) + 1 - n) = 1 := by ring
    have e0 : ((n : ℂ) - n) = 0 := by ring
    rw [e1, e0]
    have hi : ((1 : ℂ) - s)⁻¹ = -(s - 1)⁻¹ := by rw [← inv_neg, neg_sub]
    simp only [div_eq_mul_inv _ ((1 : ℂ) - s), hi]
    ring
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have h4 := (em_hpow (-s - 4) (by simpa using em_ne s hs 4) (hpos x hx) (-s - 5) (by ring)).continuousAt
    have hc : ContinuousAt (fun y : ℝ => (y : ℂ)) x := Complex.continuous_ofReal.continuousAt
    exact (((((hc.sub continuousAt_const).pow 2).mul
      ((continuousAt_const.sub (hc.sub continuousAt_const)).pow 2)).neg.div_const 24).mul
      continuousAt_const).mul h4

noncomputable def em_P_bound (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ‖(-(((u : ℂ)) ^ 2 * (1 - (u : ℂ)) ^ 2) / 24)‖ ≤ 1 / 384 := by
  have e : (-(((u : ℂ)) ^ 2 * (1 - (u : ℂ)) ^ 2) / 24) = (((u * (1 - u)) * (u * (1 - u)) / 24 : ℝ) : ℂ) * (-1) := by
    push_cast; ring
  have hq : 0 ≤ u * (1 - u) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hq2 : u * (1 - u) ≤ 1 / 4 := by linarith [sq_nonneg (u - 1/2)]
  have hm := mul_le_mul hq2 hq2 hq (by norm_num)
  rw [e, norm_mul, norm_neg, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (mul_nonneg hq hq) (by norm_num))]
  linarith

noncomputable def em_Lam_bound (s : ℂ) (hs : 0 < s.im) (h1 : -4 < s.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖em_Lam s n‖ ≤ ‖s * (s + 1) * (s + 2) * (s + 3)‖ / 384 * (n : ℝ) ^ (-(s.re + 4)) := by
  rw [← em_Lam_int s hs n hn]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖s * (s + 1) * (s + 2) * (s + 3)‖ / 384 * (n : ℝ) ^ (-(s.re + 4))) ?_).trans
    (le_of_eq ?_)
  swap
  · rw [add_sub_cancel_left, abs_one, mul_one]
  intro x hx
  rw [Set.uIoc_of_le (le_add_of_nonneg_right zero_le_one)] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  rw [norm_mul, norm_mul]
  have hP := em_P_bound (x - n) (by linarith [hx.1]) (by linarith [hx.2])
  rw [Complex.ofReal_sub] at hP
  have hpow : ‖(x : ℂ) ^ (-s - 4)‖ ≤ (n : ℝ) ^ (-(s.re + 4)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, show (-s - 4).re = -(s.re + 4) by simp; ring]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hx.1.le (by linarith)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hP (norm_nonneg _)) hpow (norm_nonneg _)
    (mul_nonneg (by norm_num) (norm_nonneg _))).trans (le_of_eq ?_)
  ring

open Filter Topology

noncomputable def em_tel (s : ℂ) (N K : ℕ) :
    ∑ k ∈ Finset.range K, em_Lam s (k + N) =
      ∑ k ∈ Finset.range K, ((k + N : ℕ) : ℂ) ^ (-s) - (N : ℂ) ^ (-s) / 2 + ((K + N : ℕ) : ℂ) ^ (-s) / 2
      - ((N : ℂ) ^ (1 - s) - ((K + N : ℕ) : ℂ) ^ (1 - s)) / (s - 1)
      - (s * (N : ℂ) ^ (-s - 1) - s * ((K + N : ℕ) : ℂ) ^ (-s - 1)) / 12 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have e : ((K + 1 + N : ℕ) : ℂ) = ((K + N : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [e]
    simp only [em_Lam]
    ring

noncomputable def em_tendsto0 (r : ℂ) (hr : r.re < 0) (N : ℕ) :
    Tendsto (fun K : ℕ => ((K + N : ℕ) : ℂ) ^ r) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun K : ℕ => ((K + N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
  have h2 := (tendsto_rpow_neg_atTop (y := -r.re) (by linarith)).comp h1
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  simp only [Function.comp, neg_neg]
  have hpos : (0 : ℝ) < ((K + N : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((K + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + N)
    linarith
  rw [← Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp

noncomputable def em_Lam_bound2 (s : ℂ) (hs : 0 < s.im) (h1 : -2 < s.re) (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    ‖em_Lam s (k + N)‖ ≤ ‖s * (s + 1) * (s + 2) * (s + 3)‖ / 384 * (1 / ((k : ℝ) + 1) ^ 2) := by
  refine (em_Lam_bound s hs (by linarith) (k + N) (by omega)).trans
    (mul_le_mul_of_nonneg_left ?_ (div_nonneg (norm_nonneg _) (by norm_num)))
  have hx : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N)
  calc ((k + N : ℕ) : ℝ) ^ (-(s.re + 4)) ≤ ((k + N : ℕ) : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = 1 / ((k + N : ℕ) : ℝ) ^ 2 := by
        rw [Real.rpow_neg (by linarith), one_div]; norm_cast
    _ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
        refine one_div_le_one_div_of_le (pow_pos (Nat.cast_add_one_pos k) 2)
          (pow_le_pow_left₀ (Nat.cast_add_one_pos k).le ?_ 2)
        exact_mod_cast (show k + 1 ≤ k + N by omega)

noncomputable def em_summable_bound : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  simpa using this

noncomputable def em_Lam_summable (s : ℂ) (hs : 0 < s.im) (h1 : -2 < s.re) (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun k : ℕ => em_Lam s (k + N)) :=
  Summable.of_norm_bounded (em_summable_bound.mul_left _) (fun k => em_Lam_bound2 s hs h1 N hN k)

noncomputable def EMmain (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1)
    + s * (N : ℂ) ^ (-s - 1) / 12

noncomputable def em_re_gt_one (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 0 < s.im) (h1 : 1 < s.re) :
    riemannZeta s = EMmain N s + ∑' k : ℕ, em_Lam s (k + N) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h1; simp at h1; linarith
  have hsum : Summable (fun n : ℕ => (n : ℂ) ^ (-s)) := by
    have := Complex.summable_one_div_nat_cpow.mpr h1
    refine this.congr fun n => ?_
    rw [Complex.cpow_neg, one_div]
  have hz : riemannZeta s = ∑' n : ℕ, (n : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow h1]
    congr 1; funext n; rw [Complex.cpow_neg, one_div]
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hfin : ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  have hA : Summable (fun k : ℕ => ((k + N : ℕ) : ℂ) ^ (-s)) := by
    have := (summable_nat_add_iff N).mpr hsum
    simpa using this

  have hL := (em_Lam_summable s hs (by linarith) N hN).hasSum.tendsto_sum_nat
  have hR : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, em_Lam s (k + N)) atTop
      (𝓝 ((∑' k : ℕ, ((k + N : ℕ) : ℂ) ^ (-s)) - (N : ℂ) ^ (-s) / 2 + 0 / 2
        - ((N : ℂ) ^ (1 - s) - 0) / (s - 1) - (s * (N : ℂ) ^ (-s - 1) - s * 0) / 12)) := by
    simp_rw [em_tel]
    refine ((((hA.hasSum.tendsto_sum_nat.sub tendsto_const_nhds).add
      ((em_tendsto0 (-s) (by simp; linarith) N).div_const 2)).sub
      ((tendsto_const_nhds.sub (em_tendsto0 (1 - s) (by simp; linarith) N)).div_const (s - 1))).sub
      ((tendsto_const_nhds.sub ((em_tendsto0 (-s - 1) (by simp; linarith) N).const_mul s)).div_const 12))
  have hEq := tendsto_nhds_unique hL hR
  rw [hEq, hz, ← hsplit, hfin, EMmain]
  ring

noncomputable def em_tail (N : ℕ) (hN : 2 ≤ N) (a : ℝ) (ha : 1 < a) :
    Summable (fun k : ℕ => ((k + N : ℕ) : ℝ) ^ (-a)) ∧
    ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ (-a) ≤ ((N : ℝ) - 1) ^ (1 - a) / (a - 1) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hnn : ∀ k : ℕ, 0 ≤ ((k + N : ℕ) : ℝ) ^ (-a) := fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, ((k + N : ℕ) : ℝ) ^ (-a) ≤
      ((N : ℝ) - 1) ^ (1 - a) / (a - 1) := by
    intro K
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-a)) (Set.Icc ((N : ℝ) - 1) ((N : ℝ) - 1 + K)) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
    have hs := hanti.sum_le_integral
    have heq : ∑ i ∈ Finset.range K, ((N : ℝ) - 1 + ((i + 1 : ℕ) : ℝ)) ^ (-a) =
        ∑ k ∈ Finset.range K, ((k + N : ℕ) : ℝ) ^ (-a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
    rw [heq] at hs
    refine hs.trans ?_
    have h0 : (0 : ℝ) ∉ Set.uIcc ((N : ℝ) - 1) ((N : ℝ) - 1 + K) := by
      rw [Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg K))]
      intro h; linarith [h.1]
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    have hb : 0 ≤ ((N : ℝ) - 1 + K) ^ (-a + 1) := by
      apply Real.rpow_nonneg; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
    have e : (1 - a) = (-a + 1) := by ring
    rw [e]
    have key : (((N : ℝ) - 1 + K) ^ (-a + 1) - ((N : ℝ) - 1) ^ (-a + 1)) / (-a + 1) =
        (((N : ℝ) - 1) ^ (-a + 1) - ((N : ℝ) - 1 + K) ^ (-a + 1)) / (a - 1) := by
      rw [show -a + 1 = -(a - 1) by ring, div_neg, ← neg_div, neg_sub]
    rw [key]
    exact div_le_div_of_nonneg_right (sub_le_self _ hb) (by linarith)
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

noncomputable def em_U (R : ℝ) : Set ℂ := {w | -2 < w.re ∧ w.re < R ∧ 0 < w.im ∧ w.im < R}

noncomputable def em_U_open (R : ℝ) : IsOpen (em_U R) := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)))

noncomputable def em_U_convex (R : ℝ) : Convex ℝ (em_U R) := by
  have : em_U R = {w : ℂ | -2 < w.re} ∩ {w : ℂ | w.re < R} ∩ {w : ℂ | 0 < w.im} ∩ {w : ℂ | w.im < R} := by
    ext w; simp [em_U, and_assoc]
  rw [this]
  exact (((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    (convex_halfSpace_im_gt _)).inter (convex_halfSpace_im_lt _)

noncomputable def em_ne_one (w : ℂ) (hw : 0 < w.im) : w - 1 ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

noncomputable def em_cpow_diff (m : ℂ) (hm : m ≠ 0) (c : ℂ) (w : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => m ^ (c - w)) w :=
  DifferentiableAt.const_cpow ((differentiableAt_const c).sub differentiableAt_id) (Or.inl hm)

noncomputable def em_Lam_diff (m : ℕ) (hm : 1 ≤ m) (w : ℂ) (hw : 0 < w.im) :
    DifferentiableAt ℂ (fun w => em_Lam w m) w := by
  have h0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have a0 := em_cpow_diff (m : ℂ) h0 0 w
  have a1 := em_cpow_diff ((m : ℂ) + 1) h1 0 w
  have b0 := em_cpow_diff (m : ℂ) h0 1 w
  have b1 := em_cpow_diff ((m : ℂ) + 1) h1 1 w
  have c0 := em_cpow_diff (m : ℂ) h0 (-1) w
  have c1 := em_cpow_diff ((m : ℂ) + 1) h1 (-1) w
  simp only [zero_sub] at a0 a1
  have e1 : ∀ x : ℂ, -x - 1 = -1 - x := fun x => by ring
  unfold em_Lam
  simp only [e1]
  exact (((a0.add a1).div_const 2).sub ((b0.sub b1).div (differentiableAt_id.sub_const 1)
    (em_ne_one w hw))).sub ((((differentiableAt_id.neg).mul c1).add
    (differentiableAt_id.mul c0)).div_const 12)

noncomputable def em_EM_diff (N : ℕ) (hN : 1 ≤ N) (w : ℂ) (hw : 0 < w.im) :
    DifferentiableAt ℂ (fun w => EMmain N w) w := by
  have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have a0 := em_cpow_diff (N : ℂ) h0 0 w
  have b0 := em_cpow_diff (N : ℂ) h0 1 w
  have c0 := em_cpow_diff (N : ℂ) h0 (-1) w
  simp only [zero_sub] at a0
  have hsum : DifferentiableAt ℂ (fun w : ℂ => ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-w)) w := by
    apply DifferentiableAt.fun_sum
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Ico.mp hn).1; exact_mod_cast (by omega : n ≠ 0)
    simpa using em_cpow_diff (n : ℂ) hn0 0 w
  have e1 : ∀ x : ℂ, -x - 1 = -1 - x := fun x => by ring
  unfold EMmain
  simp only [e1]
  exact ((hsum.add (a0.div_const 2)).add (b0.div (differentiableAt_id.sub_const 1)
    (em_ne_one w hw))).add ((differentiableAt_id.mul c0).div_const 12)

noncomputable def em_poly_bound (R : ℝ) (hR : 2 ≤ R) (w : ℂ) (hw : w ∈ em_U R) :
    ‖w * (w + 1) * (w + 2) * (w + 3)‖ ≤ (2 * R + 3) ^ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hw0 : ‖w‖ ≤ 2 * R := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have := abs_le.mpr (show -R ≤ w.re ∧ w.re ≤ R from ⟨by linarith, by linarith⟩)
    have := abs_le.mpr (show -R ≤ w.im ∧ w.im ≤ R from ⟨by linarith, by linarith⟩)
    linarith
  have hj : ∀ j : ℝ, 0 ≤ j → j ≤ 3 → ‖w + (j : ℂ)‖ ≤ 2 * R + 3 := by
    intro j hj0 hj3
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj0]; linarith
  have e1 := hj 1 (by norm_num) (by norm_num)
  have e2 := hj 2 (by norm_num) (by norm_num)
  have e3 := hj 3 (by norm_num) (by norm_num)
  push_cast at e1 e2 e3
  rw [norm_mul, norm_mul, norm_mul]
  have : ‖w‖ ≤ 2 * R + 3 := by linarith
  have hc : 0 ≤ 2 * R + 3 := by linarith
  calc ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ ≤ (2 * R + 3) * (2 * R + 3) * (2 * R + 3) * (2 * R + 3) :=
        mul_le_mul (mul_le_mul (mul_le_mul this e1 (norm_nonneg _) hc) e2 (norm_nonneg _)
          (mul_nonneg hc hc)) e3 (norm_nonneg _) (mul_nonneg (mul_nonneg hc hc) hc)
    _ = _ := by ring

noncomputable def em_identity (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h1 : -2 < s.re) (h2 : 0 < s.im) :
    riemannZeta s = EMmain N s + ∑' k : ℕ, em_Lam s (k + N) := by
  set R : ℝ := ‖s‖ + 3 with hRdef
  have hR : 3 ≤ R := by have := norm_nonneg s; linarith
  have hsU : s ∈ em_U R := by
    refine ⟨h1, ?_, h2, ?_⟩
    · have := Complex.re_le_norm s; linarith
    · have := Complex.im_le_norm s; linarith
  have hfd : DifferentiableOn ℂ riemannZeta (em_U R) := fun w hw =>
    (differentiableAt_riemannZeta (by intro h; rw [h] at hw; simp [em_U] at hw)).differentiableWithinAt
  have hgd : DifferentiableOn ℂ (fun w => EMmain N w + ∑' k : ℕ, em_Lam w (k + N)) (em_U R) := by
    apply DifferentiableOn.add
    · exact fun w hw => (em_EM_diff N hN w hw.2.2.1).differentiableWithinAt
    · refine differentiableOn_tsum_of_summable_norm
        (u := fun k : ℕ => (2 * R + 3) ^ 4 / 384 * (1 / ((k : ℝ) + 1) ^ 2))
        (em_summable_bound.mul_left _) (fun k w hw => (em_Lam_diff (k + N) (by omega) w
          hw.2.2.1).differentiableWithinAt) (em_U_open R) ?_
      intro k w hw
      refine (em_Lam_bound2 w hw.2.2.1 hw.1 N hN k).trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (em_poly_bound R (by linarith) w hw)
        (by norm_num)) (one_div_nonneg.mpr (sq_nonneg _))
  have hz0 : (2 + Complex.I : ℂ) ∈ em_U R := by
    refine ⟨by norm_num, by norm_num <;> linarith, by norm_num, by norm_num <;> linarith⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 + Complex.I)] (fun w => EMmain N w + ∑' k : ℕ, em_Lam w (k + N)) := by
    have hV : IsOpen {w : ℂ | 1 < w.re ∧ 0 < w.im} := by
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    filter_upwards [hV.mem_nhds (by simp : (2 + Complex.I : ℂ) ∈ {w : ℂ | 1 < w.re ∧ 0 < w.im})]
      with w hw
    exact em_re_gt_one N hN w hw.2 hw.1
  exact (hfd.analyticOnNhd (em_U_open R)).eqOn_of_preconnected_of_eventuallyEq
    (hgd.analyticOnNhd (em_U_open R)) (em_U_convex R).isPreconnected hz0 hev hsU

noncomputable def zeta_EM (N : ℕ) (hN : 2 ≤ N) (s : ℂ) (h1 : -2 < s.re) (h2 : 0 < s.im) :
    ‖riemannZeta s - EMmain N s‖ ≤
      ‖s * (s + 1) * (s + 2) * (s + 3)‖ / 384 * (((N : ℝ) - 1) ^ (-(s.re + 3)) / (s.re + 3)) := by
  rw [em_identity N (by omega) s h1 h2, add_sub_cancel_left]
  obtain ⟨hsum, htail⟩ := em_tail N hN (s.re + 4) (by linarith)
  set C := ‖s * (s + 1) * (s + 2) * (s + 3)‖ / 384
  have hb : ∀ k : ℕ, ‖em_Lam s (k + N)‖ ≤ C * ((k + N : ℕ) : ℝ) ^ (-(s.re + 4)) :=
    fun k => em_Lam_bound s h2 (by linarith) (k + N) (by omega)
  have hnorm : Summable (fun k : ℕ => ‖em_Lam s (k + N)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb (hsum.mul_left C)
  calc ‖∑' k : ℕ, em_Lam s (k + N)‖ ≤ ∑' k : ℕ, ‖em_Lam s (k + N)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, C * ((k + N : ℕ) : ℝ) ^ (-(s.re + 4)) := hnorm.tsum_le_tsum hb (hsum.mul_left C)
    _ = C * ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ (-(s.re + 4)) := tsum_mul_left
    _ ≤ C * (((N : ℝ) - 1) ^ (1 - (s.re + 4)) / (s.re + 4 - 1)) :=
        mul_le_mul_of_nonneg_left htail (div_nonneg (norm_nonneg _) (by norm_num))
    _ = C * (((N : ℝ) - 1) ^ (-(s.re + 3)) / (s.re + 3)) := by
        rw [show (1 : ℝ) - (s.re + 4) = -(s.re + 3) by ring, show s.re + 4 - 1 = s.re + 3 by ring]

noncomputable def SS : ℕ := 18446744073709551616

noncomputable def SS_pos : (0 : ℝ) < (SS : ℝ) := by unfold SS; norm_num

structure CB where
  x : ℤ
  y : ℤ
  r : ℕ
deriving DecidableEq

noncomputable def CB.c (b : CB) : ℂ := ⟨(b.x : ℝ) / SS, (b.y : ℝ) / SS⟩

noncomputable def CB.mem (z : ℂ) (b : CB) : Prop := ‖z - b.c‖ ≤ (b.r : ℝ) / SS

noncomputable def CB.add (a b : CB) : CB := ⟨a.x + b.x, a.y + b.y, a.r + b.r⟩

noncomputable def CB.neg (a : CB) : CB := ⟨-a.x, -a.y, a.r⟩

noncomputable def nrm2 (a b : ℕ) : ℕ := max a b + (min a b + 1) / 2

noncomputable def CB.nrm (a : CB) : ℕ := nrm2 a.x.natAbs a.y.natAbs

noncomputable def CB.mul (a b : CB) : CB :=
  ⟨(a.x * b.x - a.y * b.y) / (SS : ℤ), (a.x * b.y + a.y * b.x) / (SS : ℤ),
   (a.nrm * b.r + b.nrm * a.r + a.r * b.r) / SS + 3⟩

noncomputable def CB.divN (a : CB) (m : ℕ) : CB := ⟨a.x / (m : ℤ), a.y / (m : ℤ), a.r / m + 3⟩

noncomputable def int_div_err (x d : ℤ) (hd : 0 < d) :
    0 ≤ (x : ℝ) / d - ((x / d : ℤ) : ℝ) ∧ (x : ℝ) / d - ((x / d : ℤ) : ℝ) < 1 := by
  have h1 := Int.mul_ediv_add_emod x d
  have h2 := Int.emod_nonneg x hd.ne'
  have h3 := Int.emod_lt_of_pos x hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (x : ℝ) / d - ((x / d : ℤ) : ℝ) = ((x % d : ℤ) : ℝ) / d := by
    rw [eq_div_iff hdR.ne', sub_mul, div_mul_cancel₀ _ hdR.ne']
    have : (x : ℝ) = (d : ℝ) * ((x / d : ℤ) : ℝ) + ((x % d : ℤ) : ℝ) := by exact_mod_cast h1.symm
    linarith
  rw [e]
  have h2' : (0 : ℝ) ≤ ((x % d : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((x % d : ℤ) : ℝ) < d := by exact_mod_cast h3
  exact ⟨div_nonneg h2' hdR.le, (div_lt_one hdR).2 h3'⟩

noncomputable def nat_div_up (T d : ℕ) (hd : 0 < d) : (T : ℝ) / d ≤ ((T / d : ℕ) : ℝ) + 1 := by
  have h1 := Nat.div_add_mod T d
  have h3 := Nat.mod_lt T hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have : (T : ℝ) = (d : ℝ) * ((T / d : ℕ) : ℝ) + ((T % d : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h3' : ((T % d : ℕ) : ℝ) < d := by exact_mod_cast h3
  nlinarith

noncomputable def nrm2_sq_aux (a b : ℕ) (h : a ≤ b) : a ^ 2 + b ^ 2 ≤ (b + (a + 1) / 2) ^ 2 := by
  have h2 : a ≤ 2 * ((a + 1) / 2) := by omega
  calc a ^ 2 + b ^ 2 = b ^ 2 + a * a := by ring
    _ ≤ b ^ 2 + b * (2 * ((a + 1) / 2)) := Nat.add_le_add_left (Nat.mul_le_mul h h2) _
    _ ≤ b ^ 2 + b * (2 * ((a + 1) / 2)) + ((a + 1) / 2) ^ 2 := Nat.le_add_right _ _
    _ = (b + (a + 1) / 2) ^ 2 := by ring

noncomputable def nrm2_sq (a b : ℕ) : a ^ 2 + b ^ 2 ≤ (nrm2 a b) ^ 2 := by
  unfold nrm2
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact nrm2_sq_aux a b h
  · rw [max_eq_left h, min_eq_right h, add_comm (a ^ 2)]
    exact nrm2_sq_aux b a h

noncomputable def CB.norm_c (a : CB) : ‖a.c‖ ≤ (a.nrm : ℝ) / SS := by
  have hS := SS_pos
  have hsq := nrm2_sq a.x.natAbs a.y.natAbs
  have hsqR : ((a.x : ℝ)) ^ 2 + ((a.y : ℝ)) ^ 2 ≤ ((a.nrm : ℝ)) ^ 2 := by
    have : ((a.x.natAbs ^ 2 + a.y.natAbs ^ 2 : ℕ) : ℝ) ≤ ((nrm2 a.x.natAbs a.y.natAbs ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hsq
    push_cast at this
    simpa [CB.nrm, Nat.cast_natAbs, Int.cast_abs, sq_abs] using this
  rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ (a.nrm : ℝ) / SS), Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply]
  simp only [CB.c]
  rw [div_pow]
  rw [le_div_iff₀ (by positivity)]
  have : ((a.x : ℝ) / SS * ((a.x : ℝ) / SS) + (a.y : ℝ) / SS * ((a.y : ℝ) / SS)) * (SS : ℝ) ^ 2
      = (a.x : ℝ) ^ 2 + (a.y : ℝ) ^ 2 := by field_simp
  rw [this]; exact hsqR

noncomputable def CB.add_sound {z w : ℂ} {a b : CB} (ha : CB.mem z a) (hb : CB.mem w b) :
    CB.mem (z + w) (a.add b) := by
  unfold CB.mem at *
  have : (a.add b).c = a.c + b.c := by
    apply Complex.ext <;> simp [CB.add, CB.c, add_div]
  rw [this]
  calc ‖z + w - (a.c + b.c)‖ = ‖(z - a.c) + (w - b.c)‖ := by ring_nf
    _ ≤ ‖z - a.c‖ + ‖w - b.c‖ := norm_add_le _ _
    _ ≤ (a.r : ℝ) / SS + (b.r : ℝ) / SS := add_le_add ha hb
    _ = ((a.add b).r : ℝ) / SS := by simp [CB.add, add_div]

noncomputable def CB.neg_sound {z : ℂ} {a : CB} (ha : CB.mem z a) : CB.mem (-z) a.neg := by
  unfold CB.mem at *
  have : a.neg.c = -a.c := by apply Complex.ext <;> simp [CB.neg, CB.c, neg_div]
  rw [this, show -z - -a.c = -(z - a.c) by ring, norm_neg]
  exact ha

noncomputable def mul_err1 {z w zc wc : ℂ} {ra rb : ℝ} (ha : ‖z - zc‖ ≤ ra) (hb : ‖w - wc‖ ≤ rb) (hra : 0 ≤ ra) :
    ‖z * w - zc * wc‖ ≤ ra * rb + ‖zc‖ * rb + ‖wc‖ * ra := by
  have : z * w - zc * wc = (z - zc) * (w - wc) + zc * (w - wc) + wc * (z - zc) := by ring
  rw [this]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  exact add_le_add (add_le_add (mul_le_mul ha hb (norm_nonneg _) hra)
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

noncomputable def mul_alg (A B ar br S : ℝ) :
    ar / S * (br / S) + A / S * (br / S) + B / S * (ar / S) = (A * br + B * ar + ar * br) / S / S := by
  ring

noncomputable def round_re (X q S : ℝ) (hS : 0 < S) (h : 0 ≤ X / S - q ∧ X / S - q < 1) : |(X / S - q) / S| ≤ 1 / S := by
  rw [abs_div, abs_of_pos hS, abs_of_nonneg h.1]
  exact div_le_div_of_nonneg_right h.2.le hS.le

noncomputable def mul_re_eq (a b : CB) : (a.c * b.c - (a.mul b).c).re
    = (((a.x * b.x - a.y * b.y : ℤ) : ℝ) / (SS:ℝ) - (((a.x * b.x - a.y * b.y) / (SS : ℤ) : ℤ) : ℝ)) / (SS:ℝ) := by
  simp only [CB.c, CB.mul, Complex.sub_re, Complex.mul_re, Int.cast_sub, Int.cast_mul]
  ring

noncomputable def mul_im_eq (a b : CB) : (a.c * b.c - (a.mul b).c).im
    = (((a.x * b.y + a.y * b.x : ℤ) : ℝ) / (SS:ℝ) - (((a.x * b.y + a.y * b.x) / (SS : ℤ) : ℤ) : ℝ)) / (SS:ℝ) := by
  simp only [CB.c, CB.mul, Complex.sub_im, Complex.mul_im, Int.cast_add, Int.cast_mul]
  ring

noncomputable def mul_r_eq (a b : CB) : (((((a.nrm * b.r + b.nrm * a.r + a.r * b.r) / SS : ℕ) : ℝ) + 1) / (SS:ℝ)) + (1 / (SS:ℝ) + 1 / (SS:ℝ))
    = ((a.mul b).r : ℝ) / (SS:ℝ) := by
  simp only [CB.mul, Nat.cast_add, Nat.cast_ofNat]; ring

noncomputable def CB.mul_sound {z w : ℂ} {a b : CB} (ha : CB.mem z a) (hb : CB.mem w b) :
    CB.mem (z * w) (a.mul b) := by
  unfold CB.mem at *
  have hS := SS_pos
  have hSi : (0 : ℤ) < (SS : ℤ) := by unfold SS; norm_num
  have hSZ : ((SS : ℤ) : ℝ) = (SS:ℝ) := Int.cast_natCast SS
  have har : (0:ℝ) ≤ (a.r : ℝ) / SS := div_nonneg (Nat.cast_nonneg _) hS.le
  have hbr : (0:ℝ) ≤ (b.r : ℝ) / SS := div_nonneg (Nat.cast_nonneg _) hS.le
  have e1 := mul_err1 ha hb har
  have h1 : ‖a.c‖ * (b.r / (SS:ℝ)) ≤ (a.nrm : ℝ) / (SS:ℝ) * (b.r / (SS:ℝ)) :=
    mul_le_mul_of_nonneg_right a.norm_c hbr
  have h2 : ‖b.c‖ * (a.r / (SS:ℝ)) ≤ (b.nrm : ℝ) / (SS:ℝ) * (a.r / (SS:ℝ)) :=
    mul_le_mul_of_nonneg_right b.norm_c har
  have e2 : ‖z * w - a.c * b.c‖ ≤ ((a.nrm * b.r + b.nrm * a.r + a.r * b.r : ℕ) : ℝ) / (SS:ℝ) / (SS:ℝ) := by
    refine (e1.trans (add_le_add (add_le_add le_rfl h1) h2)).trans (le_of_eq ?_)
    rw [mul_alg, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have e3 := div_le_div_of_nonneg_right (nat_div_up (a.nrm * b.r + b.nrm * a.r + a.r * b.r) SS
    (by unfold SS; norm_num)) hS.le
  have hre := int_div_err (a.x * b.x - a.y * b.y) SS hSi
  have him := int_div_err (a.x * b.y + a.y * b.x) SS hSi
  rw [hSZ] at hre him
  have e4 : ‖a.c * b.c - (a.mul b).c‖ ≤ 1 / (SS:ℝ) + 1 / (SS:ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hr := mul_re_eq a b
    have hi := mul_im_eq a b
    rw [hr, hi]
    exact add_le_add (round_re _ _ _ hS hre) (round_re _ _ _ hS him)
  calc ‖z * w - (a.mul b).c‖ ≤ ‖z * w - a.c * b.c‖ + ‖a.c * b.c - (a.mul b).c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (((((a.nrm * b.r + b.nrm * a.r + a.r * b.r) / SS : ℕ) : ℝ) + 1) / (SS:ℝ)) + (1 / (SS:ℝ) + 1 / (SS:ℝ)) :=
        add_le_add (e2.trans e3) e4
    _ = ((a.mul b).r : ℝ) / (SS:ℝ) := mul_r_eq a b

noncomputable def CB.divN_sound {z : ℂ} {a : CB} (m : ℕ) (hm : 0 < m) (ha : CB.mem z a) :
    CB.mem (z / m) (a.divN m) := by
  unfold CB.mem at *
  have hS := SS_pos
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.2 hm
  have e1 : ‖z / m - a.c / m‖ ≤ (a.r : ℝ) / m / SS := by
    rw [← sub_div, norm_div, Complex.norm_natCast, div_right_comm]
    exact div_le_div_of_nonneg_right ha hmR.le
  have e2 : (a.r : ℝ) / m / SS ≤ (((a.r / m : ℕ) : ℝ) + 1) / SS :=
    div_le_div_of_nonneg_right (nat_div_up a.r m hm) hS.le
  have hre := int_div_err a.x m hmZ
  have him := int_div_err a.y m hmZ
  have e3 : ‖a.c / m - (a.divN m).c‖ ≤ 1 / SS + 1 / SS := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hr : (a.c / m - (a.divN m).c).re = ((a.x : ℝ) / ((m:ℤ):ℝ) - ((a.x / (m:ℤ) : ℤ) : ℝ)) / SS := by
      simp only [CB.c, CB.divN, Complex.sub_re, Complex.div_natCast_re, Int.cast_natCast]
      ring
    have hi : (a.c / m - (a.divN m).c).im = ((a.y : ℝ) / ((m:ℤ):ℝ) - ((a.y / (m:ℤ) : ℤ) : ℝ)) / SS := by
      simp only [CB.c, CB.divN, Complex.sub_im, Complex.div_natCast_im, Int.cast_natCast]
      ring
    rw [hr, hi, abs_div, abs_div, abs_of_pos hS, abs_of_nonneg hre.1, abs_of_nonneg him.1]
    exact add_le_add (div_le_div_of_nonneg_right hre.2.le hS.le) (div_le_div_of_nonneg_right him.2.le hS.le)
  calc ‖z / m - (a.divN m).c‖ ≤ ‖z / m - a.c / m‖ + ‖a.c / m - (a.divN m).c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (((a.r / m : ℕ) : ℝ) + 1) / SS + (1 / SS + 1 / SS) := add_le_add (e1.trans e2) e3
    _ = ((a.divN m).r : ℝ) / SS := by simp only [CB.divN, Nat.cast_add, Nat.cast_ofNat]; ring

noncomputable def CB.one : CB := ⟨(SS : ℤ), 0, 0⟩

noncomputable def CB.one_mem : CB.mem 1 CB.one := by
  unfold CB.mem CB.one CB.c
  have hS := SS_pos
  have : ((⟨((SS : ℤ) : ℝ) / SS, ((0 : ℤ) : ℝ) / SS⟩ : ℂ)) = 1 := by
    apply Complex.ext <;> simp [hS.ne']
  rw [this]; simp

noncomputable def expTaux (z : CB) : ℕ → CB → CB
  | 0, p => p
  | k + 1, p => expTaux z k (CB.add CB.one (CB.divN (CB.mul z p) (k + 1)))

noncomputable def hC (w : ℂ) : ℕ → ℂ → ℂ
  | 0, p => p
  | k + 1, p => hC w k (1 + w * p / ((k + 1 : ℕ) : ℂ))

noncomputable def expTaux_sound (w : ℂ) (z : CB) (hw : CB.mem w z) :
    ∀ k (p : ℂ) (pb : CB), CB.mem p pb → CB.mem (hC w k p) (expTaux z k pb) := by
  intro k
  induction k with
  | zero => intro p pb hp; exact hp
  | succ k ih =>
    intro p pb hp
    simp only [hC, expTaux]
    apply ih
    exact CB.add_sound CB.one_mem (CB.divN_sound _ (Nat.succ_pos k) (CB.mul_sound hw hp))

noncomputable def Tsum (w : ℂ) (k m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), w ^ j * (k.factorial : ℂ) / ((k + j).factorial : ℂ)

noncomputable def Tsum_step (w : ℂ) (k m : ℕ) :
    1 + w * Tsum w (k + 1) m / ((k + 1 : ℕ) : ℂ) = Tsum w k (m + 1) := by
  unfold Tsum
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [pow_zero, one_mul, add_zero]
  rw [div_self (by exact_mod_cast (Nat.factorial_pos k).ne'), add_comm, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (k + 1 + j).factorial = (k + (j + 1)).factorial := by ring_nf
  rw [h1, Nat.factorial_succ k]
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : ((k + (j + 1)).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp
  ring

noncomputable def hC_Tsum (w : ℂ) : ∀ k m, hC w k (Tsum w k m) = Tsum w 0 (m + k) := by
  intro k
  induction k with
  | zero => intro m; simp [hC]
  | succ k ih =>
    intro m
    simp only [hC]
    rw [Tsum_step, ih]
    ring_nf

noncomputable def hC_eq (w : ℂ) (K : ℕ) : hC w K 1 = ∑ j ∈ Finset.range (K + 1), w ^ j / (j.factorial : ℂ) := by
  have hf : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
  have h1 : Tsum w K 0 = 1 := by
    simp [Tsum, hf]
  rw [← h1, hC_Tsum]
  simp [Tsum]

noncomputable def KT : ℕ := 24

noncomputable def threePow (t : ℕ) : ℕ := 3 ^ t

noncomputable def CB.expT (z : CB) : CB :=
  if 2 * (z.nrm + z.r) ≤ SS then
    let p := expTaux z KT CB.one
    ⟨p.x, p.y, p.r + 1⟩
  else ⟨0, 0, SS * 3 ^ ((z.nrm + z.r) / SS + 1)⟩

noncomputable def CB.norm_le_of_mem {w : ℂ} {z : CB} (hw : CB.mem w z) : ‖w‖ ≤ ((z.nrm + z.r : ℕ) : ℝ) / SS := by
  have h1 := z.norm_c
  unfold CB.mem at hw
  calc ‖w‖ ≤ ‖w - z.c‖ + ‖z.c‖ := norm_le_norm_sub_add w z.c
    _ ≤ (z.r : ℝ) / SS + (z.nrm : ℝ) / SS := add_le_add hw h1
    _ = _ := by push_cast; ring

noncomputable def CB.mem_enlarge {w : ℂ} {z : CB} (hw : CB.mem w z) (r' : ℕ) (h : z.r ≤ r') :
    CB.mem w ⟨z.x, z.y, r'⟩ := by
  unfold CB.mem at *
  refine hw.trans ?_
  simp only
  gcongr

noncomputable def exp_le_three_pow (t : ℝ) (n : ℕ) (h : t ≤ n) : Real.exp t ≤ 3 ^ n := by
  calc Real.exp t ≤ Real.exp n := Real.exp_le_exp.2 h
    _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 3 ^ n := by
      gcongr
      exact (Real.exp_one_lt_d9.trans (by norm_num)).le

noncomputable def expT_tail : (1 / 2 : ℝ) ^ (KT + 1) * (((KT + 1).succ : ℝ) * (((KT + 1).factorial : ℝ) * ((KT + 1 : ℕ) : ℝ))⁻¹)
    ≤ 1 / SS := by
  unfold KT SS; norm_num [Nat.factorial]

noncomputable def expT_ok {w : ℂ} {z : CB} (hw : CB.mem w z) (hc : 2 * (z.nrm + z.r) ≤ SS) :
    CB.mem (Complex.exp w) ⟨(expTaux z KT CB.one).x, (expTaux z KT CB.one).y, (expTaux z KT CB.one).r + 1⟩ := by
  have hS := SS_pos
  have hw2 : ‖w‖ ≤ 1 / 2 := by
    refine (CB.norm_le_of_mem hw).trans ?_
    rw [div_le_iff₀ hS]
    have : ((2 * (z.nrm + z.r) : ℕ) : ℝ) ≤ (SS : ℝ) := Nat.cast_le.2 hc
    rw [Nat.cast_mul, Nat.cast_ofNat] at this
    linarith only [this]
  have hT := expTaux_sound w z hw KT 1 CB.one CB.one_mem
  rw [hC_eq] at hT
  generalize expTaux z KT CB.one = P at hT ⊢
  have hb := Complex.exp_bound (x := w) (hw2.trans (by norm_num)) (n := KT + 1) (Nat.succ_pos _)
  unfold CB.mem at hT ⊢
  have hcP : (⟨P.x, P.y, P.r + 1⟩ : CB).c = P.c := rfl
  rw [hcP]
  have tail : ‖w‖ ^ (KT + 1) * (((KT + 1).succ : ℝ) * (((KT + 1).factorial : ℝ) * ((KT + 1 : ℕ) : ℝ))⁻¹)
      ≤ 1 / SS :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw2 _) (by positivity)).trans expT_tail
  calc ‖Complex.exp w - P.c‖
      ≤ ‖Complex.exp w - ∑ m ∈ Finset.range (KT + 1), w ^ m / (m.factorial : ℂ)‖
        + ‖∑ m ∈ Finset.range (KT + 1), w ^ m / (m.factorial : ℂ) - P.c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 / SS + (P.r : ℝ) / SS := add_le_add (hb.trans tail) hT
    _ = ((P.r + 1 : ℕ) : ℝ) / SS := by rw [Nat.cast_add, Nat.cast_one]; ring

noncomputable def expT_big {w : ℂ} {z : CB} (hw : CB.mem w z) :
    CB.mem (Complex.exp w) ⟨0, 0, SS * 3 ^ ((z.nrm + z.r) / SS + 1)⟩ := by
  have hS := SS_pos
  have hwn := CB.norm_le_of_mem hw
  unfold CB.mem CB.c
  simp only [Int.cast_zero, zero_div]
  have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  rw [h0, sub_zero, Complex.norm_exp]
  have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
  have ht : ((z.nrm + z.r : ℕ) : ℝ) / SS ≤ (((z.nrm + z.r) / SS + 1 : ℕ) : ℝ) := by
    have := nat_div_up (z.nrm + z.r) SS (by unfold SS; norm_num)
    push_cast at this ⊢; exact this
  have := exp_le_three_pow w.re _ (hre.trans (hwn.trans ht))
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hS.ne']
  exact_mod_cast this

noncomputable def CB.expT_sound {w : ℂ} {z : CB} (hw : CB.mem w z) : CB.mem (Complex.exp w) z.expT := by
  unfold CB.expT
  split_ifs with hc
  · exact expT_ok hw hc
  · exact expT_big hw

noncomputable def CB.sq : ℕ → CB → CB
  | 0, b => b
  | k + 1, b => CB.sq k (b.mul b)

noncomputable def CB.sq_sound : ∀ (k : ℕ) {e : ℂ} {b : CB}, CB.mem e b → CB.mem (e ^ (2 ^ k)) (CB.sq k b) := by
  intro k
  induction k with
  | zero => intro e b h; simpa [CB.sq] using h
  | succ k ih =>
    intro e b h
    simp only [CB.sq]
    have := ih (CB.mul_sound h h)
    rw [pow_succ', pow_mul, pow_two]
    exact this

noncomputable def CB.expBig (z : CB) (k : ℕ) : CB := CB.sq k ((z.divN (2 ^ k)).expT)

noncomputable def CB.expBig_sound {w : ℂ} {z : CB} (k : ℕ) (hw : CB.mem w z) :
    CB.mem (Complex.exp w) (z.expBig k) := by
  have h1 := CB.expT_sound (CB.divN_sound (2 ^ k) (by positivity) hw)
  have h2 := CB.sq_sound k h1
  have e : Complex.exp (w / ((2 ^ k : ℕ) : ℂ)) ^ (2 ^ k) = Complex.exp w := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have : ((2 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    field_simp
  rw [e] at h2
  exact h2

noncomputable def SSr : (SS:ℝ) = 18446744073709551616 := by norm_num [SS]

noncomputable def lb_of {a l r : ℝ} (h : |a - l / (SS:ℝ)| ≤ r / (SS:ℝ)) :
    l / 18446744073709551616 - r / 18446744073709551616 ≤ a ∧ a ≤ l / 18446744073709551616 + r / 18446744073709551616 := by
  rw [SSr, abs_le] at h; constructor <;> linarith only [h.1, h.2]

noncomputable def lb_to {a l r : ℝ} (h1 : l / 18446744073709551616 - r / 18446744073709551616 ≤ a) (h2 : a ≤ l / 18446744073709551616 + r / 18446744073709551616) :
    |a - l / (SS:ℝ)| ≤ r / (SS:ℝ) := by
  rw [SSr, abs_le]; constructor <;> linarith only [h1, h2]

noncomputable def log_series (x q E : ℝ) (n : ℕ) (hx : |x| < 1)
    (hs : ∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1) = q) (hE : |x| ^ (n + 1) / (1 - |x|) ≤ E) :
    -E - q ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ E - q := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [hs] at h
  have h' := h.trans hE
  rw [abs_le] at h'
  constructor <;> linarith only [h'.1, h'.2]

noncomputable def lin_lo (k : ℝ) (hk : 0 < k) {v lo B t : ℝ} (ht : B ≤ t) (he : t = k * v) (hB : lo * k ≤ B) : lo ≤ v := by
  rw [he] at ht
  exact le_of_mul_le_mul_right (by rw [mul_comm k v] at ht; exact hB.trans ht) hk

noncomputable def lin_hi (k : ℝ) (hk : 0 < k) {v hi B t : ℝ} (ht : t ≤ B) (he : t = k * v) (hB : B ≤ hi * k) : v ≤ hi := by
  rw [he] at ht
  exact le_of_mul_le_mul_right (by rw [mul_comm k v] at ht; exact ht.trans hB) hk

noncomputable def wk {a b c d : ℝ} (h : a ≤ c ∧ c ≤ b) (h1 : d ≤ a) (e : ℝ) (h2 : b ≤ e) : d ≤ c ∧ c ≤ e :=
  ⟨h1.trans h.1, h.2.trans h2⟩

noncomputable def logf_8 : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8:ℝ) = (2:ℝ) ^ 3 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_9 : Real.log 9 = 2 * Real.log 3 := by
  rw [show (9:ℝ) = (3:ℝ) ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_24 : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
  rw [show (24:ℝ) = (2:ℝ) ^ 3 * (3:ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_25 : Real.log 25 = 2 * Real.log 5 := by
  rw [show (25:ℝ) = (5:ℝ) ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_49 : Real.log 49 = 2 * Real.log 7 := by
  rw [show (49:ℝ) = (7:ℝ) ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_50 : Real.log 50 = Real.log 2 + 2 * Real.log 5 := by
  rw [show (50:ℝ) = (2:ℝ) * (5:ℝ) ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_120 : Real.log 120 = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (120:ℝ) = (2:ℝ) ^ 3 * (3:ℝ) * (5:ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_121 : Real.log 121 = 2 * Real.log 11 := by
  rw [show (121:ℝ) = (11:ℝ) ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_168 : Real.log 168 = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by
  rw [show (168:ℝ) = (2:ℝ) ^ 3 * (3:ℝ) * (7:ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_169 : Real.log 169 = 2 * Real.log 13 := by
  rw [show (169:ℝ) = (13:ℝ) ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_288 : Real.log 288 = 5 * Real.log 2 + 2 * Real.log 3 := by
  rw [show (288:ℝ) = (2:ℝ) ^ 5 * (3:ℝ) ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_289 : Real.log 289 = 2 * Real.log 17 := by
  rw [show (289:ℝ) = (17:ℝ) ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_360 : Real.log 360 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
  rw [show (360:ℝ) = (2:ℝ) ^ 3 * (3:ℝ) ^ 2 * (5:ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_361 : Real.log 361 = 2 * Real.log 19 := by
  rw [show (361:ℝ) = (19:ℝ) ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_528 : Real.log 528 = 4 * Real.log 2 + Real.log 3 + Real.log 11 := by
  rw [show (528:ℝ) = (2:ℝ) ^ 4 * (3:ℝ) * (11:ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_529 : Real.log 529 = 2 * Real.log 23 := by
  rw [show (529:ℝ) = (23:ℝ) ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_840 : Real.log 840 = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (840:ℝ) = (2:ℝ) ^ 3 * (3:ℝ) * (5:ℝ) * (7:ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def logf_841 : Real.log 841 = 2 * Real.log 29 := by
  rw [show (841:ℝ) = (29:ℝ) ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]

noncomputable def log2_b : |Real.log 2 - 12786308645161869918 / (SS:ℝ)| ≤ 1844674410 / (SS:ℝ) := by
  have h := Real.log_two_near_10
  rw [abs_le] at h
  exact lb_to (by linear_combination h.1) (by linear_combination h.2)

noncomputable def log3_b : |Real.log 3 - 20265819725231449771 / (SS:ℝ)| ≤ 2771093774 / (SS:ℝ) := by
  have h2 := lb_of log2_b
  have h := log_series ((1:ℝ) / 9) ((307372371451511:ℝ) / 2609648917084440) ((1:ℝ) / 2259436291848) 12 (by norm_num [abs_div])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num) (by norm_num [abs_div])
  rw [show (1:ℝ) - (1:ℝ) / 9 = 8 / 9 by norm_num, Real.log_div (by norm_num) (by norm_num), logf_8, logf_9] at h
  exact lb_to (lin_lo 2 (by norm_num) (add_le_add (neg_le_neg h.2) (mul_le_mul_of_nonneg_left h2.1 (by norm_num : (0:ℝ) ≤ 3))) (by ring) (by norm_num))
    (lin_hi 2 (by norm_num) (add_le_add (neg_le_neg h.1) (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0:ℝ) ≤ 3))) (by ring) (by norm_num))

noncomputable def log5_b : |Real.log 5 - 29688889273105011126 / (SS:ℝ)| ≤ 4155077100 / (SS:ℝ) := by
  have h2 := lb_of log2_b
  have h3 := lb_of log3_b
  have h := log_series ((1:ℝ) / 25) ((348820753957:ℝ) / 8544921875000) ((1:ℝ) / 3662109375000) 8 (by norm_num [abs_div])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num) (by norm_num [abs_div])
  rw [show (1:ℝ) - (1:ℝ) / 25 = 24 / 25 by norm_num, Real.log_div (by norm_num) (by norm_num), logf_24, logf_25] at h
  exact lb_to (lin_lo 2 (by norm_num) (add_le_add (add_le_add (neg_le_neg h.2) (mul_le_mul_of_nonneg_left h2.1 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.1 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))
    (lin_hi 2 (by norm_num) (add_le_add (add_le_add (neg_le_neg h.1) (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.2 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))

noncomputable def log7_b : |Real.log 7 - 35895706509944805895 / (SS:ℝ)| ≤ 5077655245 / (SS:ℝ) := by
  have h2 := lb_of log2_b
  have h5 := lb_of log5_b
  have h := log_series ((1:ℝ) / 50) ((20715666683:ℝ) / 1025390625000) ((1:ℝ) / 38281250000000) 7 (by norm_num [abs_div])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num) (by norm_num [abs_div])
  rw [show (1:ℝ) - (1:ℝ) / 50 = 49 / 50 by norm_num, Real.log_div (by norm_num) (by norm_num), logf_49, logf_50] at h
  exact lb_to (lin_lo 2 (by norm_num) (add_le_add (add_le_add h.1 (mul_le_mul_of_nonneg_left h2.1 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h5.1 (by norm_num : (0:ℝ) ≤ 2))) (by ring) (by norm_num))
    (lin_hi 2 (by norm_num) (add_le_add (add_le_add h.2 (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h5.2 (by norm_num : (0:ℝ) ≤ 2))) (by ring) (by norm_num))

noncomputable def log11_b : |Real.log 11 - 44233360412730972456 / (SS:ℝ)| ≤ 6233060395 / (SS:ℝ) := by
  have h2 := lb_of log2_b
  have h3 := lb_of log3_b
  have h5 := lb_of log5_b
  have h := log_series ((1:ℝ) / 121) ((12914974337:ℝ) / 1556245476060) ((1:ℝ) / 3112490952120) 5 (by norm_num [abs_div])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num) (by norm_num [abs_div])
  rw [show (1:ℝ) - (1:ℝ) / 121 = 120 / 121 by norm_num, Real.log_div (by norm_num) (by norm_num), logf_120, logf_121] at h
  exact lb_to (lin_lo 2 (by norm_num) (add_le_add (add_le_add (add_le_add (neg_le_neg h.2) (mul_le_mul_of_nonneg_left h2.1 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.1 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h5.1 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))
    (lin_hi 2 (by norm_num) (add_le_add (add_le_add (add_le_add (neg_le_neg h.1) (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.2 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h5.2 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))

noncomputable def log13_b : |Real.log 13 - 47314964358970452681 / (SS:ℝ)| ≤ 6691784369 / (SS:ℝ) := by
  have h2 := lb_of log2_b
  have h3 := lb_of log3_b
  have h7 := lb_of log7_b
  have h := log_series ((1:ℝ) / 169) ((49089221297:ℝ) / 8271509510940) ((1:ℝ) / 23160226630632) 5 (by norm_num [abs_div])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num) (by norm_num [abs_div])
  rw [show (1:ℝ) - (1:ℝ) / 169 = 168 / 169 by norm_num, Real.log_div (by norm_num) (by norm_num), logf_168, logf_169] at h
  exact lb_to (lin_lo 2 (by norm_num) (add_le_add (add_le_add (add_le_add (neg_le_neg h.2) (mul_le_mul_of_nonneg_left h2.1 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.1 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h7.1 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))
    (lin_hi 2 (by norm_num) (add_le_add (add_le_add (add_le_add (neg_le_neg h.1) (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.2 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h7.2 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))

noncomputable def log17_b : |Real.log 17 - 52263561463859452975 / (SS:ℝ)| ≤ 7387370786 / (SS:ℝ) := by
  have h2 := lb_of log2_b
  have h3 := lb_of log3_b
  have h := log_series ((1:ℝ) / 289) ((290153113:ℝ) / 83709089292) ((1:ℝ) / 2009018143008) 4 (by norm_num [abs_div])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num) (by norm_num [abs_div])
  rw [show (1:ℝ) - (1:ℝ) / 289 = 288 / 289 by norm_num, Real.log_div (by norm_num) (by norm_num), logf_288, logf_289] at h
  exact lb_to (lin_lo 2 (by norm_num) (add_le_add (add_le_add (neg_le_neg h.2) (mul_le_mul_of_nonneg_left h2.1 (by norm_num : (0:ℝ) ≤ 5))) (mul_le_mul_of_nonneg_left h3.1 (by norm_num : (0:ℝ) ≤ 2))) (by ring) (by norm_num))
    (lin_hi 2 (by norm_num) (add_le_add (add_le_add (neg_le_neg h.1) (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0:ℝ) ≤ 5))) (mul_le_mul_of_nonneg_left h3.2 (by norm_num : (0:ℝ) ≤ 2))) (by ring) (by norm_num))

noncomputable def log19_b : |Real.log 19 - 54315312289168866305 / (SS:ℝ)| ≤ 7617152487 / (SS:ℝ) := by
  have h2 := lb_of log2_b
  have h3 := lb_of log3_b
  have h5 := lb_of log5_b
  have h := log_series ((1:ℝ) / 361) ((565333945:ℝ) / 203802756492) ((1:ℝ) / 6114082694760) 4 (by norm_num [abs_div])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num) (by norm_num [abs_div])
  rw [show (1:ℝ) - (1:ℝ) / 361 = 360 / 361 by norm_num, Real.log_div (by norm_num) (by norm_num), logf_360, logf_361] at h
  exact lb_to (lin_lo 2 (by norm_num) (add_le_add (add_le_add (add_le_add (neg_le_neg h.2) (mul_le_mul_of_nonneg_left h2.1 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.1 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left h5.1 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))
    (lin_hi 2 (by norm_num) (add_le_add (add_le_add (add_le_add (neg_le_neg h.1) (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.2 (by norm_num : (0:ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left h5.2 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))

noncomputable def log23_b : |Real.log 23 - 57839659345659999234 / (SS:ℝ)| ≤ 8191648973 / (SS:ℝ) := by
  have h2 := lb_of log2_b
  have h3 := lb_of log3_b
  have h11 := lb_of log11_b
  have h := log_series ((1:ℝ) / 529) ((1778111833:ℝ) / 939731823372) ((1:ℝ) / 41348200228368) 4 (by norm_num [abs_div])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num) (by norm_num [abs_div])
  rw [show (1:ℝ) - (1:ℝ) / 529 = 528 / 529 by norm_num, Real.log_div (by norm_num) (by norm_num), logf_528, logf_529] at h
  exact lb_to (lin_lo 2 (by norm_num) (add_le_add (add_le_add (add_le_add (neg_le_neg h.2) (mul_le_mul_of_nonneg_left h2.1 (by norm_num : (0:ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left h3.1 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h11.1 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))
    (lin_hi 2 (by norm_num) (add_le_add (add_le_add (add_le_add (neg_le_neg h.1) (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0:ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left h3.2 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h11.2 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))

noncomputable def log29_b : |Real.log 29 - 62115644396035564048 / (SS:ℝ)| ≤ 8768946627 / (SS:ℝ) := by
  have h2 := lb_of log2_b
  have h3 := lb_of log3_b
  have h5 := lb_of log5_b
  have h7 := lb_of log7_b
  have h := log_series ((1:ℝ) / 841) ((7142126905:ℝ) / 6002956955532) ((1:ℝ) / 420206986887240) 4 (by norm_num [abs_div])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num) (by norm_num [abs_div])
  rw [show (1:ℝ) - (1:ℝ) / 841 = 840 / 841 by norm_num, Real.log_div (by norm_num) (by norm_num), logf_840, logf_841] at h
  exact lb_to (lin_lo 2 (by norm_num) (add_le_add (add_le_add (add_le_add (add_le_add (neg_le_neg h.2) (mul_le_mul_of_nonneg_left h2.1 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.1 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h5.1 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h7.1 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))
    (lin_hi 2 (by norm_num) (add_le_add (add_le_add (add_le_add (add_le_add (neg_le_neg h.1) (mul_le_mul_of_nonneg_left h2.2 (by norm_num : (0:ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left h3.2 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h5.2 (by norm_num : (0:ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left h7.2 (by norm_num : (0:ℝ) ≤ 1))) (by ring) (by norm_num))

noncomputable def facRow : ℕ → ℕ → ℕ
  | 0, 0 => 433659317158230124660869298807177554518394593925404931375931935930863002827286363852981949885647890869086569691772825953814508808764697775244154475350858074286734296597417357957042620686498325548967426347625740528295401254862323077332090869547319971442341563223083124155633105959564202116831534968746103222683628517481586886620338709394083627065125253747359078468878392382243876446120479876505094315681316806739124523489811406074824583152704046528264133470874378637670145383102405056192903109336640329601106366271940032129801470358091833309152162840428722764866884869858583535755417884333295085155140616898694171797946404209927112652136781300533467497430570612972688968705311502417742122335590981891573344467181310728785936433993830884071669752848455294026597562593254050542590689221474077205076163773111747048100606138485934218817061344993503171519662204530827392644101374062990415048553314565863456709861517584449255665017072237460321111747802258704653238983706940605632477917328015273475638776163991707796332695891017937659445629719304897551251605401245341564056433131138278964490915450443437412719497697113242023160250840858583753104142514179172737974717149970514311684269687941455047569134129335500388344167632538580783478251020512350593683142510133968587130595776493265243307245919154304144838217736914055400051362647572926712986841674006002061432458105498109216923718895437216631042627993328432008312792873847598166416486618413769487983718242513305723602769044236816247675553461559520520571455209209193774644199375021308896264937244939824332509717581262031506376315110168115919070019547158043478222483617799853440154950099079356876309411121747055935857586683576246728296200354766655752695212217261145191275551138055518334898835114856187726048938001113660907410013399275228000428338277562605593183006980561482337129532942793296839032100819533275388233539979235145038295102640849044059681101089017802856761819074307912232818008129536
  | 0, 1 => 433659317158975724920047742855971381708149434109106413579538643756541788361893507237755427529325481255137455277410771882836721652977224834107850822956244462580776151089746933614534657237668885437391531717774457618902457563710699084161131326888132673113584360230052675758530380511674019197639299615704276786146007917690787114373867291030393480128651035918071794969657025229200178041233354758834401893876804115457260833594961610083167093128845440744985096258176189756017028894879195177568731444656827050643385254883920562518627348977995090353512630304583913896246879920832697674748730087745081988156324161547823375494820123795320438577732803092886767343304977040798753135201053523717609410457775292549729260217972076748822573525735448950627858900677440717468295240576933494855891355555955003233281170670782508178349283665093507635791854108686176660942846186457847350086728352037897247621306191427973552557618235257059481289436264106689951739489509549196848618727107178761298672600876348611695721062901826075776428722407579325133733680540875875702996720231715992368695354630563673832357110134499153650525975474402147999797876320240290794297372731913220004376283206770186064635584216180409822218766413367882801106084701136713771561039116442444600244409874510905709586217468378481797832978006843596348311877875738758286831480268962280420640856840220451984486456060416687232246348241992573784882785366918551175234492455711983577979625073136660222498504024642817071105485528445760775088671545908226501188821532201394162561301848344488236446386708142994776856171385398679911587159794546574831772003925619470782640929989364566418807708996884120950601767894954672912287920718683962519842513522636831391589964062086261766588683293434686769188524544966290400137773990226071199535745782556298272330520367562041728305071592667704557923293334494536982289803760882654767225410423908104916407378761958300049257331437270915167268427922301994121326072168448
  | 0, 2 => 481325677283260951925680123041327338624662196341183841547127726369095046110923253235526851158271578000897944487958624156388019738088570144033013639345113615092622010400775669205673962004998944607684940274171356352397077639400068503303611945135327702921336310931420555007164582152038288183742122097599259887001307555803689781349333110567747477257702826214852793024680307905365394188937397866939433331575069859377187869203533732288791812108660470800298726428943510870808440442639531416419509024380687320391281700394765614817204457315998220356882456380866138743264801621702191891957361961167018231716008452283722624073338552425817358723700659968555082455124383971153411574449252476567194918495062421238962875424175101700699242663596422412546987289137795916367618383339762631934330151377069302336729801392983732557683204694442765726259222442353281530946348575018146527122874349879698820720209058019576992590631427731062447215544324645488395214397052062379238340853606491490218632653384805807787695890490789407835560792852696917762524398375105176313440045641389479347934195958331103017397465464561645612822864536364599897857650518443830056629421989381144046664162210039981465433955442202173906482650887900382317495499428469020046020237531320137564056601344111601616233503046287306751667983397291096220334511326071384697427982912985485105334234884108161011195277797015517716407795618414801817725631346929834604260359235689436992085540298533457527596332585146896390500916881436354889734731351800748738349367432902878947405105538620213963725033688492430370056339933348728483996226521422763959172641634869808412242782216387809334372313355687043176682809130693631041197299243062205256504460635649346122014793851206837713775504930547931956618616967651349814726044686099180827944939637053083115689710561128562762663311291710885340319247749300711897861643209941489526641928642338140201919537136340310548432267003722070908303446424108452088603637448704
  | 0, 3 => 481325677284183154072160773078721760645136731806391927820491982109520605856448390053096656299999466440734935219825414064084393301963677369611223109742974854870573815501100417294144544574314160373984408933350467832761102347541334488878644280033098495996627580704576735898148459135013264137861030575772658825039595069938119862335736255504458847182909817550005865527167833879309483158689243796284675832920912938387147450528591680986306457052282133943859993165255954808647357524595053716756275039226517734923038801475025077905844553361746752513331992648899743959896268179479092575106756936820235029433373467322149083241713800612292889568310361166415222835226280709018254144934060428786883613270543597527963944089823533711097127419638359802839239639726118242047355712303769306621741439309867376174115066043949259366901873251355414078384708856250376516214893833891752960998977151777830892007376257429817709364982087514873942678100718818070755467813869918629839322874514878382181553094732428470209003630952807468386960903712393485140748810391863539158345012785559222565913040715926057512659471598820983201534155617166396807567595977875677255521357777511377966001471476608540105962326831331409025478697488045037236040054936975717897471465823097616391093949126136398998797718812980367444284474727310110740156173750110849666699641659332196055459499298211969621632141738076139050521417269617407177414117289567937295003949706314630726560327577281674047351580882552436550132338279404361525287932521986187558608304328826008327945848096937430636191918894790749429861026521937486671823098612607541376997501250260879318527623254101716906149274071344076759629740652457698321420699459668222788598003480035051972455983532233949030558244685959746622090625072426964322119830159049854903286435623256836814992744512508273479944834265762790950982879660817694658371612317230826096917869493147055892437331551776642493419743464679464028799187179879723932671578996736
  | 1, 0 => 211185378467045669692744193155266244101528006237444318255599781529837954363618854456909589260576977087764205275476067236498722683978946790315780281502888341524846532678021508605464449730811674505191854943224331817146916894890859364195654373321478404245643471657325633075835610854998542198902471256917987416951962637611610638420473229598487167375080142421396313236082766059695686544913134766693061179033474515522446376857839958586170375339517005250969182538123167951770439261122903915995902617861925947606906245711577808289333802360215353181524384007018457978071798174651135976863499171548465975719865939419025900960648923149825126047708345257731481152988241117358410936875773317625449087783725806130709892120759145361068915741850336043628658870425364621184216619782954534416418074592471350035866508709990142239275567627442981871608622774492931698473658674724141019574951875333614990903120982633041490599060712848200627454055617770977177568746527127096773199247618336474665419568527559966864371405290017027089977441054904977868232250294043560123934309628518314549690606701527590510098376285049488490699649467757547326813724912389411723018649173018134963045573045630615176004317768983354556907848574601577655167959468946792862657247124847865814792220602462233051586411947811702264306302201190965726415358642226338292675805032927701684752398713455472118881309844483658378947630668523457891044512469137439458641582232732318125674836103899644956839770155055690836781175477540985710573026093233752679040291335451271997714092726404941259582722693011222208819428901381143792120873211807457218983079017522772567194592933760889020975573797212339927248305873835530931814406937641432065983783370560324932054098852944273928214623598278451994134846426538335026725299441372814651671508700441329575237005408716378780764578001871673802361321971568542770252664519015259915624382332528764053769642091646704847333224729099556626950275636291121771678368006144
  | 1, 1 => 211185378467439373524908815380335029627505879970549921255215146781302380759809716641005921414523015009729111973522920828597247643694798584024178828746347197861393475228321545366020769817955361564889625956437873230073096585819091693626673537562876390884074237507427603998111284736109742989736428225723188614632241698834209362038925004743991895180667578258337213580358108965332202183564511053648005973610701565478036091005210124234260954995894607169527490153027012195697285441686424234421085439572350232608634602551576819505730621945163975391853698847434115985496362586099292164899965648344689302083519186505860514072097592024720420519420243764466030199807047066967932548949611049118728326252788288645647226214690319166499554658797345642145252867592118556022225633332089329626065238825935747444749525620346772257889992109874080297590204906449396996676509858442026529965391236329093866090752679019138036658342211010713280244608027539075852026724280110403574070463628466388467272521886794880315006505223831838749131888576685404344768208563091689741525451519514074792145208759847842434188911383309789332372680128174930956492340618196736902178600348963602729345576437366859964636771743734142197857915631288343549286261401437562399821039782348986699112206170127331478828019505903874667317496214573564369308911749582515245452888583955794144116067992791551927312352654945289807296711705831135711173308094024815314112062302645840578729686814239007316435194109851797796872550267480031943777179902365797938754924076290581452074157763957110736253241035701583794912971728333675146054920585366396828724059593885489975246692291407005480977648979168723661469435060193681898944671446635622846377179304855492418593514031213048358983157304279330621071128908839852677960554881999399714229025068194631344487004820587669569811767564790770313974424142252396076713263205746967588238669971209955279773312417099979771376727952115307185148774319395548909306592100352
  | 1, 2 => 222603914687437486176782465299254486106844559088583712642801327567665533672992398698252282130367676720023821453905511282012652150852342879179345635934944138254943377687524198077222826892520917970964164809257690629314449589630557727659826579312368346641738976302365357779702326613837675469817097415551227136188417766316230540641688674918875629695253940866441693215166735820220692043372621561658960912524445824731852794848577616388429832214248303658604802742490368390257254898252277264986268519751618367221294150742691418932406582548181716620929270491420375431674120950320379681636831009638415082019537810203255259693568696450964361640029199532509896265480737790414725318819979277591373082345221823023315600633362624947497119136341545629984592790775876922291939842453041348409553720450175819378077691091563635546315160126995718375445721542656666541791098745538280097872609082733557064935735721194817993067061462921323394685047226508182252251363123089246692191851699077966691106448571872678949023934077257467656551440266746584398097124271484630899174958056494498461703831628823121025798439705651048475992166869515929216339539806703775121349939518067242073834732929280338415520331930155412180573306794727584882799906796205709974988791467466658558753653012302730403455438214992880304696193532897267236033860735363997565675414633016362864143155364986048865558537754267679455834862344909896700282595004000789231249905371042803050271130184830214863920891028116092874927371281159720019592842998807332762917314659182019136500477825828572178462446971149852415740606291895454664474143569123104541844021530279634906331435633353072154803603613156330902363804579101021454765318337395358912322488504695173059314743612844889714972417181746988518647317612027570704196281975168575703269721606443572233776850539180415231792815598840275717984499072747548900707921500878080467779235548268162765883806123067885506246616962267875438036780863028264935098584924160
  | 1, 3 => 222603914687875340539466423932716227912325019138073291546517937425495815625749343450675521829011926786972471459997420659711730124832416309866447124843631611175705611492143687529258673828720756684445772241875828416912530248025178484505057926557277075577964992583944257364417224357032489082485927314026833989184927424526355684720758915399531436689166104512509341746534670168557175012372027988441662718014162508579537869622049193565725753854124672308343386854850720440781050496642389055862809575626186163939585236676346835921262049872290855263226841299252412952302819525820059172532473861614539490109210393083066854072977115594573044558941463340353282192214771462369159859037705046620852840759040837366578433911742948778151082823476208546465210031398368723765818445073772826643730517907658921770607076362152577581340369154700525273519556282845481568947155946959217504032341363848874012745083044844470120125108774365997846704304484783014946770295762044635510893904330561878364080569850749647611142481977159564067239317759564720057626619875691522741906074190329444422707391437858424278057889594524721943236257025527026301440821051550024758513079382840619155128942890007286049923425933712696713152631975114530370613050202462355773270230091144249728550205557118618848413858307243893064470302279255794167139874977019699107947959395962482944533209970257613923271291347818932296422955092417070126878628210606297730741773057054856958402125799721892326342793233430369227198638968948914628688764401414637813445868035881970555866316294776332088058476411309724633361966884456576169460973314283146981076811542508299948264442152802177463902817917442393754570764714940341928246203513530633817635249401304085416993676568204425271930544057974988754429318260723247319218185123784302562684612105600913053684601627366191766563818135387598330784310714352689015269818226761722477882528982805159042568432167161972727032750527008739410833757314791038628378533953536
  | 2, 0 => 104206181642326854349386043181749959617327167812047846904980894368846496594421907054650117896158071431892257614624916296682248730988328433115339510103307288402737359287740723033627833121241764940654101761333201303038264242406615927398961014838985869600854268917849069232000209047158053819137148388912953415777495538180485065020947290636807598489413310048952310560082661794785937425665161945330180010372406047382302532508740179341490720753885913167667878643961430225541537832719189343459501969255991270053856941811470887608372918633210947711466345876382115084858133471078376457555673240409632669624857929129332328243768488049191667553904474724215644569665502554571557772386903458682561189324399505343087200661516533372208436410389575693811672568990480175056698851299384777648408483080964769728420441053083339604445195899233536113934113220115399119981023194876952031914138081898607549746442873693786546634799047428682939698008499580243779068200810589782846608161544547116283429943173542372905530886418410920918868589505479778339675432847428702344312961008355829462825973769885076453134711874858376563903184622306760324991265787888912981434836250422804795308354042775343155707560169553922622432969114798159526495579546644490776090948867999413517973633254176432786668543416668051410865692242146145609523047419991288893482765719530205307421312478179778693866172228332032024621465506150507194430307811809626910215832538515057259863363781544688871508396198357281021900009423402535490879114342706547646485807507698919269572081078160459145155004535542816563121807186848661205338759734917219527205265725259557152160393974805025274858047738129725863914801911747617703456684196099573420663984686869972360690496897962393007554174125165050695877060097575172758995995848607406691708516446534650512678746395096628329104134242405989496608886714868334924554119202862310299374444934886859879870127831534929118559908547937862932894996305315189218723638542336
  | 2, 1 => 104206181642529078487905070874923889383600846560567844316355382233794881717525878979300676423347331818892045121555054833359436873402915928723690737621879484633743491157742158674199625280233476848533526858476219087364497158795742720726833945140927086825262620577289234530870510796329193005198102011612556690971401851843595883640286493142404707626573957656452270919779059452584626870626964167881349568866591230470317392306042269869810452773390534720986088335886767045079145066688044379384987761062014267525503320286078558302656574065228542578064709556766953180968404002706536843032018340213232483368699894298546373037301505699481502766819357303765600211370262298271672737015212729842678503203339114082374106208330802411384542553044524981619280084389655182755482804674649456850309932544440335570555319086444502041833820163151506394830079308876450386667824375139251102806942601535515329424349926445499397737908361415737045199821371208711727686994989714281519886064680413278704622931632803905337480499255719109028108876249102901357348203055796201916488171558203441460165558380609013681543469795462558887588070424953981265045810805912116461449036491658281669860801918818545456742815459204864838090921956720541581418796501170894205434938475699589628814385623820519755656749008693064876677169285214975542625252741366196244931218650404337018209105230305600613226936376063537581896430524866254854926950928311267953854293766798510161971904422208701889844757476199606216619895546859904925253034818470252495987432262386546638667877188328819964646321912517955852381409774640026496216861935275693099319153113452636245431571772073156302097150446166339470594412179598774028761903539411055746676191442913088603642632476688832036463485722754565910421390296682262856588910042695711537427695561753961024047593362747373017823163662977865320793360602100658050166344527852432735007196577756702117479127060031488305236374309074196716102334582383178746647342481408
  | 2, 2 => 106999450218961889719391496298951785792714891104352801415138898419528800031758338117542683408146932912036368261608214810612889842803768224685773633100520815754542576404228936253199530213264939678468877830121427276069583368059783085861752387913529438546021627691547327803837279103000127027619173232374758131345423904150162539423078928074021448881363488630547244355284844153445787530159254567729144895134785716974310430750214839352221213048824747180907942603308583251210050382094625513492036582103775488493413181117275444515385156104453747942229093039020108553540984762754206691570611369574253708614315435700002061334694398688686990714006201261492131085367325980281534341724542655261872293808151975871148248939078107967981805147337144813694152393621753278545002848463682986142732854875978202885838760871735982006339613575949129253274476112907885875793681727969154088155995621621052114271733108519729045999364157210035317092919580963729732320277947792126982750819332953389551136328218948691559508635865308602710230524587221873164623345193343518179763994416823579353201809040156811065735263171736526563566930228527894399599458449266917500060942655442687804656505279490068753356253207346657009089971675210247943152314098292106754076038748604637157361973945139732456875659023198453606864236588609757004807060887585025969496910054259587453520920442711984281711192409599662448038088164076560259018089507534759873924323002920630994016067299762219783396915775353834571325381703789826446238189395203481842378029211423440391152903913628385970423993487048386878008983166122212251936710500782212067643093840726162343908113888798884871483017584671390820760761952510174100476503192851951546928023158848874606909068779407540580119484898356523332339286294501180784193698230513707361676540997481822161092169199815553017271443135756113564168640953516131430945921590858200208112918383166078053067710905061180871331773368394732332817948705964532265023310921728
  | 2, 3 => 106999450219175151491457448575965426479410162987423778636731384476990619577478960402064567671059822745959249528259034027279102917754148288527135411532829009204788086075206409400096815197457457388412190543270898845032009052304673803681380404140299241890770718474258187078886056007900905206291702484148338914457805458820095162487286722796464273599800883008249465029720671736946491562575488884737791517416214491079101573003320181158505385479180168766373603709125688977195834898743558726262419467856468642950531800404108434947876933681141539640908241882336711938538985723956910429703982239830084887843800565031101471466668173244653254312832029591764521326880929284329657851737657757541588967233243688418874663714739077527404163259063404191064388569601787495694308351374159814052992540680103003728483388322417026487136163037697544171149175647782679230273234592171890370831464638008533503733902308717329516877453865212395186648334283761453803170066379557971690470998021519568153881823725165873296643734164164234869410554739130359891306816238416241712477224618864670244525282788001322475174033373448973224009835089144016378941492811152069865270211885865841264919784628659734849736333737948389228842191234248240716263750357174868297598133105316521254804128335495257234756513984567718301446496985680117021636909630429488221660686358895868277314744785929354251045286691313911473906997449825250555908280624558462088405701100748449358136805777933222993979720755829847561646702904150079980471178058212361839165127068014011218561814486544310718134911424904346786461689692814622136581308399109856257067236150068819326424383702568687173203217365710784935229225199743908115505925921330012214688056776462531932788660208239449668939230154857011198989196663146671113682387659014427836307072233565234612180494745830082337290589257928542657636672186774053224172593991257450076531207525779024648160383921263847653939707283175393483063806194173996855443029229568
  | 3, 0 => 51759134040278613177668216655127181004066388234575799108405038170315273115279296408715242498795282640073565890464455757471278961986962002654744554922705114728106671009534541865305230517070561742279169879041104191887411599697116867084406538836484303096241944754089649530619781038264903262880724339381666979652382681065115348704149636781243489449621599909529492850116275189283316552782186586664135797353003018540699567943380119763620282992271371360119872082142073767439843679726768991957230644586291228592646726230689097812386764219392650919425226102945733176980191208196205093545883469847132776254544069738338080264299931255644731951628670034045687314485579426859021899040800021340198270479458317682357093456622019173707341054852912953945571732716429574595471239412488041302047411748602041918149227515487665981372955923358139995531818826048239604027113123140514635894403005011027105898193359335118284573024171230323154362067580959094904823992744454215658334243347017277592532127454553075302142744779909956574653104435741429504246383537821496775988299939790407361550786257228365398342153082849381407997337758071550000828879483980822829875767238086192543558886924686820815618895467707553486649437790504369622921330501937540026504290930854778183233706398461997218922061730020652631839046639613559022311816105485277654504337456950798324063681840406560367823747799976356111516461719636275723981227088535678928365519311043499435796773277400333642559290814599147253972181356941540381525754429419485850807757707892591758616237256564998595146520946859500572847406552839870926963042332371885692492069491456537132197303577278984086989819529174351537719807377887600391451862017601205163823931935790780901833224866623685119400103231039904882661367978048894721149038276690317156742107258491679351921028650822438290521738146639387766723169164794986628784715819166671601375818686571272023491709595284684884007819939948864574572321911733134314887580745728
  | 3, 1 => 51759134040381086622082142075052903762542387754114009515171539540601752650488250770141841434318057456475999727437633559396159910747732955214235885950889560293051491993518270096430956314567236428169750490307181711148343410099234744060785081995148143554411264287042316087507027356568455755830866878419004464755332182097454828665593137560896413459702234109432299325708994096311536719383683717426556814943863862036331917541771134844412742890420378377518033597175493981956575272329922145668662025281463809349302870263824567120252890817187627168226691937174296633839040709504931310062966861876526218376320640370381879451046837199424150475870636740318666761778766929566235567764975382417919824561875226505193584090659163124757197854226020159216273562036236644429103167476273068590560857658583877540436037783874292150410970039127018529941541416783495217760363188801356769196737063277306096075901579963898458275191916559781825014191269571880261462029913834579364159475319835960093581007343812436634463970613623956025680437466610297292741593936651820789048618237756662520629052038559800187778875065527857002086451635034938150640548242973320216022532939874407405985665552805572863252337558381546086408594404881661011571075925353954242060528446476828138799029874610575753247158841037997238008185032632858227461154493237074203800581194963535726605510455976487357770282628629269216549507484288694194411833490095912407549981808951432068193008778082089630166838893561875725093534592936688460027415644361311705436655658384956102988715772790879370049434168556107986815139830003234814099963733128198955621831542794511614939310674713516248062050294600183695204633523908381830289886946326294767686994117315867598351769314626756858683595835049662608476401098756422978604485337390907450789295649419731129939871074288042027202419071925163652404143516316726333936217606352862866336272796675709995660999590497811682701448438627097137069381206740449226424653447168
  | 3, 2 => 52449835463980870686853762322924797721221623353073996432605393511231171657325669878780733261190052571445137932678062272400580679150217432968589562579918039708199817158131980116297850270343953628827984512330821518981513700952518047278755531133879552673715485727011266820343768439221670457312759840290812493114791450899848832900462246213727417239542945253053981232475257608897029567228496133448773951295465443387718733867982347957544584305801390937641559542285708881971707975421684110208472026345588061037031887750801799694038243023795765509120062745187671148524060406187824662703837380125273158079183639632795387912404841704558371700472872680665617423792680167639237986871887676345478976424481755558714091153944831017326042167654514986625020800221619525898016788480702385169792841619437515864441624781312806746116088824804931558016852820136629538563648251374548946660939594860155732117963916982592525422304541478318517876205397660084769497824670718356581503650942895842983836149415806384095872569181741676650170413095842050659467757992501532241194683930653550020958723692555072806471861421608509090544581335483494842501709617422131506049032146267262398660088611274896948372035408557926990893518532562234298177274620695647956854676256922557680845358431118926064293101306969888557741687592581844324717200380763467998061440723372766001340920081487564084288709647919527876672194992800321165475729533029072739638422953302330953847902914157758651104204492959326183953153341780474196964918439698488896198117484085725920755541499276607004037252834004966493881019867654627978418721972192042095660852184499411952868936585663776101946221620609962101522359627281347807362375625409409953927524966274620861628660808805164833961694933455994968555648762707018995265952071081486361459549586544000408588915012126491525872842711133703347301544332746863945975757563368556856028500562442509063931097996795106634194948704855198860498339125317526848217154584576
  | 3, 3 => 52449835464086103539668748427885589273995245438621778742586170869646818354312432322531341127938871802415806625282173914227142607867526126669653499205267114359102413411370294321840098393976004986379383733443576106178585992789197386044709874596861969561711117024544390661732758250428863957597112746468933855302575520957359829470324324767817825515204809660002289015601483452970607497296443101010370685285719001152306416543382971342853705423007566467768465982575523286681645600125554604790023045647912687586220940399133453439711115847217378728449663310101522481379415985744541246004133218429383718143840915353876660675665395317603301103190055245610458804023222183124673632487424403458610741864365608520781701506612518336363103512021514506330367977394501778348465376331728536085430570162909817817954566574372046604636555087881733149166621772341859289338804050207535954596298311970285568971525658263161945546337899046933951971934502168475241116303120549815314621785707760954786957370432834431688639734210923277117903216161807729654740030195939254061842671112652544300875760741428932003868831771829316248472520342521845850950563939322883748758617055926292939185968311129943092776860820497449011254656803908313827464476829452362345501837460294163521128297386374993873175434176151306487688497093035187052138294181078486169791018681701387211048123667468577194131442439189649373926092006858786750091952625587313409059864185350001419904383689297989393194368243832058697846151865856813172920198442231222856723137669673354548589453233209630003411018131944562168132487792421111596468280541221382427606508189747280061386892276958352619114872452336442415582820725436731486816645956281722509132912513776452171789816570751267142957018321863027956094185780090631773058764158544145192140106831302996043647264057664783859213460646509494685158112993928321979616669912552593625102222878858695080567008005595101092030784073211625785540931183385228746028209930240
  | 4, 0 => 25793889414636923756225242498844158466964474008280518224763740348726701082373714031060580405048378664548612596505744193790783131253029720105300118659616595015178991421521207423250697069958655318641718560010690606908885089258439610808577988924368268169685823769758517524386009984948142024464156818537227941668531568914604082904905040472195584302992366467211451115682054857217857264838938726476915944578564881463130149427642784836602105075470385225998325484218730154783027245013789926038611493140156672454941138582229670448948924070443718576763474713746221049376879614634011592673674086543277719170317765539395055550351236018111554038961026908306524344337244349888973648050866086892135907503910648813106160391195412233607904795285640534269955933926879808178919535325380719180641159264035795976903795993252088893815476719917630420459315817521788631281594700652897121891017877623233435332527837254178305545325852237111789925243629335096150350825039101536206437895499896070243637933410853075644819642005580304509173801334218343929878151956513266734635424127154751207949425805926109573487726788992869343478047973083853354544887335835355688677632358744152173699040656810376271906836192215771529157354530448462822213027148162534236617539839241754531270997570201629318521256758471106412823750127467268757510467527260163131697801447146243231560421890487654088637165780018975233893460829595261074134105970222804186823802003796782423362184428873065726981541723125724279250011349317739114679809448892377252379889106780490905811068230507033515330401863586593266954988608482074024262503105845551079828794595482852114212245054076206900938764426047167974044137484748785349625702161147365511897698119466826120558038045230271332556275534866443492721142528949289506472538886798400911025943967432021351831341177258081130381889680941522337066999873328703389413114956805415723190669054947168944216021512697094314775535437140093741188610642004969018391584047104
  | 4, 1 => 25793889414688503113201574383081950910510157198089158160695244353916361816707260347155976715723599698300933869928185777886897618004590461103051073516267744119655021171344677121212919410411171915295213833130247416210571996498786488285508336216160921126055597667966928934642219983022303251801874463121459415547039021534630495308456004704124999064112058823207754335607350829009030160477720772115861224850409273037494417875115866483884015459647735108291900298247693804149751813126529446644491612774056079868576860641273497213102566852164251828392035830139472452665844068355405457578336747177443859226648347868165662843909986182916824199491402179980056609561764354450692851678737498872826041260030334625217261619226323712410289433761184790583804442095236232284791170785514484982612046424111446647192203505639324688789935719653251092509183090736281645938647964158231954560423292972657074826370695661809786563940597958460170299638508353880581026791938126686116055458474333823517169530302130432489464382450482245396048550986699371435142603299988648933115897062065744240830829022756487172900814770355408982384746836792852432842546879700921572703503695826491827162224564729212904994632425517639689486523799640074332375366912924122902051039496394107340937223941524209365654444647953682911260810443070902418980247535805449931275769445273995957268301997881117416212740260378645710939429422088034078966016021092166339892098378433370039673789625978374601229642236221244489587726971621443017970937548227102147804762288564080838734840015961232560400031082208867467266249685092450178270242092656638960404610117427336655546337544850732485008555601316387408308313079573224286849522280473347679879877222567221011516692784888117887515661239612793904782268028168465409460494810858533321015330053505037451410766662731413460946515392953303989729590401470339457625218068236023655803461544376188949918955013395462169797098493816534525899804420167214193914373210112
  | 4, 2 => 25965616307216092539199840285513040253065729947918342521238402434070743413843110171871366004234951530425933842186367762604021859736220456212585578657197210415070161772713732235594499748112095534699985190852180200358072071458628652493624616826236254100709799500437160761752109342840601482307641409732049711656104313212123387599170664320729527836970628543731195340317718128151072777507642356197069845761653995616458209588693740918535244719205621276363850396045013333420331988227956380993152901544079701997117903750615361404158573213493648247610154766520183376630582670579817804802115157279523681417667251057208129613104359008390781936848989380134162279268357543913370591321924982769545348203691328576925937365076304261028092338192404580659100842715812184321410599901862449399002780392544783483863028317608402794658600178035014729212383988988647382348523591565544051664876130293018747587158248614789199086194009987902185812694441042794831149564601088613732323718708125070875170077957551650049404407245150679297632304996550487857251838113803220100534411404203573892578053577724506732465970216496100817315517051354854342436798259683208673926195401555718567849121872337315931726040596993752012915984850094317082272338130875452240875755715715024897445691090994676144176461096850197937615665905391698179936196735307953174223380039138812734550671942667959213472723804487184870872519471500122809666177353008401608018576320946277328805825521587537063015599289463027966897754001427487398698291678042135042571253786868805503550519579710392272709842947935168170693394894071050827163058049342353197057963917440661976210780844337559692519051891282705110006863539208365499528882769268398404971028098983128195500598345391451328166495092724368527409566420471083167310762900081065355699604622520637116142509418971681686986568126598318622765696009670149711135568842849495926365971670337935256102959121374825006594208222073899415412670711426726028563080806400
  | 4, 3 => 25965616307268361748276661239988131842124085381238105243110747445337547926784984598245496317548771700175325157300978727768561656664949680929075576375965990968381145396591617214635680899577066833361303089523976231755576591194891230834361539360806019233920879776270026195000745252754476854305666693373008299926750711168666358466116703591929060933390136099312028769886112869330662740813604349233572716449339314870836109693880895653744032464530726741419560860613931613926052311541650121869388367388161309403340271487798579486133031497964310642868752395622206101743479306541192720575154013168198398089901021754440579206738641834517919876323946651542080711302118436792641184253246994671247787525828879775607109485384245377471591411070021523510280196921413502852869032570943359987313178476584443891061805285886971016337480198004792058514772854399680901095919030640219197216580526590920652690788133581067680966273856747093215973332006592253979929596774805779464711473106910971755622748679395682687055400653811296144253551906978428780749197004102915520539023915917585480652673687958785162831537117289237997533174174094573717006078061632704271621354833129380386470659380007082292175254862997385686254878668952568306292014321478356364055592209366036113799342797025845361379775900830364164170658391795432599510870239420204461867592773002641375688722925713415220934749118235210052546633366677507748106125682614202026921521575341696441980304259888216431660951563373226960711208907753706928232047735611486187042003670373855118452565167380542121918842219562712521355166371273617588420732883146691720685180270367385333089748642307497329836319320071161230653384472634696992125413605023987178011022959697690238750526580017299978216260640288606434664200584200010453100603875737437690432873074819795794240699672451030552218042251426015331346804136507555966180737730879935957752467094918880224653100067226069633143865759424988443645087770031502355782229295104
  | 5, 0 => 12875565513084989732397793750980496015856298369442694311203851827579197303900735437848070877124181879783450635076202105276971345979432054307094810594362565116006583735914151152643946993766956444959452119880480575778832538571038829041685087107207160680361745328366387567652971279105391382589106701470324679982041760336990773091580175207640583926637892508004973755552735095210007037287201269355713397260155875030340721608498062400761897301762304477039236013495743385640648047372633080298727162606064024057056599250776233598006451040220130027635547489537957894578322561803259656002840976386710464338368294220131575392797179722858684057815913351029784386495548715297341660140159180196969947131395535029865964425303661808621147857896002570585692626836528456182644160203197273845402721203480889704510552975614193019225796956800915458640715081588871715614742078997613701824703266305814635500682848617098376449659578855855595891115844364072722172169122704370331322816250825991145828717519269467932451648848792363098129500006625953051727136589269154775616485456315999703489249070479098977618515301436936269977542453421569674626691948547580633308168424948332112901408957821261415700706015508258374202739490921445523783260862935064459866955229521674000391180023407422991300965529633902747492163631722517711946097457544496991329308417427414551091025114031535019502955276786200414017154028595517593876032228123288674775408497840753698522108630385857675637040645904390002735090165597790230424798224069871691148814704037539041487730207824754718642212444734437659764184933043656467986513335029178242025407176741104901868340144795798849043571611026975326472104615586237676934875303584567641074843167605986060169899083447939484286169953804602696814761141183529531538343104058763032888101642951776947347375018747728583181489636270210499581197549225842439396704780029732178064724913802022993570236620445735586408324930604762308565805301107261370689965260800
  | 5, 1 => 12875565513110865355983697870135143920118356534934352474685964037958304776124434294348766893441580256151997859064940027527585844567760648820831111513221199100043583312308753906731473777661340373955050635428935885908627705589047078532630701083848558823815535084374751496414229945758863725576004499484228898044595871033862572649899592633756779153581595172049881972145512886596647395513126832666635731348695800892950119544230721164681142818619975761898211353575776282291859285382294225493982517708950127408698948728125288540531675998226697696337434153334661099157239843675529614607892473955315038989704571293626568954282878538628624137535877847322135304787145347688298757134946222725652794917005978126372001855257329066202804515398998372601861441650477291168504997390542815575411088590180485358776403516067665431659543064500149939127527347662685502284813537532711663969618818823447051585396284300380433138354220231529456113339939727062224851710716543745387288813273482394591657921835981188330644480480462102162151388431677613505575045486988217550234442938852244236548172128487403098420018915385701355732012851714728335842140001459459416695737062837307255141720880301308492657051379054255901038734581330269750141046327909480575489475628726534762287866785800735290820963847097215386806326897358912181280378215232310412261744553764603868671470401731899605918893166535091498071831081688280514691266350582615653931791587378485120291644016831644733124745761407331348398341009259159509794484071197982565096097292426836783545600061156783976354399196231881819497566295042988489047998448238960905412081562993703806345190848499091322338236779161765012184986053416776035820520390337342671021953473800730467607392781799047745029081911059841562144563662373964974296439993017946179965672185769086978322260709422005457779784053607015694905097211388246690610178071864024652817103254157950167113201988756682789176634472894458579725768445590541646973403922432
  | 5, 2 => 12918379428678053994353068632838329012618531764606333339694755350636431342872964727436253412293431762513024714127098909330680257159362373154562394037358335025991465247942066656360993658010593010571678618138783934913094888440968670379179081272131184915445571867356019068598665653000140470163752110831204548211511247538288926495222866029041336750786571527508719094974090136968080457629538190365600333127750521793337136435910699627602485480519031482911616936443345775409600942609461751117120899814221841264148738711775041883136700061052521096997239233001399836255123295974852392405672045038443178142590282244927760468434655247229759180507700762517241486433334993559751586185252561447973211892829056698051757706245156358787035174135888199578665102534803675075493491910107718986482029598471555545018286644525015110164700690153371974127693599809498807729241820937579024313946010199566501858821527793849994603464313227568070171376389296298837234196780810628907884355977026565239233815198785862322885028025676850966397007257425699679017262261030246872635167457550697947071667935695087456939715581575508209822636168384655939814696061571353479005133705066235508112742632542761279074076975275299940897163338521381838455204120361453275519098587045617771498023503362998220367795635851353701546468503895489030654756455814576269557210421575839955425647466347723989421396046918887325989457213173392093415732860544466850629391813405031060098160212378715066624814677159834400157352871331013670690461495609363175159236143202462218971099473165101411079033765414814140640472692425117780057767203181165601332115712380591733492223803110353027538160291593254723527576364068299207104561959391400531018142865543668540134369967732072547706565368582665223250843020027447933539775196281843235512369201857840510629594870957735861589958576163415374319037381816200384622735750523637801642840673858814401502969655837262003463072363965259147548768816107333822171446247424
  | 5, 3 => 12918379428704102080964098518025151529164950406025092640206672614646031048523145032663644240802525448162856293499162711240828642385575935151718504791536308226391560272285906989932470348273407653274633825555319228568124104548244770275780189254299592971722057898126161279597479137622813993454756935188131991861043877967681340376888171235413291374086294830648230941336491339369147440915967747841822076642893981882406965507469588840220651554392504899546016417599530975001057136738261686439110143644131843558917109222915516316726595111903036543621264708646037626269770989151178950719964317565799725899903558227123997810574378393144283670343562445342475650984059949598989736705789862647507152014081736775990725558369186925464857456390513603337270328318995331553569994302481309489087813673858499900458637385334165306609031979524785517018886923384621940171009513324847857642950181936866783842868670823683493391801917390206219390245238080614164151255110955562961174630040295857569575754795171609237095506386057716968289742979930669955382989200940461978720913480340414052984531815210849877781871360532769776985260565169599064116142864148235205464723618839880534333073381901448721810599149731910483182223405535312377882023108584695802901213474923670784258167594132719259997957423829998407795937311537638577415005647992122060222474861208261705810739924951754751375729145989139383179956362744216298998967176270823391696666094751171775718555628765790680871374374633560118180788777873888235121070090279599182318317406340818700899655320233221065525170376158621317024403368606161354632149089905320057410318934624305318278284734754363074119521424747683290904310812200472528249555171705854469590225393270269274407601989641163769157105539907989514439110992816168410004628398242854267780286167348958399538839224395408861196407429593168149807725603693092325514465642025410186681775717516238909338681601465847218758715184850668578078888516995971407485138370560
  | 6, 0 => 6432445899363675350930443120971649873228575225681786303311135435330684868875881358059847695905048141903422130825819121362470334094465669851826269787163315564274315473654775222036856685905339440176929887430863247398253906305380759142109279517833958079330371003170895438661441405030228912623186404442708681030362034850925295923943682048897615037853624769621395979182341897554794922072416441159856447887268693234933169639549388969486335978978288354254682902919998871060048159248818317829816153697049166636588613961612266448579691073909796636906799018940862737377867557318058462564521039306391143398527135312901116623634362899943093273982121813145605553272163250032313038182500522651770088640351253981246590592030274492757513193730149990888854733698683332475338472998150253314780361120012061816572412292013017589849931452118081389173319765454659584262116839460055744579475770364632938795961519945899454894616612883652832168286645291491674065186925229413175802527626153053088443523450167142390579442670216122960269439591139053152636263577362841567184541644749426747829809424405178351628281616069275113901147147743155810817638904118350835257930868693571654424806625306119498176467543548221732913594294303259124687941126544128427394566510926967393579173250610064810819009987409662955904781263385060617355529890179189335484769397022003459873453521013432171242628960135295785485219886197767585560860097515885335955239751714426121367749735642761774136848712404557181038274543485180969353886347989118381857508951366818054855678563120045602077292772060525909717443762730886639503266106433926833951474983489713917768830962820062881996533076540827654149856447770380399984292914729973816829236994092915753700429691637066928389367443124825783759731781361216126782686683598421853457613744412358766480606550304435427258452222481609575842478591956129749846101309531769306487226213191966843628580983629219821103117596199752085377808369513145725399701913600
  | 6, 1 => 6432445899376634684799535106336833857026350275090072636259905183077916799991731968884860254928272750244015840895125347083905052551966198209351319562390864740142459242268695399305049903671785703993034713870739436483595299619352760227873583171803485412031082029784110308330954141111530510172623542724993364985345029646846601434024895940286707166618145750520866988577955130436108536845323156102250789581957274618018138362817220240875834875078709448574524668031364348251499389857836777775663268268384611180024634153263635424503595386344645315605313659036527751489888254260994992054961678325360171182771864494966002894327493329329915661528047634418590247358001992831659212724605190697018646156013564208651127304142822007427791922155495797246526113296886618221093826771026726786476804911243043681198248456641353983135201525580175157535449054292722268368242468270349709295452209997949080156055565528656935467257264735641069541934575937417584436898060237931839167699581954791202817068312770106235241836268637662094533802667933320806314854019165597889791558278911953554600901474552973590895583056031887757520293730737744160962831291801236301345304431275757312240438459105349951719369056241357456376093673238123668750465365240967816423669365858572527530864786303820222677368930459625568289923009593998513685329293313599397183903837837771174131173544466782261900804816290112368264769256694892166121074329406927881369538781143979866943044716046553689000879530396322338593986157259935832247958206618590909805642036409086174282190340775812684732583352711388951323429681578055285162626974663012576674612303098034428508600522990856656916597416587351130193981337697386975879144708891918878475490573755583301814129677134324798104566762972419760536500842877522856433746312861585260883589258246835628817540316040907050631842124636888911723013590664387222927492683499013276798377888148107896059996696163143282621544982139165105496060371045393361007047344128
  | 6, 2 => 6443135121297082621884363193060073466401202195729062097964825056069341013552426888496524400886516736345296634514063351614907870802042763639186808124864158341588951754853202538949507163623020519679542850529924104369853469665088094672762597189847860903631341108267419137477816173338963513501988858406077152496861370516819639220851709490054245365378517260723503902539061250197623721214779859211498424474432713266976054178125097584735006936779455663779150928879240132924800101546282908649221822917071738253730887411483454259100683440871549517517020976082642675389476978525469586079431487581450316818610500121746788229615002026350881176684218307027253450247743529833325403849637437459057771758207331331181931272487936747483945223609647276166008840719749534557047821213098143331714270463858254849269340753642334502507930773464478315932170212464954134339412433480553898254513396526014645273067881786276351171421372597119669539186417555878998776492675997844663014536102065745060426632897352909302324411212542971363850372988548315681009094224866939625577124531748331581784678159895516291906300159701363915991235846500408130484754336219992753565335550151732902843169584055599159826909088525948261915695133527411732095182544394633545135281702556774829563410312387313500317124172840951984117695554892822204062156160771316166070765295276594666062887755366605742485345143984341876548271455414163086146045766260164033051126836648723523933335003335414710646729750463305204661798454702489535677658895973347783745057204152014622209277465040028449508000757918688834531366983710927356213473539850689708844195029264045623235368583183882906849669077941279783207649977951496377172529938338135227107107575933266760589277114965918549663253769832817925727441993408552009418648199059048418490612239203073054098382974419361081792841633272313291737813714148702978543652979833065113098087579318826773182056274630472021453674146081357250542951385088988178593093779456
  | 6, 3 => 6443135121310085071509736674699559910270415619390137421576955214946944554205675566969757469956248676265684552586918970719014813787300291984823703458962126586019509922348243192429054355337231757024606938679272273044389764989537027322271794361217519984065294199917242652751590158106453435633447217711883800256512476127887789195472626514116546327937740028535769209156460013118901257666407384116843502974634028935360925713842177117925936351521233131577921133942900885325109657804699625307662338719597129560753995284975030569773842531734659278811693147338179491591574676635995400240807758917818808386132478380843285468858230959799747099784950688230436717344680995036905875643340231049919686038273081017226932580232628879750371044643537515987049213010463908205453611587242833723435598640079307590440955316443965442052215911001592893599660954367639496798092563646141191754815901138536333163449580312122612332577949121542073107394670874042330093478086168109163188330686147907339156965854769371953436657276990247192801681959586547199353663754850192480903263225083719107715381049875769016811707209078554650460640470621518219744498229464700178331611837265108774621859674321657097798991336894574663388052740411417350064897631941185433987732363033919385648686834572130374945750886417083824041389863402631599052688529957453877441646041274536890803851711705442428344475240904438557769013904803935784141949752233788568791464634731650694608517304321705033703887140473652694601831505519289996106482222510536312428756464647254092028394821321001431970857246157954203887581033091509902054032984471878441565433067042889703224387008222912090789891035394833099373402686889328143168091705337443815183473097172547820350286125220452979140937970710865094378026832833264956799416577204899598637136026992355203618798125363159351282528036213668193563474509155495551992801351465758877086420367455409713657150860817730512885183485486729796648462662582476499919459844096
  | 7, 0 => 3214893049994919008546046806433504334435574072497118404739997521308898287675909276296776594574396180273268442261958744639078519508855037433357727271023784382056922255355775104672522358328723824735958025770705690072803319677809255713777670020715576941570656079639782692139367150061491499009626171269629423252544437143688888835904173091232954976412950778060496053850755730833392718504640542322554330020963660390422845986994059973163906779643949086417406397420264858039975563008680901121767866394525122585909643380465023416025049737355027605581043987242560115573277143610744882994973913857434626071479329250369618479296132115554644184194468732524239654477054315673149178992957412427875094501609366670294418155071215505731785740212098712795622212526781814095623403071699236575837364478081772167294055840570058972190653117485738010080449528916208326813690624458814946358642237167985708352066265561018798797388489744604268399695804100294639351661883386083187404703855560928896107149758967624229080020635098371065210000548302533591965440982919991843965081130907791372485969872616715436070119463025005766944770710373418446435311747793222048635209294094722835436300190114311317750204437843804605703617267659341334631738275115102349910968916976106231494624811752402106419880214309563566003477541767999839254383930691088854044432784854794577509665373155599274668942876112202117937618795306111851677524335741080581318415757033271001093045729141659789006285858101931686086183091824796230056650818842507191877197466364812723514652896854246313874203393045025544186258261222341360038704651002440510769858594970372100034172501824064945006452465751699758319983422275455124819604308717406520272290030420167859730809906063741264932387527196598101473535306920044158335927960931403714327478400970547847208227433343984164541666697386694914357565660578400723705510330052801075961331610671530095702502181719534720580604773267770394401425632436290828346532560896
  | 7, 1 => 3214893050001404060474873261036810532573485977760456371352992045600070090901688312900064810955587530103456985156322178594217641768698396947553643044784729933553066775872203435858535489340529252818198406814725837816535573381268413843194398708218587019151463761287929328093372404707642075681167292132651064085989443214139691861347711754564284293047327189630842429410302916904777382155614050454566026677661193608443210002919352584017866300859571586938643347226261127098654531092669865709910255538266613217433107713536770955046190640075758731581589085121738766590328375138530597257707039690781205090386508319517046961522445814637795766941564522785306167896059135590590203995479356949553283636905041436727630674130988213799118924076736629866563606618966764410469019390232205896871440323084226561569628483366964011399248736327441375575243324953903006042255198917402111357448552477272664683956308606932773568327676197335270607274106676865465935081524590148238365361185052101630277830145337984729930491189887312415087746111575578090549470517765093814709884511392925772629478918380536704189757381367494783576692537660786649087048887238172992498983075332560936528006957752391630733063799385070775511811757723327129505375275573028038972926901785754866122084937075316025394257010342982566062039441500758180965775210600182000687618478411589198218023066615663578846745432886167827324139097668204845546144657612350332835522489592855584207591989185483246438009885926383684161554795835358381560645052743485829471181392435586631681361918833145150313075158710369609627038591636831372586600579618656460583593674963879909897928463623038672770977265114623433589130753625926707570451593668913445538867289703854574001773841590282914228363420407874393746289475214605692302619440432639398352963526245822373326849596665343496871631258014529897754890003699290220328205613599925149548267422880929235109997402338865253050538718000930909219464328731258673941310341120
  | 7, 2 => 3217563354500746784946295438629374236740108919414593921622210419482666083757571965260717873568942853761269854115602091586120041747636271961150232387884306530824113247879721562214126236541710736502241457455580852181457708072405614158755801280229116275835577579441559733966414604533837730590708188871554033312843186154210399304688221676834778154721244296493029275031934275377186810305781654130109779690566215332574119927007776070850011630675488523900253954870082849889343852869754118083782073122693191583996208454895947048901878321880741248957826108000544541673407998938116570832126514090946694696391221619823817224744619007647321365172445755052091534302021684008414342769728940783460236200346103932025770933774965780535160329488926274574692277526590482575903836465901765009514377983224174787532819249576277987686889710730278329066816706192113977442153349098075277314667654860561781649642192168871960033324520366057463629005775708165194264304853986501476337702530690653656803532609217041262790497288784713461293972153805222809036228784721970578677228209444846241805465755358269993881370456089331862259056073802393100767237422399634392428461067146216513378939531455392093350018105384092883834924743429971095077099172335618314240178942706909336675790950411433517478877385903177181779348080865889521287916481744836918208430940877785219948494191904757362324072870180053855977194509691046478220161837886429414987926228412634579561334799316979424181294237713740783435786222451888848199445269690721747896309180837921519357087807716415557322305071819498129523320439857378381504902773814602224439548826207553334314073675339109599308203964525816273850937522830144153431672200572184820850845142234331564306469449825752659854843380058133742389387404335715846145586852149820630111517488972322905443289808916442011634108587666794511455601671239615806364422167547663305510676227391784378587710312145241344049800734140521360976188373425642923167888441344
  | 7, 3 => 3217563354507242615814192268148702994685054085634104202924734162962198658631619709576317260897471414996720293064684160322264919348295540534939891374764678221886954828691111557495411454185466533224518919676314221652486025775273020446810958106370631987026375964786009460856042242994844737902424776099786437212658436401537116695704917802361790751745591720111266722286486741794515368974058300677348100984169452906740654703006229224646683568591066746711644958982817238155319128395461063142636424066728628601955833245176930988332505300018822393172366514367823804951852068457421683089971465052735882886143766164887397065460407221013723481604501532979083505395608232554311516048055992999010176289209961482315179318973691895091472278226319138752043083568920328174639647387996543647272310183859943741891011941462708293517269868550584879413730038021323773998823267201176358904148815652847624484887477896324857356769223893820361832933102104160438587334021938771709317736562887593894516363119501235581351027173006978392625114775766490439051523037095493694902347362779777312985262240143515361911477417732041613666489879736709683527405097113767840789619993004895974649549938786454376844680619127423166429856056017828037979525499495735683906790347183600126673346037401272087897376154509918884569476311900602481195225980787884223277668378829687754389490098921476785546548069405646294777330901448755955784736827626920236655785281937388644608078931989756991634373591573059955104882318112740370578814649618257465914045901841888072196961784384934053133204587899617445896591844857167453859197329512923026759081398350434641153861445041484625095071955681020760533592239160869985806422638739987104073982671453203925210195620773900281573193489097401746290488489920491191580798694679324749744645216902002356963152303729704619071970504076650253278722156884679689320513101970188949188234534279796882992213160691412367595852230647271612502005353393482699082064461824
  | _, _ => 0

noncomputable def facE (b i : ℕ) : ℤ := (((b >>> (72 * i)) % 2 ^ 72 : ℕ) : ℤ) - 2 ^ 71

noncomputable def facR (b i : ℕ) : ℕ := (b >>> (72 * i)) % 2 ^ 72

noncomputable def lp2 : CB := ⟨12786308645161869918, 0, 1844674410⟩

noncomputable def lp3 : CB := ⟨20265819725231449771, 0, 2771093774⟩

noncomputable def lp5 : CB := ⟨29688889273105011126, 0, 4155077100⟩

noncomputable def lp7 : CB := ⟨35895706509944805895, 0, 5077655245⟩

noncomputable def lp11 : CB := ⟨44233360412730972456, 0, 6233060395⟩

noncomputable def lp13 : CB := ⟨47314964358970452681, 0, 6691784369⟩

noncomputable def lp17 : CB := ⟨52263561463859452975, 0, 7387370786⟩

noncomputable def lp19 : CB := ⟨54315312289168866305, 0, 7617152487⟩

noncomputable def lp23 : CB := ⟨57839659345659999234, 0, 8191648973⟩

noncomputable def lp29 : CB := ⟨62115644396035564048, 0, 8768946627⟩

noncomputable def lamB : ℕ → CB
  | 1 => ⟨0, 0, 0⟩
  | 2 => lp2
  | 3 => lp3
  | 4 => (lp2).add lp2
  | 5 => lp5
  | 6 => (lp2).add lp3
  | 7 => lp7
  | 8 => ((lp2).add lp2).add lp2
  | 9 => (lp3).add lp3
  | 10 => (lp2).add lp5
  | 11 => lp11
  | 12 => ((lp2).add lp2).add lp3
  | 13 => lp13
  | 14 => (lp2).add lp7
  | 15 => (lp3).add lp5
  | 16 => (((lp2).add lp2).add lp2).add lp2
  | 17 => lp17
  | 18 => ((lp2).add lp3).add lp3
  | 19 => lp19
  | 20 => ((lp2).add lp2).add lp5
  | 21 => (lp3).add lp7
  | 22 => (lp2).add lp11
  | 23 => lp23
  | 24 => (((lp2).add lp2).add lp2).add lp3
  | 25 => (lp5).add lp5
  | 26 => (lp2).add lp13
  | 27 => ((lp3).add lp3).add lp3
  | 28 => ((lp2).add lp2).add lp7
  | 29 => lp29
  | 30 => ((lp2).add lp3).add lp5
  | _ => ⟨0, 0, 0⟩

noncomputable def stepU (U F : ℕ → CB) : ℕ → CB := fun n => (U n).mul (F n)

noncomputable def cB (cx cy : ℤ) : CB := ⟨cx * 2 ^ 52, cy * 2 ^ 52, 0⟩

noncomputable def expP (c : CB) (lp : CB) : CB := ((c.mul lp).neg).expBig 7

noncomputable def uAtC (c : CB) : ℕ → CB
  | 1 => CB.one
  | 2 => expP c lp2
  | 3 => expP c lp3
  | 4 => (expP c lp2).mul (expP c lp2)
  | 5 => expP c lp5
  | 6 => (expP c lp2).mul (expP c lp3)
  | 7 => expP c lp7
  | 8 => ((expP c lp2).mul (expP c lp2)).mul (expP c lp2)
  | 9 => (expP c lp3).mul (expP c lp3)
  | 10 => (expP c lp2).mul (expP c lp5)
  | 11 => expP c lp11
  | 12 => ((expP c lp2).mul (expP c lp2)).mul (expP c lp3)
  | 13 => expP c lp13
  | 14 => (expP c lp2).mul (expP c lp7)
  | 15 => (expP c lp3).mul (expP c lp5)
  | 16 => (((expP c lp2).mul (expP c lp2)).mul (expP c lp2)).mul (expP c lp2)
  | 17 => expP c lp17
  | 18 => ((expP c lp2).mul (expP c lp3)).mul (expP c lp3)
  | 19 => expP c lp19
  | 20 => ((expP c lp2).mul (expP c lp2)).mul (expP c lp5)
  | 21 => (expP c lp3).mul (expP c lp7)
  | 22 => (expP c lp2).mul (expP c lp11)
  | 23 => expP c lp23
  | 24 => (((expP c lp2).mul (expP c lp2)).mul (expP c lp2)).mul (expP c lp3)
  | 25 => (expP c lp5).mul (expP c lp5)
  | 26 => (expP c lp2).mul (expP c lp13)
  | 27 => ((expP c lp3).mul (expP c lp3)).mul (expP c lp3)
  | 28 => ((expP c lp2).mul (expP c lp2)).mul (expP c lp7)
  | 29 => expP c lp29
  | 30 => ((expP c lp2).mul (expP c lp3)).mul (expP c lp5)
  | _ => CB.one

noncomputable def uAt (cx cy : ℤ) : ℕ → CB := uAtC (cB cx cy)

noncomputable def facB (dx dy : ℤ) : ℕ → CB := fun n => (((cB dx dy).mul (lamB n)).neg).expT

noncomputable def aNB (cx cy : ℤ) : CB :=
  let dx := cx - 4096
  let D := dx * dx + cy * cy
  ((⟨(SS : ℤ) / 2, 0, 0⟩ : CB).add ⟨(30 * dx * 4096 * SS) / D, (-30 * cy * 4096 * SS) / D, 2⟩).add
    ⟨(cx * 2 ^ 52) / 360, (cy * 2 ^ 52) / 360, 2⟩

noncomputable def sumB (f : ℕ → CB) : ℕ → CB
  | 0 => ⟨0, 0, 0⟩
  | k + 1 => (sumB f k).add (f (k + 1))

noncomputable def CB.up (b : CB) : ℕ := b.nrm + b.r

noncomputable def sumK (U : ℕ → CB) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumK U k + ((U (k + 1)).up * (lamB (k + 1)).up ^ 2) / SS ^ 2 + 1

noncomputable def Aof (a : CB) (U : ℕ → CB) : CB := (sumB U 29).add (a.mul (U 30))

noncomputable def Bof (a : CB) (U : ℕ → CB) : CB :=
  ((sumB (fun n => (lamB n).mul (U n)) 29).add ((lamB 30).mul (a.mul (U 30)))).neg

noncomputable def Kof (a : CB) (U : ℕ → CB) : ℕ :=
  sumK U 29 + (a.up * (U 30).up * (lamB 30).up ^ 2) / SS ^ 3 + 1

noncomputable def kapOf (U : ℕ → CB) : ℕ := (U 30).up / 3 + 1

noncomputable def BRc : ℕ := 11068046444225731

noncomputable def checkIneq (A B : CB) (K kap BR d2 : ℕ) : Bool :=
  let rhs := B.up * 3 * d2 + K * 9 + kap * 3 * d2 + BR * d2 * d2
  decide (((rhs + A.r * d2 * d2 : ℕ) : ℤ) ^ 2 < (A.x ^ 2 + A.y ^ 2) * ((d2 : ℤ) ^ 4))

noncomputable def cellOK (cx cy : ℤ) (l : ℕ) (U : ℕ → CB) : Bool :=
  let a := aNB cx cy
  checkIneq (Aof a U) (Bof a U) (Kof a U) (kapOf U) BRc (2 ^ (5 + l))

noncomputable def C0X : ℤ := 8388608
noncomputable def C0Y : ℤ := 237141337
noncomputable def R1u : ℤ := 134217

noncomputable def inAnn (cx cy : ℤ) (l : ℕ) : Bool :=
  let h : ℤ := 2 ^ (8 - l)
  let f := fun (a b : ℤ) => decide (((cx + a * h) * 4096 - C0X) ^ 2 + ((cy + b * h) * 4096 - C0Y) ^ 2 ≤ R1u ^ 2)
  f 1 1 && f 1 (-1) && f (-1) 1 && f (-1) (-1)

noncomputable def facF (l d : ℕ) : ℕ → CB := fun n =>
  if 30 < n then ⟨0, 0, 0⟩ else
    let b := facRow l d
    let i := (n - 1) * 3
    ⟨facE b i, facE b (i + 1), facR b (i + 2)⟩

noncomputable def dirX : ℕ → ℤ
  | 0 => 1 | 1 => 1 | 2 => -1 | _ => -1

noncomputable def dirY : ℕ → ℤ
  | 0 => 1 | 1 => -1 | 2 => 1 | _ => -1

noncomputable def allUpTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f (k + 1) && allUpTo f k

noncomputable def checkFac (l d : ℕ) : Bool :=
  allUpTo (fun n => decide (facF l d n = facB (dirX d * 2 ^ (7 - l)) (dirY d * 2 ^ (7 - l)) n)) 30

noncomputable def qt : ℕ → ℤ → ℤ → ℕ → (ℕ → CB) → Bool
  | 0, cx, cy, l, U => inAnn cx cy l || cellOK cx cy l U
  | d + 1, cx, cy, l, U => inAnn cx cy l || cellOK cx cy l U ||
      (let q : ℤ := 2 ^ (7 - l)
       qt d (cx + q) (cy + q) (l + 1) (stepU U (facF l 0)) &&
       qt d (cx + q) (cy - q) (l + 1) (stepU U (facF l 1)) &&
       qt d (cx - q) (cy + q) (l + 1) (stepU U (facF l 2)) &&
       qt d (cx - q) (cy - q) (l + 1) (stepU U (facF l 3)))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_0_0 : checkFac 0 0 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_0_1 : checkFac 0 1 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_0_2 : checkFac 0 2 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_0_3 : checkFac 0 3 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_1_0 : checkFac 1 0 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_1_1 : checkFac 1 1 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_1_2 : checkFac 1 2 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_1_3 : checkFac 1 3 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_2_0 : checkFac 2 0 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_2_1 : checkFac 2 1 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_2_2 : checkFac 2 2 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_2_3 : checkFac 2 3 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_3_0 : checkFac 3 0 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_3_1 : checkFac 3 1 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_3_2 : checkFac 3 2 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_3_3 : checkFac 3 3 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_4_0 : checkFac 4 0 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_4_1 : checkFac 4 1 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_4_2 : checkFac 4 2 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_4_3 : checkFac 4 3 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_5_0 : checkFac 5 0 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_5_1 : checkFac 5 1 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_5_2 : checkFac 5 2 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_5_3 : checkFac 5 3 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_6_0 : checkFac 6 0 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_6_1 : checkFac 6 1 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_6_2 : checkFac 6 2 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_6_3 : checkFac 6 3 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_7_0 : checkFac 7 0 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_7_1 : checkFac 7 1 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_7_2 : checkFac 7 2 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def fc_7_3 : checkFac 7 3 = true := by decide +kernel

noncomputable def facAll_b : ∀ l d, l < 8 → d < 4 → checkFac l d = true := by
  intro l d hl hd
  interval_cases l <;> interval_cases d
  exacts [fc_0_0, fc_0_1, fc_0_2, fc_0_3, fc_1_0, fc_1_1, fc_1_2, fc_1_3, fc_2_0, fc_2_1, fc_2_2, fc_2_3, fc_3_0, fc_3_1, fc_3_2, fc_3_3, fc_4_0, fc_4_1, fc_4_2, fc_4_3, fc_5_0, fc_5_1, fc_5_2, fc_5_3, fc_6_0, fc_6_1, fc_6_2, fc_6_3, fc_7_0, fc_7_1, fc_7_2, fc_7_3]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_0 : qt 7 2304 49920 0 (uAt 2304 49920) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_1 : qt 7 2304 50432 0 (uAt 2304 50432) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_2 : qt 7 2304 50944 0 (uAt 2304 50944) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_3 : qt 7 2304 51456 0 (uAt 2304 51456) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_4 : qt 7 2304 51968 0 (uAt 2304 51968) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_5 : qt 7 2304 52480 0 (uAt 2304 52480) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_6 : qt 7 2304 52992 0 (uAt 2304 52992) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_7 : qt 7 2304 53504 0 (uAt 2304 53504) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_8 : qt 7 2304 54016 0 (uAt 2304 54016) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_9 : qt 7 2304 54528 0 (uAt 2304 54528) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_10 : qt 7 2304 55040 0 (uAt 2304 55040) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_11 : qt 7 2304 55552 0 (uAt 2304 55552) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_12 : qt 7 2304 56064 0 (uAt 2304 56064) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_13 : qt 7 2304 56576 0 (uAt 2304 56576) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_14 : qt 7 2304 57088 0 (uAt 2304 57088) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_15 : qt 6 2432 57728 1 (uAt 2432 57728) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_16 : qt 6 2432 57472 1 (uAt 2432 57472) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_17 : qt 5 2240 57792 2 (uAt 2240 57792) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_18 : qt 5 2240 57664 2 (uAt 2240 57664) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_19 : qt 5 2112 57792 2 (uAt 2112 57792) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_20 : qt 5 2112 57664 2 (uAt 2112 57664) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_21 : qt 6 2176 57472 1 (uAt 2176 57472) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_22 : qt 6 2432 58240 1 (uAt 2432 58240) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_23 : qt 6 2432 57984 1 (uAt 2432 57984) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_24 : qt 6 2176 58240 1 (uAt 2176 58240) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_25 : qt 5 2240 58048 2 (uAt 2240 58048) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_26 : qt 5 2240 57920 2 (uAt 2240 57920) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_27 : qt 5 2112 58048 2 (uAt 2112 58048) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_28 : qt 4 2144 57952 3 (uAt 2144 57952) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_29 : qt 4 2144 57888 3 (uAt 2144 57888) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_30 : qt 4 2080 57952 3 (uAt 2080 57952) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_31 : qt 3 2096 57904 4 (uAt 2096 57904) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_32 : qt 3 2096 57872 4 (uAt 2096 57872) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_33 : qt 3 2064 57904 4 (uAt 2064 57904) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_34 : qt 3 2064 57872 4 (uAt 2064 57872) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_35 : qt 6 2432 58752 1 (uAt 2432 58752) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_36 : qt 6 2432 58496 1 (uAt 2432 58496) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_37 : qt 6 2176 58752 1 (uAt 2176 58752) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_38 : qt 6 2176 58496 1 (uAt 2176 58496) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_39 : qt 7 2304 59136 0 (uAt 2304 59136) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_40 : qt 7 2304 59648 0 (uAt 2304 59648) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_41 : qt 7 2304 60160 0 (uAt 2304 60160) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_42 : qt 7 2304 60672 0 (uAt 2304 60672) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_43 : qt 7 2304 61184 0 (uAt 2304 61184) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_44 : qt 7 2304 61696 0 (uAt 2304 61696) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_45 : qt 7 2304 62208 0 (uAt 2304 62208) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_46 : qt 7 2304 62720 0 (uAt 2304 62720) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_47 : qt 7 2304 63232 0 (uAt 2304 63232) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_48 : qt 7 2304 63744 0 (uAt 2304 63744) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_49 : qt 7 2304 64256 0 (uAt 2304 64256) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_50 : qt 7 2304 64768 0 (uAt 2304 64768) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_51 : qt 7 2816 49920 0 (uAt 2816 49920) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_52 : qt 7 2816 50432 0 (uAt 2816 50432) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_53 : qt 7 2816 50944 0 (uAt 2816 50944) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_54 : qt 7 2816 51456 0 (uAt 2816 51456) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_55 : qt 7 2816 51968 0 (uAt 2816 51968) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_56 : qt 7 2816 52480 0 (uAt 2816 52480) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_57 : qt 7 2816 52992 0 (uAt 2816 52992) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_58 : qt 7 2816 53504 0 (uAt 2816 53504) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_59 : qt 7 2816 54016 0 (uAt 2816 54016) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_60 : qt 7 2816 54528 0 (uAt 2816 54528) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_61 : qt 7 2816 55040 0 (uAt 2816 55040) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_62 : qt 7 2816 55552 0 (uAt 2816 55552) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_63 : qt 7 2816 56064 0 (uAt 2816 56064) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_64 : qt 7 2816 56576 0 (uAt 2816 56576) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_65 : qt 7 2816 57088 0 (uAt 2816 57088) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_66 : qt 7 2816 57600 0 (uAt 2816 57600) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_67 : qt 7 2816 58112 0 (uAt 2816 58112) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_68 : qt 7 2816 58624 0 (uAt 2816 58624) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_69 : qt 7 2816 59136 0 (uAt 2816 59136) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_70 : qt 7 2816 59648 0 (uAt 2816 59648) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_71 : qt 7 2816 60160 0 (uAt 2816 60160) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_72 : qt 7 2816 60672 0 (uAt 2816 60672) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_73 : qt 7 2816 61184 0 (uAt 2816 61184) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_74 : qt 7 2816 61696 0 (uAt 2816 61696) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_75 : qt 7 2816 62208 0 (uAt 2816 62208) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_76 : qt 7 2816 62720 0 (uAt 2816 62720) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_77 : qt 7 2816 63232 0 (uAt 2816 63232) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_78 : qt 7 2816 63744 0 (uAt 2816 63744) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_79 : qt 7 2816 64256 0 (uAt 2816 64256) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_80 : qt 7 2816 64768 0 (uAt 2816 64768) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_81 : qt 7 3328 49920 0 (uAt 3328 49920) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_82 : qt 7 3328 50432 0 (uAt 3328 50432) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_83 : qt 7 3328 50944 0 (uAt 3328 50944) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_84 : qt 7 3328 51456 0 (uAt 3328 51456) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_85 : qt 7 3328 51968 0 (uAt 3328 51968) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_86 : qt 7 3328 52480 0 (uAt 3328 52480) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_87 : qt 7 3328 52992 0 (uAt 3328 52992) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_88 : qt 7 3328 53504 0 (uAt 3328 53504) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_89 : qt 7 3328 54016 0 (uAt 3328 54016) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_90 : qt 7 3328 54528 0 (uAt 3328 54528) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_91 : qt 7 3328 55040 0 (uAt 3328 55040) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_92 : qt 7 3328 55552 0 (uAt 3328 55552) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_93 : qt 7 3328 56064 0 (uAt 3328 56064) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_94 : qt 7 3328 56576 0 (uAt 3328 56576) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_95 : qt 7 3328 57088 0 (uAt 3328 57088) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_96 : qt 7 3328 57600 0 (uAt 3328 57600) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_97 : qt 7 3328 58112 0 (uAt 3328 58112) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_98 : qt 7 3328 58624 0 (uAt 3328 58624) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_99 : qt 7 3328 59136 0 (uAt 3328 59136) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_100 : qt 7 3328 59648 0 (uAt 3328 59648) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_101 : qt 7 3328 60160 0 (uAt 3328 60160) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_102 : qt 7 3328 60672 0 (uAt 3328 60672) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_103 : qt 7 3328 61184 0 (uAt 3328 61184) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_104 : qt 7 3328 61696 0 (uAt 3328 61696) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_105 : qt 7 3328 62208 0 (uAt 3328 62208) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_106 : qt 7 3328 62720 0 (uAt 3328 62720) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_107 : qt 7 3328 63232 0 (uAt 3328 63232) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_108 : qt 7 3328 63744 0 (uAt 3328 63744) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_109 : qt 7 3328 64256 0 (uAt 3328 64256) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_110 : qt 7 3328 64768 0 (uAt 3328 64768) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_111 : qt 7 3840 49920 0 (uAt 3840 49920) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_112 : qt 7 3840 50432 0 (uAt 3840 50432) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_113 : qt 7 3840 50944 0 (uAt 3840 50944) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_114 : qt 7 3840 51456 0 (uAt 3840 51456) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_115 : qt 7 3840 51968 0 (uAt 3840 51968) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_116 : qt 7 3840 52480 0 (uAt 3840 52480) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_117 : qt 7 3840 52992 0 (uAt 3840 52992) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_118 : qt 7 3840 53504 0 (uAt 3840 53504) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_119 : qt 7 3840 54016 0 (uAt 3840 54016) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_120 : qt 7 3840 54528 0 (uAt 3840 54528) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_121 : qt 7 3840 55040 0 (uAt 3840 55040) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_122 : qt 7 3840 55552 0 (uAt 3840 55552) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_123 : qt 7 3840 56064 0 (uAt 3840 56064) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_124 : qt 7 3840 56576 0 (uAt 3840 56576) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_125 : qt 7 3840 57088 0 (uAt 3840 57088) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_126 : qt 7 3840 57600 0 (uAt 3840 57600) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_127 : qt 7 3840 58112 0 (uAt 3840 58112) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_128 : qt 7 3840 58624 0 (uAt 3840 58624) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_129 : qt 7 3840 59136 0 (uAt 3840 59136) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_130 : qt 7 3840 59648 0 (uAt 3840 59648) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_131 : qt 7 3840 60160 0 (uAt 3840 60160) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_132 : qt 7 3840 60672 0 (uAt 3840 60672) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_133 : qt 7 3840 61184 0 (uAt 3840 61184) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_134 : qt 7 3840 61696 0 (uAt 3840 61696) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_135 : qt 7 3840 62208 0 (uAt 3840 62208) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_136 : qt 7 3840 62720 0 (uAt 3840 62720) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_137 : qt 7 3840 63232 0 (uAt 3840 63232) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_138 : qt 7 3840 63744 0 (uAt 3840 63744) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_139 : qt 7 3840 64256 0 (uAt 3840 64256) = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def jb_140 : qt 7 3840 64768 0 (uAt 3840 64768) = true := by decide +kernel

noncomputable def cplx24 (cx cy : ℤ) : ℂ := ⟨(cx : ℝ) / 16777216, (cy : ℝ) / 16777216⟩

noncomputable def cB24 (cx cy : ℤ) : CB := ⟨cx * 2 ^ 40, cy * 2 ^ 40, 0⟩

noncomputable def aNB24 (cx cy : ℤ) : CB :=
  let dx := cx - 16777216
  let D := dx * dx + cy * cy
  ((⟨(SS : ℤ) / 2, 0, 0⟩ : CB).add ⟨(30 * dx * 16777216 * SS) / D, (-30 * cy * 16777216 * SS) / D, 2⟩).add
    ⟨(cx * 2 ^ 40) / 360, (cy * 2 ^ 40) / 360, 2⟩

noncomputable def CB.mem_exact24 (cx cy : ℤ) : CB.mem (cplx24 cx cy) (cB24 cx cy) := by
  unfold CB.mem CB.c cB24 cplx24
  have : (⟨(cx : ℝ) / 16777216, (cy : ℝ) / 16777216⟩ : ℂ) = ⟨((cx * 2 ^ 40 : ℤ) : ℝ) / SS, ((cy * 2 ^ 40 : ℤ) : ℝ) / SS⟩ := by
    apply Complex.ext <;> simp <;> unfold SS <;> push_cast <;> ring
  rw [this]; simp

noncomputable def MA0 : ℤ := 502500000000000
noncomputable def RA0 : ℕ := 1800000000000
noncomputable def MB0 : ℤ := 14833000000000000000
noncomputable def RB0 : ℕ := 5000000000000
noncomputable def KK0 : ℕ := 1062000000000000000000

noncomputable def c0chk : Bool :=
  let a := aNB24 C0X C0Y
  let U := uAtC (cB24 C0X C0Y)
  let A := Aof a U
  let B := Bof a U
  decide (A.x ^ 2 + A.y ^ 2 ≤ MA0 ^ 2) && decide (A.r ≤ RA0) && decide (MB0 ^ 2 ≤ B.x ^ 2 + B.y ^ 2) &&
    decide (B.r ≤ RB0) && decide (Kof a U ≤ KK0)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
noncomputable def c0chk_ok : c0chk = true := by decide +kernel

noncomputable def uu (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-s)
noncomputable def aNt (c : ℂ) : ℂ := 1 / 2 + 30 / (c - 1) + c / 360
noncomputable def At (c : ℂ) : ℂ := (∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n c) + aNt c * uu 30 c
noncomputable def Bt (c : ℂ) : ℂ :=
  -((∑ n ∈ Finset.Ico (1 : ℕ) 30, ((Real.log n : ℝ) : ℂ) * uu n c) + ((Real.log 30 : ℝ) : ℂ) * (aNt c * uu 30 c))
noncomputable def Kt (c : ℂ) : ℝ :=
  (∑ n ∈ Finset.Ico (1 : ℕ) 30, ‖uu n c‖ * (Real.log n) ^ 2) + ‖aNt c‖ * ‖uu 30 c‖ * (Real.log 30) ^ 2

noncomputable def uu_add (n : ℕ) (hn : 1 ≤ n) (c h : ℂ) :
    uu n (c + h) = uu n c * Complex.exp (-(((Real.log n : ℝ) : ℂ) * h)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold uu
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_add]
  congr 1
  rw [show ((Real.log n : ℝ) : ℂ) = Complex.log (n : ℂ) by
    rw [Complex.ofReal_log (Nat.cast_nonneg n)]; simp]
  ring

noncomputable def EMmain_eq (s : ℂ) (hs : s ≠ 1) :
    EMmain 30 s = (∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n s) + uu 30 s * (1 / 2 + 30 / (s - 1) + s / 360) := by
  have h0 : ((30 : ℕ) : ℂ) ≠ 0 := by norm_num
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  unfold EMmain uu
  have e1 : ((30 : ℕ) : ℂ) ^ (1 - s) = 30 * ((30 : ℕ) : ℂ) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ h0, Complex.cpow_one]; norm_num
  have e2 : ((30 : ℕ) : ℂ) ^ (-s - 1) = ((30 : ℕ) : ℂ) ^ (-s) / 30 := by
    rw [show -s - 1 = -s + -1 by ring, Complex.cpow_add _ _ h0, Complex.cpow_neg_one]; norm_num
      ; ring
  rw [e1, e2]
  field_simp
  ring

noncomputable def exp_rem (lam : ℝ) (h : ℂ) (hl : ‖((lam : ℝ) : ℂ) * h‖ ≤ 1) :
    ‖Complex.exp (-((lam : ℂ) * h)) - (1 - (lam : ℂ) * h)‖ ≤ lam ^ 2 * ‖h‖ ^ 2 := by
  have := Complex.norm_exp_sub_one_sub_id_le (x := -((lam : ℂ) * h)) (by rwa [norm_neg])
  rw [show Complex.exp (-((lam : ℂ) * h)) - (1 - (lam : ℂ) * h)
      = Complex.exp (-((lam : ℂ) * h)) - 1 - -((lam : ℂ) * h) by ring]
  refine this.trans (le_of_eq ?_)
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

noncomputable def aff_corr (c h : ℂ) (hc1' : c - 1 ≠ 0) (hch1' : c + h - 1 ≠ 0) :
    (1 / 2 + 30 / (c + h - 1) + (c + h) / 360 : ℂ)
      = aNt c + (-(30 * h) / ((c + h - 1) * (c - 1)) + h / 360) := by
  unfold aNt; field_simp; ring

noncomputable def affine (c h : ℂ) (hlog : Real.log 30 * ‖h‖ ≤ 1) (hc1 : c ≠ 1) (hch1 : c + h ≠ 1) :
    ‖EMmain 30 (c + h) - At c - Bt c * h‖ ≤
      Kt c * ‖h‖ ^ 2 + ‖uu 30 (c + h)‖ * ‖h‖ * (30 / (‖c + h - 1‖ * ‖c - 1‖) + 1 / 360) := by
  set ε : ℕ → ℂ := fun n => Complex.exp (-(((Real.log n : ℝ) : ℂ) * h)) - (1 - ((Real.log n : ℝ) : ℂ) * h)
    with hε
  have hlogn : ∀ n : ℕ, 1 ≤ n → n ≤ 30 → ‖((Real.log n : ℝ) : ℂ) * h‖ ≤ 1 := by
    intro n h1 h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h1))]
    refine le_trans ?_ hlog
    have : Real.log n ≤ Real.log 30 :=
      Real.log_le_log (Nat.cast_pos.2 (by omega)) (by exact_mod_cast h2)
    exact mul_le_mul_of_nonneg_right this (norm_nonneg h)
  have hεb : ∀ n : ℕ, 1 ≤ n → n ≤ 30 → ‖ε n‖ ≤ (Real.log n) ^ 2 * ‖h‖ ^ 2 := fun n h1 h2 =>
    exp_rem _ h (hlogn n h1 h2)
  have hu : ∀ n : ℕ, 1 ≤ n → uu n (c + h) = uu n c * (1 - ((Real.log n : ℝ) : ℂ) * h) + uu n c * ε n := by
    intro n hn; rw [uu_add n hn]; simp only [hε]; ring
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.2 hc1
  have hch1' : c + h - 1 ≠ 0 := sub_ne_zero.2 hch1
  have hcorr := aff_corr c h hc1' hch1'
  have hsum : ∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n (c + h)
      = (∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n c) - h * (∑ n ∈ Finset.Ico (1 : ℕ) 30, ((Real.log n : ℝ) : ℂ) * uu n c)
        + ∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n c * ε n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hu n (Finset.mem_Ico.mp hn).1]; ring
  have key : EMmain 30 (c + h) - At c - Bt c * h
      = (∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n c * ε n) + aNt c * uu 30 c * ε 30
        + uu 30 (c + h) * (-(30 * h) / ((c + h - 1) * (c - 1)) + h / 360) := by
    rw [EMmain_eq _ hch1, hcorr, hsum, hu 30 (by norm_num)]
    unfold At Bt
    ring
  rw [key]
  have b1 : ‖∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n c * ε n‖ ≤
      (∑ n ∈ Finset.Ico (1 : ℕ) 30, ‖uu n c‖ * (Real.log n) ^ 2) * ‖h‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have := Finset.mem_Ico.mp hn
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hεb n this.1 (by omega)) (norm_nonneg _)
  have b2 : ‖aNt c * uu 30 c * ε 30‖ ≤ ‖aNt c‖ * ‖uu 30 c‖ * (Real.log 30) ^ 2 * ‖h‖ ^ 2 := by
    rw [norm_mul, norm_mul, mul_assoc (‖aNt c‖ * ‖uu 30 c‖)]
    have := hεb 30 (by norm_num) le_rfl
    rw [Nat.cast_ofNat] at this
    exact mul_le_mul_of_nonneg_left this (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have b3 : ‖uu 30 (c + h) * (-(30 * h) / ((c + h - 1) * (c - 1)) + h / 360)‖ ≤
      ‖uu 30 (c + h)‖ * ‖h‖ * (30 / (‖c + h - 1‖ * ‖c - 1‖) + 1 / 360) := by
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_div, norm_div, norm_neg, norm_mul, norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  calc _ ≤ ‖(∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n c * ε n) + aNt c * uu 30 c * ε 30‖
        + ‖uu 30 (c + h) * (-(30 * h) / ((c + h - 1) * (c - 1)) + h / 360)‖ := norm_add_le _ _
    _ ≤ ‖∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n c * ε n‖ + ‖aNt c * uu 30 c * ε 30‖
        + ‖uu 30 (c + h) * (-(30 * h) / ((c + h - 1) * (c - 1)) + h / 360)‖ := by
          have := norm_add_le (∑ n ∈ Finset.Ico (1 : ℕ) 30, uu n c * ε n) (aNt c * uu 30 c * ε 30)
          linarith only [this]
    _ ≤ _ := by
      unfold Kt
      linarith only [b1, b2, b3]

noncomputable def CB.mem_real (t : ℝ) (l : ℤ) (r : ℕ) (h : |t - l / (SS:ℝ)| ≤ r / (SS:ℝ)) :
    CB.mem (t : ℂ) ⟨l, 0, r⟩ := by
  unfold CB.mem CB.c
  have : (t : ℂ) - ⟨(l : ℝ) / SS, ((0 : ℤ) : ℝ) / SS⟩ = ((t - l / (SS:ℝ) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [this, Complex.norm_real, Real.norm_eq_abs]; exact h

noncomputable def CB.mem_zero : CB.mem 0 ⟨0, 0, 0⟩ := by
  unfold CB.mem CB.c
  rw [show (⟨((0:ℤ):ℝ) / SS, ((0:ℤ):ℝ) / SS⟩ : ℂ) = 0 by apply Complex.ext <;> simp]
  simp

noncomputable def CB.mem_exact (cx cy : ℤ) : CB.mem ⟨(cx : ℝ) / 4096, (cy : ℝ) / 4096⟩ (cB cx cy) := by
  unfold CB.mem CB.c cB
  have : (⟨(cx : ℝ) / 4096, (cy : ℝ) / 4096⟩ : ℂ) = ⟨((cx * 2 ^ 52 : ℤ) : ℝ) / SS, ((cy * 2 ^ 52 : ℤ) : ℝ) / SS⟩ := by
    apply Complex.ext <;> simp <;> unfold SS <;> push_cast <;> ring
  rw [this]; simp

noncomputable def lp2_mem : CB.mem ((Real.log 2 : ℝ) : ℂ) lp2 := CB.mem_real _ _ _ log2_b

noncomputable def lp3_mem : CB.mem ((Real.log 3 : ℝ) : ℂ) lp3 := CB.mem_real _ _ _ log3_b

noncomputable def lp5_mem : CB.mem ((Real.log 5 : ℝ) : ℂ) lp5 := CB.mem_real _ _ _ log5_b

noncomputable def lp7_mem : CB.mem ((Real.log 7 : ℝ) : ℂ) lp7 := CB.mem_real _ _ _ log7_b

noncomputable def lp11_mem : CB.mem ((Real.log 11 : ℝ) : ℂ) lp11 := CB.mem_real _ _ _ log11_b

noncomputable def lp13_mem : CB.mem ((Real.log 13 : ℝ) : ℂ) lp13 := CB.mem_real _ _ _ log13_b

noncomputable def lp17_mem : CB.mem ((Real.log 17 : ℝ) : ℂ) lp17 := CB.mem_real _ _ _ log17_b

noncomputable def lp19_mem : CB.mem ((Real.log 19 : ℝ) : ℂ) lp19 := CB.mem_real _ _ _ log19_b

noncomputable def lp23_mem : CB.mem ((Real.log 23 : ℝ) : ℂ) lp23 := CB.mem_real _ _ _ log23_b

noncomputable def lp29_mem : CB.mem ((Real.log 29 : ℝ) : ℂ) lp29 := CB.mem_real _ _ _ log29_b

noncomputable def lamB_mem_1 : CB.mem ((Real.log ((1:ℕ):ℝ) : ℝ) : ℂ) (lamB 1) := by
  simpa [lamB] using CB.mem_zero

noncomputable def lamB_mem_2 : CB.mem ((Real.log (((2:ℕ)):ℝ) : ℝ) : ℂ) (lamB 2) := by
  have e : Real.log (((2:ℕ)):ℝ) = Real.log 2 := by
    rw [show (((2:ℕ)):ℝ) = (2:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp2_mem

noncomputable def lamB_mem_3 : CB.mem ((Real.log (((3:ℕ)):ℝ) : ℝ) : ℂ) (lamB 3) := by
  have e : Real.log (((3:ℕ)):ℝ) = Real.log 3 := by
    rw [show (((3:ℕ)):ℝ) = (3:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp3_mem

noncomputable def lamB_mem_4 : CB.mem ((Real.log (((4:ℕ)):ℝ) : ℝ) : ℂ) (lamB 4) := by
  have e : Real.log (((4:ℕ)):ℝ) = (Real.log 2) + Real.log 2 := by
    rw [show (((4:ℕ)):ℝ) = (2:ℝ) * (2:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp2_mem) lp2_mem

noncomputable def lamB_mem_5 : CB.mem ((Real.log (((5:ℕ)):ℝ) : ℝ) : ℂ) (lamB 5) := by
  have e : Real.log (((5:ℕ)):ℝ) = Real.log 5 := by
    rw [show (((5:ℕ)):ℝ) = (5:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp5_mem

noncomputable def lamB_mem_6 : CB.mem ((Real.log (((6:ℕ)):ℝ) : ℝ) : ℂ) (lamB 6) := by
  have e : Real.log (((6:ℕ)):ℝ) = (Real.log 2) + Real.log 3 := by
    rw [show (((6:ℕ)):ℝ) = (2:ℝ) * (3:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp2_mem) lp3_mem

noncomputable def lamB_mem_7 : CB.mem ((Real.log (((7:ℕ)):ℝ) : ℝ) : ℂ) (lamB 7) := by
  have e : Real.log (((7:ℕ)):ℝ) = Real.log 7 := by
    rw [show (((7:ℕ)):ℝ) = (7:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp7_mem

noncomputable def lamB_mem_8 : CB.mem ((Real.log (((8:ℕ)):ℝ) : ℝ) : ℂ) (lamB 8) := by
  have e : Real.log (((8:ℕ)):ℝ) = ((Real.log 2) + Real.log 2) + Real.log 2 := by
    rw [show (((8:ℕ)):ℝ) = (2:ℝ) * (2:ℝ) * (2:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (CB.add_sound (lp2_mem) lp2_mem) lp2_mem

noncomputable def lamB_mem_9 : CB.mem ((Real.log (((9:ℕ)):ℝ) : ℝ) : ℂ) (lamB 9) := by
  have e : Real.log (((9:ℕ)):ℝ) = (Real.log 3) + Real.log 3 := by
    rw [show (((9:ℕ)):ℝ) = (3:ℝ) * (3:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp3_mem) lp3_mem

noncomputable def lamB_mem_10 : CB.mem ((Real.log (((10:ℕ)):ℝ) : ℝ) : ℂ) (lamB 10) := by
  have e : Real.log (((10:ℕ)):ℝ) = (Real.log 2) + Real.log 5 := by
    rw [show (((10:ℕ)):ℝ) = (2:ℝ) * (5:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp2_mem) lp5_mem

noncomputable def lamB_mem_11 : CB.mem ((Real.log (((11:ℕ)):ℝ) : ℝ) : ℂ) (lamB 11) := by
  have e : Real.log (((11:ℕ)):ℝ) = Real.log 11 := by
    rw [show (((11:ℕ)):ℝ) = (11:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp11_mem

noncomputable def lamB_mem_12 : CB.mem ((Real.log (((12:ℕ)):ℝ) : ℝ) : ℂ) (lamB 12) := by
  have e : Real.log (((12:ℕ)):ℝ) = ((Real.log 2) + Real.log 2) + Real.log 3 := by
    rw [show (((12:ℕ)):ℝ) = (2:ℝ) * (2:ℝ) * (3:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (CB.add_sound (lp2_mem) lp2_mem) lp3_mem

noncomputable def lamB_mem_13 : CB.mem ((Real.log (((13:ℕ)):ℝ) : ℝ) : ℂ) (lamB 13) := by
  have e : Real.log (((13:ℕ)):ℝ) = Real.log 13 := by
    rw [show (((13:ℕ)):ℝ) = (13:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp13_mem

noncomputable def lamB_mem_14 : CB.mem ((Real.log (((14:ℕ)):ℝ) : ℝ) : ℂ) (lamB 14) := by
  have e : Real.log (((14:ℕ)):ℝ) = (Real.log 2) + Real.log 7 := by
    rw [show (((14:ℕ)):ℝ) = (2:ℝ) * (7:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp2_mem) lp7_mem

noncomputable def lamB_mem_15 : CB.mem ((Real.log (((15:ℕ)):ℝ) : ℝ) : ℂ) (lamB 15) := by
  have e : Real.log (((15:ℕ)):ℝ) = (Real.log 3) + Real.log 5 := by
    rw [show (((15:ℕ)):ℝ) = (3:ℝ) * (5:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp3_mem) lp5_mem

noncomputable def lamB_mem_16 : CB.mem ((Real.log (((16:ℕ)):ℝ) : ℝ) : ℂ) (lamB 16) := by
  have e : Real.log (((16:ℕ)):ℝ) = (((Real.log 2) + Real.log 2) + Real.log 2) + Real.log 2 := by
    rw [show (((16:ℕ)):ℝ) = (2:ℝ) * (2:ℝ) * (2:ℝ) * (2:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (CB.add_sound (CB.add_sound (lp2_mem) lp2_mem) lp2_mem) lp2_mem

noncomputable def lamB_mem_17 : CB.mem ((Real.log (((17:ℕ)):ℝ) : ℝ) : ℂ) (lamB 17) := by
  have e : Real.log (((17:ℕ)):ℝ) = Real.log 17 := by
    rw [show (((17:ℕ)):ℝ) = (17:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp17_mem

noncomputable def lamB_mem_18 : CB.mem ((Real.log (((18:ℕ)):ℝ) : ℝ) : ℂ) (lamB 18) := by
  have e : Real.log (((18:ℕ)):ℝ) = ((Real.log 2) + Real.log 3) + Real.log 3 := by
    rw [show (((18:ℕ)):ℝ) = (2:ℝ) * (3:ℝ) * (3:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (CB.add_sound (lp2_mem) lp3_mem) lp3_mem

noncomputable def lamB_mem_19 : CB.mem ((Real.log (((19:ℕ)):ℝ) : ℝ) : ℂ) (lamB 19) := by
  have e : Real.log (((19:ℕ)):ℝ) = Real.log 19 := by
    rw [show (((19:ℕ)):ℝ) = (19:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp19_mem

noncomputable def lamB_mem_20 : CB.mem ((Real.log (((20:ℕ)):ℝ) : ℝ) : ℂ) (lamB 20) := by
  have e : Real.log (((20:ℕ)):ℝ) = ((Real.log 2) + Real.log 2) + Real.log 5 := by
    rw [show (((20:ℕ)):ℝ) = (2:ℝ) * (2:ℝ) * (5:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (CB.add_sound (lp2_mem) lp2_mem) lp5_mem

noncomputable def lamB_mem_21 : CB.mem ((Real.log (((21:ℕ)):ℝ) : ℝ) : ℂ) (lamB 21) := by
  have e : Real.log (((21:ℕ)):ℝ) = (Real.log 3) + Real.log 7 := by
    rw [show (((21:ℕ)):ℝ) = (3:ℝ) * (7:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp3_mem) lp7_mem

noncomputable def lamB_mem_22 : CB.mem ((Real.log (((22:ℕ)):ℝ) : ℝ) : ℂ) (lamB 22) := by
  have e : Real.log (((22:ℕ)):ℝ) = (Real.log 2) + Real.log 11 := by
    rw [show (((22:ℕ)):ℝ) = (2:ℝ) * (11:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp2_mem) lp11_mem

noncomputable def lamB_mem_23 : CB.mem ((Real.log (((23:ℕ)):ℝ) : ℝ) : ℂ) (lamB 23) := by
  have e : Real.log (((23:ℕ)):ℝ) = Real.log 23 := by
    rw [show (((23:ℕ)):ℝ) = (23:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp23_mem

noncomputable def lamB_mem_24 : CB.mem ((Real.log (((24:ℕ)):ℝ) : ℝ) : ℂ) (lamB 24) := by
  have e : Real.log (((24:ℕ)):ℝ) = (((Real.log 2) + Real.log 2) + Real.log 2) + Real.log 3 := by
    rw [show (((24:ℕ)):ℝ) = (2:ℝ) * (2:ℝ) * (2:ℝ) * (3:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (CB.add_sound (CB.add_sound (lp2_mem) lp2_mem) lp2_mem) lp3_mem

noncomputable def lamB_mem_25 : CB.mem ((Real.log (((25:ℕ)):ℝ) : ℝ) : ℂ) (lamB 25) := by
  have e : Real.log (((25:ℕ)):ℝ) = (Real.log 5) + Real.log 5 := by
    rw [show (((25:ℕ)):ℝ) = (5:ℝ) * (5:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp5_mem) lp5_mem

noncomputable def lamB_mem_26 : CB.mem ((Real.log (((26:ℕ)):ℝ) : ℝ) : ℂ) (lamB 26) := by
  have e : Real.log (((26:ℕ)):ℝ) = (Real.log 2) + Real.log 13 := by
    rw [show (((26:ℕ)):ℝ) = (2:ℝ) * (13:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (lp2_mem) lp13_mem

noncomputable def lamB_mem_27 : CB.mem ((Real.log (((27:ℕ)):ℝ) : ℝ) : ℂ) (lamB 27) := by
  have e : Real.log (((27:ℕ)):ℝ) = ((Real.log 3) + Real.log 3) + Real.log 3 := by
    rw [show (((27:ℕ)):ℝ) = (3:ℝ) * (3:ℝ) * (3:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (CB.add_sound (lp3_mem) lp3_mem) lp3_mem

noncomputable def lamB_mem_28 : CB.mem ((Real.log (((28:ℕ)):ℝ) : ℝ) : ℂ) (lamB 28) := by
  have e : Real.log (((28:ℕ)):ℝ) = ((Real.log 2) + Real.log 2) + Real.log 7 := by
    rw [show (((28:ℕ)):ℝ) = (2:ℝ) * (2:ℝ) * (7:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (CB.add_sound (lp2_mem) lp2_mem) lp7_mem

noncomputable def lamB_mem_29 : CB.mem ((Real.log (((29:ℕ)):ℝ) : ℝ) : ℂ) (lamB 29) := by
  have e : Real.log (((29:ℕ)):ℝ) = Real.log 29 := by
    rw [show (((29:ℕ)):ℝ) = (29:ℝ) by norm_num]
  rw [e]; push_cast; simp only [lamB]; exact lp29_mem

noncomputable def lamB_mem_30 : CB.mem ((Real.log (((30:ℕ)):ℝ) : ℝ) : ℂ) (lamB 30) := by
  have e : Real.log (((30:ℕ)):ℝ) = ((Real.log 2) + Real.log 3) + Real.log 5 := by
    rw [show (((30:ℕ)):ℝ) = (2:ℝ) * (3:ℝ) * (5:ℝ) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [e]; push_cast; simp only [lamB]; exact CB.add_sound (CB.add_sound (lp2_mem) lp3_mem) lp5_mem

noncomputable def lamB_mem (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 30) : CB.mem ((Real.log (n:ℝ) : ℝ) : ℂ) (lamB n) := by
  interval_cases n
  · exact lamB_mem_1
  · exact lamB_mem_2
  · exact lamB_mem_3
  · exact lamB_mem_4
  · exact lamB_mem_5
  · exact lamB_mem_6
  · exact lamB_mem_7
  · exact lamB_mem_8
  · exact lamB_mem_9
  · exact lamB_mem_10
  · exact lamB_mem_11
  · exact lamB_mem_12
  · exact lamB_mem_13
  · exact lamB_mem_14
  · exact lamB_mem_15
  · exact lamB_mem_16
  · exact lamB_mem_17
  · exact lamB_mem_18
  · exact lamB_mem_19
  · exact lamB_mem_20
  · exact lamB_mem_21
  · exact lamB_mem_22
  · exact lamB_mem_23
  · exact lamB_mem_24
  · exact lamB_mem_25
  · exact lamB_mem_26
  · exact lamB_mem_27
  · exact lamB_mem_28
  · exact lamB_mem_29
  · exact lamB_mem_30

noncomputable def uu_mul (a b : ℕ) (s : ℂ) : uu (a * b) s = uu a s * uu b s := by
  unfold uu; push_cast; exact Complex.natCast_mul_natCast_cpow a b (-s)

noncomputable def uu_one (s : ℂ) : uu 1 s = 1 := by unfold uu; simp

noncomputable def uu_exp (n : ℕ) (hn : 1 ≤ n) (s : ℂ) : uu n s = Complex.exp (-(s * ((Real.log n : ℝ) : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold uu
  rw [Complex.cpow_def_of_ne_zero hn0]
  rw [show ((Real.log n : ℝ) : ℂ) = Complex.log (n : ℂ) by
    rw [Complex.ofReal_log (Nat.cast_nonneg n)]; simp]
  congr 1; ring

noncomputable def expP_mem (c : CB) (s : ℂ) (hs : CB.mem s c) (p : ℕ) (hp : 1 ≤ p) (lp : CB)
    (hl : CB.mem ((Real.log p : ℝ) : ℂ) lp) : CB.mem (uu p s) (expP c lp) := by
  rw [uu_exp p hp]
  exact CB.expBig_sound 7 (CB.neg_sound (CB.mul_sound hs hl))

noncomputable def lpm (p : ℕ) (lp : CB) (h : CB.mem ((Real.log ((p:ℕ):ℝ) : ℝ) : ℂ) lp) : CB.mem ((Real.log (p:ℝ) : ℝ) : ℂ) lp := h

noncomputable def uAtC_mem_1 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 1 s) (uAtC c 1) := by
  rw [uu_one]; exact CB.one_mem

noncomputable def uAtC_mem_2 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 2 s) (uAtC c 2) := by
  simp only [uAtC]
  exact expP_mem c s hs 2 (by norm_num) lp2 lp2_mem

noncomputable def uAtC_mem_3 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 3 s) (uAtC c 3) := by
  simp only [uAtC]
  exact expP_mem c s hs 3 (by norm_num) lp3 lp3_mem

noncomputable def uAtC_mem_4 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 4 s) (uAtC c 4) := by
  have e : uu 4 s = (uu 2 s) * uu 2 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)

noncomputable def uAtC_mem_5 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 5 s) (uAtC c 5) := by
  simp only [uAtC]
  exact expP_mem c s hs 5 (by norm_num) lp5 lp5_mem

noncomputable def uAtC_mem_6 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 6 s) (uAtC c 6) := by
  have e : uu 6 s = (uu 2 s) * uu 3 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem)

noncomputable def uAtC_mem_7 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 7 s) (uAtC c 7) := by
  simp only [uAtC]
  exact expP_mem c s hs 7 (by norm_num) lp7 lp7_mem

noncomputable def uAtC_mem_8 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 8 s) (uAtC c 8) := by
  have e : uu 8 s = ((uu 2 s) * uu 2 s) * uu 2 s := by
    rw [← uu_mul, ← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)

noncomputable def uAtC_mem_9 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 9 s) (uAtC c 9) := by
  have e : uu 9 s = (uu 3 s) * uu 3 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem) (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem)

noncomputable def uAtC_mem_10 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 10 s) (uAtC c 10) := by
  have e : uu 10 s = (uu 2 s) * uu 5 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 5 (by norm_num) lp5 lp5_mem)

noncomputable def uAtC_mem_11 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 11 s) (uAtC c 11) := by
  simp only [uAtC]
  exact expP_mem c s hs 11 (by norm_num) lp11 lp11_mem

noncomputable def uAtC_mem_12 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 12 s) (uAtC c 12) := by
  have e : uu 12 s = ((uu 2 s) * uu 2 s) * uu 3 s := by
    rw [← uu_mul, ← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)) (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem)

noncomputable def uAtC_mem_13 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 13 s) (uAtC c 13) := by
  simp only [uAtC]
  exact expP_mem c s hs 13 (by norm_num) lp13 lp13_mem

noncomputable def uAtC_mem_14 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 14 s) (uAtC c 14) := by
  have e : uu 14 s = (uu 2 s) * uu 7 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 7 (by norm_num) lp7 lp7_mem)

noncomputable def uAtC_mem_15 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 15 s) (uAtC c 15) := by
  have e : uu 15 s = (uu 3 s) * uu 5 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem) (expP_mem c s hs 5 (by norm_num) lp5 lp5_mem)

noncomputable def uAtC_mem_16 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 16 s) (uAtC c 16) := by
  have e : uu 16 s = (((uu 2 s) * uu 2 s) * uu 2 s) * uu 2 s := by
    rw [← uu_mul, ← uu_mul, ← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (CB.mul_sound (CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)

noncomputable def uAtC_mem_17 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 17 s) (uAtC c 17) := by
  simp only [uAtC]
  exact expP_mem c s hs 17 (by norm_num) lp17 lp17_mem

noncomputable def uAtC_mem_18 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 18 s) (uAtC c 18) := by
  have e : uu 18 s = ((uu 2 s) * uu 3 s) * uu 3 s := by
    rw [← uu_mul, ← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem)) (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem)

noncomputable def uAtC_mem_19 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 19 s) (uAtC c 19) := by
  simp only [uAtC]
  exact expP_mem c s hs 19 (by norm_num) lp19 lp19_mem

noncomputable def uAtC_mem_20 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 20 s) (uAtC c 20) := by
  have e : uu 20 s = ((uu 2 s) * uu 2 s) * uu 5 s := by
    rw [← uu_mul, ← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)) (expP_mem c s hs 5 (by norm_num) lp5 lp5_mem)

noncomputable def uAtC_mem_21 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 21 s) (uAtC c 21) := by
  have e : uu 21 s = (uu 3 s) * uu 7 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem) (expP_mem c s hs 7 (by norm_num) lp7 lp7_mem)

noncomputable def uAtC_mem_22 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 22 s) (uAtC c 22) := by
  have e : uu 22 s = (uu 2 s) * uu 11 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 11 (by norm_num) lp11 lp11_mem)

noncomputable def uAtC_mem_23 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 23 s) (uAtC c 23) := by
  simp only [uAtC]
  exact expP_mem c s hs 23 (by norm_num) lp23 lp23_mem

noncomputable def uAtC_mem_24 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 24 s) (uAtC c 24) := by
  have e : uu 24 s = (((uu 2 s) * uu 2 s) * uu 2 s) * uu 3 s := by
    rw [← uu_mul, ← uu_mul, ← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (CB.mul_sound (CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)) (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem)

noncomputable def uAtC_mem_25 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 25 s) (uAtC c 25) := by
  have e : uu 25 s = (uu 5 s) * uu 5 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 5 (by norm_num) lp5 lp5_mem) (expP_mem c s hs 5 (by norm_num) lp5 lp5_mem)

noncomputable def uAtC_mem_26 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 26 s) (uAtC c 26) := by
  have e : uu 26 s = (uu 2 s) * uu 13 s := by
    rw [← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 13 (by norm_num) lp13 lp13_mem)

noncomputable def uAtC_mem_27 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 27 s) (uAtC c 27) := by
  have e : uu 27 s = ((uu 3 s) * uu 3 s) * uu 3 s := by
    rw [← uu_mul, ← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (CB.mul_sound (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem) (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem)) (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem)

noncomputable def uAtC_mem_28 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 28 s) (uAtC c 28) := by
  have e : uu 28 s = ((uu 2 s) * uu 2 s) * uu 7 s := by
    rw [← uu_mul, ← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem)) (expP_mem c s hs 7 (by norm_num) lp7 lp7_mem)

noncomputable def uAtC_mem_29 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 29 s) (uAtC c 29) := by
  simp only [uAtC]
  exact expP_mem c s hs 29 (by norm_num) lp29 lp29_mem

noncomputable def uAtC_mem_30 (c : CB) (s : ℂ) (hs : CB.mem s c) : CB.mem (uu 30 s) (uAtC c 30) := by
  have e : uu 30 s = ((uu 2 s) * uu 3 s) * uu 5 s := by
    rw [← uu_mul, ← uu_mul]
  rw [e]
  simp only [uAtC]
  exact CB.mul_sound (CB.mul_sound (expP_mem c s hs 2 (by norm_num) lp2 lp2_mem) (expP_mem c s hs 3 (by norm_num) lp3 lp3_mem)) (expP_mem c s hs 5 (by norm_num) lp5 lp5_mem)

noncomputable def USound (U : ℕ → CB) (s : ℂ) : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 30 → CB.mem (uu n s) (U n)

noncomputable def uAtC_sound (c : CB) (s : ℂ) (hs : CB.mem s c) : USound (uAtC c) s := by
  intro n h1 h2
  interval_cases n
  · exact uAtC_mem_1 c s hs
  · exact uAtC_mem_2 c s hs
  · exact uAtC_mem_3 c s hs
  · exact uAtC_mem_4 c s hs
  · exact uAtC_mem_5 c s hs
  · exact uAtC_mem_6 c s hs
  · exact uAtC_mem_7 c s hs
  · exact uAtC_mem_8 c s hs
  · exact uAtC_mem_9 c s hs
  · exact uAtC_mem_10 c s hs
  · exact uAtC_mem_11 c s hs
  · exact uAtC_mem_12 c s hs
  · exact uAtC_mem_13 c s hs
  · exact uAtC_mem_14 c s hs
  · exact uAtC_mem_15 c s hs
  · exact uAtC_mem_16 c s hs
  · exact uAtC_mem_17 c s hs
  · exact uAtC_mem_18 c s hs
  · exact uAtC_mem_19 c s hs
  · exact uAtC_mem_20 c s hs
  · exact uAtC_mem_21 c s hs
  · exact uAtC_mem_22 c s hs
  · exact uAtC_mem_23 c s hs
  · exact uAtC_mem_24 c s hs
  · exact uAtC_mem_25 c s hs
  · exact uAtC_mem_26 c s hs
  · exact uAtC_mem_27 c s hs
  · exact uAtC_mem_28 c s hs
  · exact uAtC_mem_29 c s hs
  · exact uAtC_mem_30 c s hs

noncomputable def allUpTo_spec (f : ℕ → Bool) : ∀ k, allUpTo f k = true → ∀ n, 1 ≤ n → n ≤ k → f n = true := by
  intro k
  induction k with
  | zero => intro _ n h1 h2; omega
  | succ k ih =>
    intro h n h1 h2
    simp only [allUpTo, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (k + 1) with h3 | h3
    · exact ih h.2 n h1 (by omega)
    · have : n = k + 1 := by omega
      subst this; exact h.1

noncomputable def cplx (cx cy : ℤ) : ℂ := ⟨(cx : ℝ) / 4096, (cy : ℝ) / 4096⟩

noncomputable def facB_mem (dx dy : ℤ) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 30) :
    CB.mem (uu n (cplx dx dy)) (facB dx dy n) := by
  rw [uu_exp n h1]
  exact CB.expT_sound (CB.neg_sound (CB.mul_sound (CB.mem_exact dx dy) (lamB_mem n h1 h2)))

noncomputable def facF_mem (l d : ℕ) (hc : checkFac l d = true) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 30) :
    CB.mem (uu n (cplx (dirX d * 2 ^ (7 - l)) (dirY d * 2 ^ (7 - l)))) (facF l d n) := by
  have := allUpTo_spec _ 30 hc n h1 h2
  simp only [decide_eq_true_eq] at this
  rw [this]; exact facB_mem _ _ n h1 h2

noncomputable def stepU_sound {U F : ℕ → CB} {s t : ℂ} (hU : USound U s)
    (hF : ∀ n, 1 ≤ n → n ≤ 30 → CB.mem (uu n t) (F n)) : USound (stepU U F) (s + t) := by
  intro n h1 h2
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : uu n (s + t) = uu n s * uu n t := by
    unfold uu; rw [neg_add, Complex.cpow_add _ _ hn0]
  rw [this]; exact CB.mul_sound (hU n h1 h2) (hF n h1 h2)

noncomputable def cplx_add (a b c d : ℤ) : cplx a b + cplx c d = cplx (a + c) (b + d) := by
  apply Complex.ext <;> simp [cplx] <;> ring

noncomputable def sumB_mem (f : ℕ → ℂ) (F : ℕ → CB) : ∀ k, (∀ n, 1 ≤ n → n ≤ k → CB.mem (f n) (F n)) →
    CB.mem (∑ n ∈ Finset.Ico (1 : ℕ) (k + 1), f n) (sumB F k) := by
  intro k
  induction k with
  | zero => intro _; simpa [sumB] using CB.mem_zero
  | succ k ih =>
    intro h
    rw [Finset.sum_Ico_succ_top (by omega)]
    exact CB.add_sound (ih fun n h1 h2 => h n h1 (by omega)) (h (k + 1) (by omega) le_rfl)

noncomputable def CB.norm_le_up {w : ℂ} {b : CB} (h : CB.mem w b) : ‖w‖ ≤ (b.up : ℝ) / SS := by
  have := CB.norm_le_of_mem h; simpa [CB.up] using this

noncomputable def log_sq_le (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 30) : (Real.log n) ^ 2 ≤ ((lamB n).up / (SS:ℝ)) ^ 2 := by
  have := CB.norm_le_up (lamB_mem n h1 h2)
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  have h0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1)
  rw [abs_of_nonneg h0] at this
  gcongr

noncomputable def sumK_bound (U : ℕ → CB) (s : ℂ) (hU : USound U s) : ∀ k, k ≤ 30 →
    (∑ n ∈ Finset.Ico (1 : ℕ) (k + 1), ‖uu n s‖ * (Real.log n) ^ 2) ≤ (sumK U k : ℝ) / SS := by
  have hS := SS_pos
  intro k
  induction k with
  | zero => intro _; simp [sumK]
  | succ k ih =>
    intro hk
    rw [Finset.sum_Ico_succ_top (by omega)]
    have e1 := ih (by omega)
    have u1 := CB.norm_le_up (hU (k + 1) (by omega) hk)
    have l1 := log_sq_le (k + 1) (by omega) hk
    have t1 : ‖uu (k + 1) s‖ * (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2
        ≤ ((U (k + 1)).up / (SS:ℝ)) * ((lamB (k + 1)).up / (SS:ℝ)) ^ 2 := by
      gcongr
    have t2 : ((U (k + 1)).up / (SS:ℝ)) * ((lamB (k + 1)).up / (SS:ℝ)) ^ 2
        ≤ ((((U (k + 1)).up * (lamB (k + 1)).up ^ 2) / SS ^ 2 : ℕ) + 1 : ℝ) / SS := by
      have nd := nat_div_up ((U (k + 1)).up * (lamB (k + 1)).up ^ 2) (SS ^ 2) (by unfold SS; norm_num)
      calc _ = (((U (k + 1)).up * (lamB (k + 1)).up ^ 2 : ℕ) : ℝ) / ((SS ^ 2 : ℕ) : ℝ) / SS := by
            push_cast; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right nd hS.le
    calc _ ≤ (sumK U k : ℝ) / SS + ((((U (k + 1)).up * (lamB (k + 1)).up ^ 2) / SS ^ 2 : ℕ) + 1 : ℝ) / SS := by
          push_cast at t1 ⊢; linarith
      _ = (sumK U (k + 1) : ℝ) / SS := by simp only [sumK]; push_cast; ring

noncomputable def CB.mem_round2 (z : ℂ) (x y : ℤ) (hx : 0 ≤ z.re - x / (SS:ℝ) ∧ z.re - x / (SS:ℝ) < 1 / SS)
    (hy : 0 ≤ z.im - y / (SS:ℝ) ∧ z.im - y / (SS:ℝ) < 1 / SS) : CB.mem z ⟨x, y, 2⟩ := by
  unfold CB.mem CB.c
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]
  have : ((2 : ℕ) : ℝ) / SS = 1 / SS + 1 / SS := by push_cast; ring
  rw [this]; linarith [hx.2, hy.2]

noncomputable def div_round (num : ℤ) (D : ℤ) (hD : 0 < D) (v : ℝ) (hv : v = (num : ℝ) / D / SS) :
    0 ≤ v - ((num / D : ℤ) : ℝ) / SS ∧ v - ((num / D : ℤ) : ℝ) / SS < 1 / SS := by
  have hS := SS_pos
  have := int_div_err num D hD
  rw [hv, ← sub_div]
  constructor
  · exact div_nonneg this.1 hS.le
  · exact (div_lt_div_iff_of_pos_right hS).2 this.2

noncomputable def aNB_mem (cx cy : ℤ) (hcy : 0 < cy) : CB.mem (aNt (cplx cx cy)) (aNB cx cy) := by
  have hS := SS_pos
  have hSv : (SS : ℝ) = 2 ^ 64 := by unfold SS; norm_num
  set dx := cx - 4096 with hdx
  set D := dx * dx + cy * cy with hDdef
  have hD : 0 < D := by rw [hDdef]; nlinarith [mul_self_nonneg dx, mul_pos hcy hcy]
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hc1 : cplx cx cy - 1 = ⟨(dx : ℝ) / 4096, (cy : ℝ) / 4096⟩ := by
    apply Complex.ext <;> simp [cplx, hdx] <;> ring
  have hne : cplx cx cy - 1 ≠ 0 := by
    rw [hc1]; intro h; have := congrArg Complex.im h; simp at this; omega
  have e2 : (30 : ℂ) / (cplx cx cy - 1) = ⟨30 * 4096 * dx / D, -30 * 4096 * cy / D⟩ := by
    rw [div_eq_iff hne, hc1]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]; push_cast
      have : (D : ℝ) = (dx:ℝ) * dx + (cy:ℝ) * cy := by rw [hDdef]; push_cast; ring
      rw [this]; field_simp; ring
    · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; push_cast
      have : (D : ℝ) = (dx:ℝ) * dx + (cy:ℝ) * cy := by rw [hDdef]; push_cast; ring
      rw [this]; field_simp; ring
  have m1 : CB.mem (1 / 2 : ℂ) ⟨(SS : ℤ) / 2, 0, 0⟩ := by
    unfold CB.mem CB.c
    have : ((SS : ℤ) / 2 : ℤ) = 9223372036854775808 := by unfold SS; norm_num
    rw [this]
    have : (⟨((9223372036854775808 : ℤ) : ℝ) / SS, ((0 : ℤ) : ℝ) / SS⟩ : ℂ) = 1 / 2 := by
      apply Complex.ext <;> simp [hSv] <;> norm_num
    rw [this]; simp
  have m2 : CB.mem ((30 : ℂ) / (cplx cx cy - 1)) ⟨(30 * dx * 4096 * SS) / D, (-30 * cy * 4096 * SS) / D, 2⟩ := by
    rw [e2]
    apply CB.mem_round2
    · apply div_round _ _ hD; push_cast; field_simp
    · apply div_round _ _ hD; push_cast; field_simp
  have m3 : CB.mem (cplx cx cy / 360) ⟨(cx * 2 ^ 52) / 360, (cy * 2 ^ 52) / 360, 2⟩ := by
    apply CB.mem_round2
    · apply div_round _ _ (by norm_num); simp [cplx]; rw [hSv]; push_cast; field_simp; ring
    · apply div_round _ _ (by norm_num); simp [cplx]; rw [hSv]; push_cast; field_simp; ring
  unfold aNt aNB
  exact CB.add_sound (CB.add_sound m1 m2) m3

noncomputable def log30_le : Real.log 30 ≤ 3402 / 1000 := by
  have h2 := log2_b; have h3 := log3_b; have h5 := log5_b
  have e : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold SS at h2 h3 h5
  rw [abs_le] at h2 h3 h5
  rw [e]; norm_num at h2 h3 h5 ⊢; linarith [h2.2, h3.2, h5.2]

noncomputable def exp_small : Real.exp (3402 / 1000 * (3 / 32)) ≤ 3 / 2 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 3402 / 1000 * (3 / 32)) (by norm_num) (by norm_num)
  refine this.le.trans ?_; norm_num

noncomputable def kappa_bound (U : ℕ → CB) (c h : ℂ) (hU : USound U c) (hh : ‖h‖ ≤ 3 / 32)
    (hc : 97 / 8 ≤ c.im) (hch : 97 / 8 ≤ (c + h).im) :
    ‖uu 30 (c + h)‖ * (30 / (‖c + h - 1‖ * ‖c - 1‖) + 1 / 360) ≤ (kapOf U : ℝ) / SS := by
  have hS := SS_pos
  have e := uu_add 30 (by norm_num) c h
  have u1 := CB.norm_le_up (hU 30 (by norm_num) le_rfl)
  have hexp : ‖Complex.exp (-(((Real.log ((30:ℕ):ℝ) : ℝ) : ℂ) * h))‖ ≤ 3 / 2 := by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    refine le_trans ?_ exp_small
    apply Real.exp_le_exp.2
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have := log30_le
    push_cast
    exact mul_le_mul this hh (norm_nonneg _) (by norm_num)
  have n1 : 97 / 8 ≤ ‖c - 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, Complex.one_im, sub_zero]; exact hc.trans (le_abs_self _)
  have n2 : 97 / 8 ≤ ‖c + h - 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, Complex.one_im, sub_zero]; exact hch.trans (le_abs_self _)
  have q : 30 / (‖c + h - 1‖ * ‖c - 1‖) + 1 / 360 ≤ 30 / (97 / 8 * (97 / 8)) + 1 / 360 := by
    gcongr
  rw [e, norm_mul]
  have hk : (((U 30).up / 3 : ℕ) : ℝ) + 1 ≥ ((U 30).up : ℝ) / 3 := by
    have := nat_div_up (U 30).up 3 (by norm_num); push_cast at this ⊢; linarith
  calc ‖uu 30 c‖ * ‖Complex.exp (-(((Real.log ((30:ℕ):ℝ) : ℝ) : ℂ) * h))‖ * (30 / (‖c + h - 1‖ * ‖c - 1‖) + 1 / 360)
      ≤ ((U 30).up / (SS:ℝ)) * (3 / 2) * (30 / (97 / 8 * (97 / 8)) + 1 / 360) := by gcongr
    _ ≤ ((U 30).up / (SS:ℝ)) / 3 := by
        have : (0:ℝ) ≤ (U 30).up / (SS:ℝ) := by positivity
        nlinarith
    _ ≤ (kapOf U : ℝ) / SS := by
        unfold kapOf; push_cast
        rw [div_div, mul_comm, ← div_div]
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast at hk; linarith

noncomputable def norm_add_k_le (w : ℂ) (k : ℝ) (hk0 : 0 ≤ k) (hk : k ≤ 3) (h1 : 0 ≤ w.re) (h2 : w.re ≤ 1)
    (h3 : 0 ≤ w.im) (h4 : w.im ≤ 127 / 8) : ‖w + k‖ ≤ 33 / 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 33 / 2), Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  nlinarith

noncomputable def rpow29 (σ : ℝ) (h : 1 / 2 ≤ σ) : (29 : ℝ) ^ (-(σ + 3)) ≤ 1 / (24389 * (5385 / 1000)) := by
  have h1 : (29 : ℝ) ^ (-(σ + 3)) ≤ (29 : ℝ) ^ (-(7 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine h1.trans (le_of_eq_of_le rfl ?_)
  rw [Real.rpow_neg (by norm_num), show (7 / 2 : ℝ) = 3 + 1 / 2 by norm_num,
    Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow]
  · rw [show ((29:ℝ) ^ (3:ℝ)) = 24389 by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num]
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have : (5385 / 1000 : ℝ) ≤ Real.sqrt 29 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    norm_num at this ⊢
    nlinarith

noncomputable def em_bound_R (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 1) (h3 : 97 / 8 ≤ w.im) (h4 : w.im ≤ 127 / 8) :
    ‖riemannZeta w - EMmain 30 w‖ ≤ (BRc : ℝ) / SS := by
  have hem := zeta_EM 30 (by norm_num) w (by linarith) (by linarith)
  refine hem.trans ?_
  have b0 := norm_add_k_le w 0 le_rfl (by norm_num) (by linarith) h2 (by linarith) h4
  have b1 := norm_add_k_le w 1 (by norm_num) (by norm_num) (by linarith) h2 (by linarith) h4
  have b2 := norm_add_k_le w 2 (by norm_num) (by norm_num) (by linarith) h2 (by linarith) h4
  have b3 := norm_add_k_le w 3 (by norm_num) (by norm_num) (by linarith) h2 (by linarith) h4
  push_cast at b0 b1 b2 b3
  simp only [add_zero] at b0
  have hp : ‖w * (w + 1) * (w + 2) * (w + 3)‖ ≤ (33 / 2) ^ 4 := by
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ (33 / 2 : ℝ) * (33 / 2) * (33 / 2) * (33 / 2) := by gcongr
      _ = _ := by ring
  have hr := rpow29 w.re h1
  have hq : 1 / (w.re + 3) ≤ 2 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have e29 : ((30 : ℕ) : ℝ) - 1 = 29 := by norm_num
  rw [e29]
  have hpos : (0:ℝ) ≤ (29 : ℝ) ^ (-(w.re + 3)) := by positivity
  calc ‖w * (w + 1) * (w + 2) * (w + 3)‖ / 384 * ((29 : ℝ) ^ (-(w.re + 3)) / (w.re + 3))
      = ‖w * (w + 1) * (w + 2) * (w + 3)‖ / 384 * ((29 : ℝ) ^ (-(w.re + 3)) * (1 / (w.re + 3))) := by ring
    _ ≤ (33 / 2) ^ 4 / 384 * ((1 / (24389 * (5385 / 1000))) * (2 / 7)) := by gcongr
    _ ≤ (BRc : ℝ) / SS := by unfold BRc SS; norm_num

noncomputable def ci_eq (B K k R d S : ℝ) (hS : S ≠ 0) (hd : d ≠ 0) :
    B / S * (3 / d) + K / S * (9 / d ^ 2) + k / S * (3 / d) + R / S = (B * 3 * d + K * 9 + k * 3 * d + R * d * d) / (S * d ^ 2) := by
  field_simp

noncomputable def ci_core (P r X S d : ℝ) (hS : 0 < S) (hd : 0 < d) (hP : 0 ≤ P) (hX : 0 ≤ X)
    (h : (P + r * d ^ 2) ^ 2 < X * d ^ 4) (hr : 0 ≤ r) :
    P / (S * d ^ 2) < Real.sqrt X / S - r / S := by
  have hsq : Real.sqrt X * d ^ 2 = Real.sqrt (X * d ^ 4) := by
    rw [Real.sqrt_mul hX, show d ^ 4 = (d ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h1 : P + r * d ^ 2 < Real.sqrt X * d ^ 2 := by
    rw [hsq]; exact Real.lt_sqrt_of_sq_lt h
  have e : Real.sqrt X / S - r / S = (Real.sqrt X * d ^ 2 - r * d ^ 2) / (S * d ^ 2) := by
    field_simp
  rw [e]
  exact div_lt_div_of_pos_right (by linarith only [h1]) (by positivity)

noncomputable def checkIneq_sound (A B : CB) (K kap BR d2 : ℕ) (hd : 0 < d2)
    (h : checkIneq A B K kap BR d2 = true) (a : ℂ) (ha : CB.mem a A) :
    (B.up / (SS:ℝ)) * (3 / d2) + (K / (SS:ℝ)) * (9 / (d2:ℝ) ^ 2) + (kap / (SS:ℝ)) * (3 / d2) + BR / (SS:ℝ)
      < ‖a‖ := by
  have hS := SS_pos
  have hdR : (0:ℝ) < d2 := by exact_mod_cast hd
  unfold checkIneq at h
  simp only [decide_eq_true_eq] at h
  set rhs : ℕ := B.up * 3 * d2 + K * 9 + kap * 3 * d2 + BR * d2 * d2 with hrhs
  have hR : (((rhs : ℝ) + (A.r : ℝ) * (d2 : ℝ) ^ 2)) ^ 2 < ((A.x : ℝ) ^ 2 + (A.y : ℝ) ^ 2) * (d2 : ℝ) ^ 4 := by
    have := (Int.cast_lt (R := ℝ)).2 h
    push_cast at this
    have e : ((rhs : ℝ) + (A.r : ℝ) * (d2 : ℝ) ^ 2) = (rhs : ℝ) + (A.r : ℝ) * d2 * d2 := by ring
    rw [e]; exact this
  have hc : ‖A.c‖ = Real.sqrt ((A.x : ℝ) ^ 2 + (A.y : ℝ) ^ 2) / SS := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [CB.c]
    rw [show (A.x : ℝ) / SS * ((A.x : ℝ) / SS) + (A.y : ℝ) / SS * ((A.y : ℝ) / SS) =
      ((A.x : ℝ) ^ 2 + (A.y : ℝ) ^ 2) / (SS:ℝ) ^ 2 by ring, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hS.le]
  have hda : ‖A.c‖ - A.r / (SS:ℝ) ≤ ‖a‖ := by
    have m := ha; unfold CB.mem at m
    have := norm_sub_norm_le A.c a
    rw [norm_sub_rev] at m
    linarith only [this, m]
  have key := ci_core (rhs : ℝ) (A.r : ℝ) _ _ _ hS hdR (by positivity) (by positivity) hR (by positivity)
  rw [← hc] at key
  have e2 := ci_eq (B.up : ℝ) (K : ℝ) (kap : ℝ) (BR : ℝ) (d2 : ℝ) (SS : ℝ) hS.ne' hdR.ne'
  have e3 : ((B.up : ℝ) * 3 * d2 + K * 9 + kap * 3 * d2 + BR * d2 * d2) = (rhs : ℝ) := by
    rw [hrhs]; push_cast; ring
  rw [e2, e3]
  linarith only [key, hda]

noncomputable def A_mem (c : ℂ) (a : CB) (ha : CB.mem (aNt c) a) (U : ℕ → CB) (hU : USound U c) :
    CB.mem (At c) (Aof a U) := by
  unfold At Aof
  exact CB.add_sound (sumB_mem _ U 29 fun n h1 h2 => hU n h1 (by omega))
    (CB.mul_sound ha (hU 30 (by norm_num) le_rfl))

noncomputable def B_mem (c : ℂ) (a : CB) (ha : CB.mem (aNt c) a) (U : ℕ → CB) (hU : USound U c) :
    CB.mem (Bt c) (Bof a U) := by
  unfold Bt Bof
  apply CB.neg_sound
  refine CB.add_sound (sumB_mem _ _ 29 fun n h1 h2 => ?_) ?_
  · exact CB.mul_sound (lamB_mem n h1 (by omega)) (hU n h1 (by omega))
  · have := lamB_mem 30 (by norm_num) le_rfl
    push_cast at this
    exact CB.mul_sound this (CB.mul_sound ha (hU 30 (by norm_num) le_rfl))

noncomputable def K_le (c : ℂ) (a : CB) (ha : CB.mem (aNt c) a) (U : ℕ → CB) (hU : USound U c) :
    Kt c ≤ (Kof a U : ℝ) / SS := by
  have hS := SS_pos
  have s1 := sumK_bound U _ hU 29 (by norm_num)
  have a1 := CB.norm_le_up ha
  have u1 := CB.norm_le_up (hU 30 (by norm_num) le_rfl)
  have l1 := log_sq_le 30 (by norm_num) le_rfl
  push_cast at l1
  set A := a.up
  set B := (U 30).up
  set L := (lamB 30).up
  have t1 : ‖aNt c‖ * ‖uu 30 c‖ * (Real.log 30) ^ 2
      ≤ (A / (SS:ℝ)) * (B / (SS:ℝ)) * (L / (SS:ℝ)) ^ 2 := by gcongr
  have nd := nat_div_up (A * B * L ^ 2) (SS ^ 3) (by unfold SS; norm_num)
  have t2 : (A / (SS:ℝ)) * (B / (SS:ℝ)) * (L / (SS:ℝ)) ^ 2 ≤ ((((A * B * L ^ 2) / SS ^ 3 : ℕ) : ℝ) + 1) / SS := by
    calc _ = ((A * B * L ^ 2 : ℕ) : ℝ) / ((SS ^ 3 : ℕ) : ℝ) / SS := by push_cast; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right nd hS.le
  unfold Kt Kof
  have e : (Finset.Ico (1:ℕ) 30) = Finset.Ico 1 (29 + 1) := rfl
  rw [e]
  push_cast
  calc _ ≤ (sumK U 29 : ℝ) / SS + ((((A * B * L ^ 2) / SS ^ 3 : ℕ) : ℝ) + 1) / SS := by
        push_cast at s1 t2 ⊢; linarith
    _ = _ := by push_cast; ring

noncomputable def cell_norm (h : ℂ) (t : ℝ) (h1 : |h.re| ≤ t) (h2 : |h.im| ≤ t) : ‖h‖ ≤ 3 / 2 * t := by
  have t0 : 0 ≤ t := (abs_nonneg _).trans h1
  rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 3 / 2 * t), Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply]
  have a := mul_le_mul h1 h1 (abs_nonneg _) t0
  have b := mul_le_mul h2 h2 (abs_nonneg _) t0
  rw [← abs_mul, abs_mul_self] at a b
  linarith only [a, b, mul_nonneg t0 t0]

noncomputable def cell_core (nA nE nB nh Kt kt Bu Ku kapu d BR : ℝ) (hd : 0 < d) (h0 : 0 ≤ nB) (hnh : 0 ≤ nh)
    (hK0 : 0 ≤ Kt) (e2 : nA ≤ nE + nB * nh + (Kt * nh ^ 2 + kt)) (hE : nE ≤ BR) (hB : nB ≤ Bu)
    (hh : nh ≤ 3 / d) (hK : Kt ≤ Ku) (hkt : kt ≤ kapu * (3 / d))
    (hci : Bu * (3 / d) + Ku * (9 / d ^ 2) + kapu * (3 / d) + BR < nA) : False := by
  have m1 : nB * nh ≤ Bu * (3 / d) := mul_le_mul hB hh hnh (h0.trans hB)
  have m2 : nh ^ 2 ≤ 9 / d ^ 2 := by
    rw [show (9:ℝ) / d ^ 2 = (3 / d) ^ 2 by ring]; exact pow_le_pow_left₀ hnh hh 2
  have m3 : Kt * nh ^ 2 ≤ Ku * (9 / d ^ 2) := mul_le_mul hK m2 (sq_nonneg _) (hK0.trans hK)
  linarith only [m1, m3, e2, hE, hkt, hci]

noncomputable def at_bound (A E B h : ℂ) (X : ℝ) (aff : ‖E - A - B * h‖ ≤ X) : ‖A‖ ≤ ‖E‖ + ‖B‖ * ‖h‖ + X := by
  have e : A = E - B * h - (E - A - B * h) := by ring
  calc ‖A‖ = ‖E - B * h - (E - A - B * h)‖ := by rw [← e]
    _ ≤ ‖E - B * h‖ + ‖E - A - B * h‖ := norm_sub_le _ _
    _ ≤ ‖E‖ + ‖B * h‖ + ‖E - A - B * h‖ := by
        have := norm_sub_le E (B * h); linarith only [this]
    _ ≤ _ := by rw [norm_mul]; linarith only [aff]

noncomputable def cell_coords (v c t lo hi : ℝ) (hw : |v - c| ≤ t) (h1 : lo ≤ c - t) (h2 : c + t ≤ hi) : lo ≤ v ∧ v ≤ hi := by
  rw [abs_le] at hw
  constructor <;> linarith only [hw.1, hw.2, h1, h2]

noncomputable def cell_geom (cx cy : ℤ) (l : ℕ) (hl : l ≤ 8)
    (hR1 : 2048 ≤ cx - 2 ^ (8 - l)) (hR2 : cx + 2 ^ (8 - l) ≤ 4096)
    (hR3 : 49664 ≤ cy - 2 ^ (8 - l)) (hR4 : cy + 2 ^ (8 - l) ≤ 65024) (w : ℂ)
    (hw1 : |w.re - cx / 4096| ≤ (2 ^ (8 - l) : ℝ) / 4096) (hw2 : |w.im - cy / 4096| ≤ (2 ^ (8 - l) : ℝ) / 4096) :
    1 / 2 ≤ w.re ∧ w.re ≤ 1 ∧ 97 / 8 ≤ w.im ∧ w.im ≤ 127 / 8 ∧ 97 / 8 ≤ (cy : ℝ) / 4096 ∧ 0 < cy ∧
      ‖w - cplx cx cy‖ ≤ 3 / ((2 ^ (5 + l) : ℕ) : ℝ) ∧ ‖w - cplx cx cy‖ ≤ 3 / 32 := by
  have hpow : ((2 ^ (8 - l) : ℤ) : ℝ) = (2 : ℝ) ^ (8 - l) := by push_cast; ring
  have hR1' : (2048 : ℝ) ≤ cx - (2:ℝ) ^ (8 - l) := by rw [← hpow]; exact_mod_cast hR1
  have hR2' : (cx : ℝ) + (2:ℝ) ^ (8 - l) ≤ 4096 := by rw [← hpow]; exact_mod_cast hR2
  have hR3' : (49664 : ℝ) ≤ cy - (2:ℝ) ^ (8 - l) := by rw [← hpow]; exact_mod_cast hR3
  have hR4' : (cy : ℝ) + (2:ℝ) ^ (8 - l) ≤ 65024 := by rw [← hpow]; exact_mod_cast hR4
  have hp0 : (0:ℝ) ≤ 2 ^ (8 - l) := by positivity
  have hp8 : (2:ℝ) ^ (8 - l) ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨a1, a2⟩ := cell_coords w.re (cx / 4096) ((2 ^ (8 - l) : ℝ) / 4096) (1 / 2) 1 hw1
    (by linarith only [hR1']) (by linarith only [hR2'])
  obtain ⟨a3, a4⟩ := cell_coords w.im (cy / 4096) ((2 ^ (8 - l) : ℝ) / 4096) (97 / 8) (127 / 8) hw2
    (by linarith only [hR3']) (by linarith only [hR4'])
  have hcy : 0 < cy := by
    have : (0:ℤ) ≤ 2 ^ (8 - l) := by positivity
    linarith only [this, hR3]
  have hre : (w - cplx cx cy).re = w.re - cx / 4096 := by rw [Complex.sub_re]; rfl
  have him : (w - cplx cx cy).im = w.im - cy / 4096 := by rw [Complex.sub_im]; rfl
  have hh := cell_norm (w - cplx cx cy) ((2 ^ (8 - l) : ℝ) / 4096) (by rw [hre]; exact hw1) (by rw [him]; exact hw2)
  have hd2 : (3:ℝ) / 2 * ((2 ^ (8 - l) : ℝ) / 4096) = 3 / ((2 ^ (5 + l) : ℕ) : ℝ) := by
    rw [eq_div_iff (by positivity)]; push_cast
    rw [show (3:ℝ) / 2 * (2 ^ (8 - l) / 4096) * 2 ^ (5 + l) = 3 / 2 * (2 ^ (8 - l) * 2 ^ (5 + l)) / 4096 by ring,
      ← pow_add, show 8 - l + (5 + l) = 13 by omega]; norm_num
  refine ⟨a1, a2, a3, a4, by linarith only [hR3', hp0], hcy, hd2 ▸ hh, ?_⟩
  linarith only [hh, hp8]

noncomputable def cellOK_sound (cx cy : ℤ) (l : ℕ) (hl : l ≤ 8) (U : ℕ → CB) (hU : USound U (cplx cx cy))
    (hR1 : 2048 ≤ cx - 2 ^ (8 - l)) (hR2 : cx + 2 ^ (8 - l) ≤ 4096)
    (hR3 : 49664 ≤ cy - 2 ^ (8 - l)) (hR4 : cy + 2 ^ (8 - l) ≤ 65024)
    (hok : cellOK cx cy l U = true) (w : ℂ)
    (hw1 : |w.re - cx / 4096| ≤ (2 ^ (8 - l) : ℝ) / 4096) (hw2 : |w.im - cy / 4096| ≤ (2 ^ (8 - l) : ℝ) / 4096) :
    riemannZeta w ≠ 0 := by
  obtain ⟨hwre1, hwre2, hwim1, hwim2, hcim1, hcy, hh, hh32⟩ := cell_geom cx cy l hl hR1 hR2 hR3 hR4 w hw1 hw2
  have hwc : w = cplx cx cy + (w - cplx cx cy) := by ring
  have hcim1' : 97 / 8 ≤ (cplx cx cy).im := hcim1
  have hc1 : cplx cx cy ≠ 1 := by
    intro e; have := congrArg Complex.im e; rw [Complex.one_im] at this; linarith only [this, hcim1']
  have hch1 : cplx cx cy + (w - cplx cx cy) ≠ 1 := by
    rw [← hwc]; intro e; have := congrArg Complex.im e; rw [Complex.one_im] at this; linarith only [this, hwim1]
  have hlog : Real.log 30 * ‖w - cplx cx cy‖ ≤ 1 := by
    have := mul_le_mul log30_le hh32 (norm_nonneg _) (by norm_num)
    linarith only [this]
  have aff := affine _ _ hlog hc1 hch1
  have kap := kappa_bound U _ _ hU hh32 hcim1' (by rw [← hwc]; exact hwim1)
  have em := em_bound_R w hwre1 hwre2 hwim1 hwim2
  have haN := aNB_mem cx cy hcy
  have hA := A_mem _ _ haN U hU
  have hB := CB.norm_le_up (B_mem _ _ haN U hU)
  have hK := K_le _ _ haN U hU
  unfold cellOK at hok
  have hci := checkIneq_sound _ _ _ _ _ _ (by positivity) hok _ hA
  have hd2pos : (0:ℝ) < ((2 ^ (5 + l) : ℕ) : ℝ) := by positivity
  have hKt0 : 0 ≤ Kt (cplx cx cy) := by unfold Kt; positivity
  intro hz
  have e1 : ‖EMmain 30 (cplx cx cy + (w - cplx cx cy))‖ ≤ (BRc : ℝ) / SS := by
    rw [← hwc]; have := em; rw [hz, zero_sub, norm_neg] at this; exact this
  have e2 := at_bound (At (cplx cx cy)) (EMmain 30 (cplx cx cy + (w - cplx cx cy))) (Bt (cplx cx cy)) (w - cplx cx cy) _ aff
  have e3 : ‖uu 30 (cplx cx cy + (w - cplx cx cy))‖ * ‖w - cplx cx cy‖ *
      (30 / (‖cplx cx cy + (w - cplx cx cy) - 1‖ * ‖cplx cx cy - 1‖) + 1 / 360) ≤
      (kapOf U : ℝ) / SS * (3 / ((2 ^ (5 + l) : ℕ) : ℝ)) := by
    rw [mul_right_comm]
    exact mul_le_mul kap hh (norm_nonneg _) (by have := SS_pos; positivity)
  exact cell_core _ _ _ _ _ _ _ _ _ _ _ hd2pos (norm_nonneg _) (norm_nonneg _) hKt0 e2 e1 hB hh hK e3 hci

noncomputable def c0C : ℂ := ⟨1 / 2, (C0Y : ℝ) / 16777216⟩
noncomputable def r1R : ℝ := (R1u : ℝ) / 16777216

noncomputable def cellCov (cx cy : ℤ) (l : ℕ) : Prop :=
  ∀ w : ℂ, |w.re - cx / 4096| ≤ (2 ^ (8 - l) : ℝ) / 4096 → |w.im - cy / 4096| ≤ (2 ^ (8 - l) : ℝ) / 4096 →
    riemannZeta w ≠ 0 ∨ dist w c0C ≤ r1R

noncomputable def sq_le_max_of_mem (x p q : ℝ) (h1 : p ≤ x) (h2 : x ≤ q) : x ^ 2 ≤ max (p ^ 2) (q ^ 2) := by
  have ha := abs_le_max_abs_abs h1 h2
  rcases le_total |p| |q| with h | h
  · rw [max_eq_right h] at ha
    have := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
    rw [sq_abs] at this; exact this.trans (le_max_right _ _)
  · rw [max_eq_left h] at ha
    have := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
    rw [sq_abs] at this; exact this.trans (le_max_left _ _)

noncomputable def ann_axis (t : ℝ) (c H C : ℤ) (h : |t - c / 4096| ≤ (H : ℝ) / 4096) :
    (((c + -1 * H) * 4096 - C : ℤ) : ℝ) ≤ t * 16777216 - C ∧ t * 16777216 - C ≤ (((c + 1 * H) * 4096 - C : ℤ) : ℝ) := by
  rw [abs_le] at h
  push_cast
  constructor <;> linarith [h.1, h.2]

noncomputable def ann_corner (X Y : ℝ) (xa xb ya yb R : ℤ) (hx : (xa : ℝ) ≤ X ∧ X ≤ xb) (hy : (ya : ℝ) ≤ Y ∧ Y ≤ yb)
    (h1 : xb ^ 2 + yb ^ 2 ≤ R) (h2 : xb ^ 2 + ya ^ 2 ≤ R) (h3 : xa ^ 2 + yb ^ 2 ≤ R) (h4 : xa ^ 2 + ya ^ 2 ≤ R) :
    X ^ 2 + Y ^ 2 ≤ R := by
  have sX := sq_le_max_of_mem X _ _ hx.1 hx.2
  have sY := sq_le_max_of_mem Y _ _ hy.1 hy.2
  have c1 : ((xb ^ 2 + yb ^ 2 : ℤ) : ℝ) ≤ R := Int.cast_le.2 h1
  have c2 : ((xb ^ 2 + ya ^ 2 : ℤ) : ℝ) ≤ R := Int.cast_le.2 h2
  have c3 : ((xa ^ 2 + yb ^ 2 : ℤ) : ℝ) ≤ R := Int.cast_le.2 h3
  have c4 : ((xa ^ 2 + ya ^ 2 : ℤ) : ℝ) ≤ R := Int.cast_le.2 h4
  push_cast at c1 c2 c3 c4
  rcases le_total ((xa : ℝ) ^ 2) ((xb : ℝ) ^ 2) with p | p <;>
  rcases le_total ((ya : ℝ) ^ 2) ((yb : ℝ) ^ 2) with q | q
  · rw [max_eq_right p] at sX; rw [max_eq_right q] at sY; linarith
  · rw [max_eq_right p] at sX; rw [max_eq_left q] at sY; linarith
  · rw [max_eq_left p] at sX; rw [max_eq_right q] at sY; linarith
  · rw [max_eq_left p] at sX; rw [max_eq_left q] at sY; linarith

noncomputable def ann_dist (w : ℂ) (h : (w.re * 16777216 - C0X) ^ 2 + (w.im * 16777216 - C0Y) ^ 2 ≤ ((R1u ^ 2 : ℤ) : ℝ)) :
    dist w c0C ≤ r1R := by
  rw [Complex.dist_eq, r1R, ← Real.sqrt_sq (by unfold R1u; norm_num : (0:ℝ) ≤ (R1u : ℝ) / 16777216),
    Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, c0C]
  have hc0 : (C0X : ℝ) = 8388608 := by unfold C0X; norm_num
  rw [hc0] at h
  push_cast at h
  have e : (w.re - 1 / 2) * (w.re - 1 / 2) + (w.im - (C0Y : ℝ) / 16777216) * (w.im - (C0Y : ℝ) / 16777216) =
      ((w.re * 16777216 - 8388608) ^ 2 + (w.im * 16777216 - C0Y) ^ 2) / 16777216 ^ 2 := by ring
  rw [e, div_pow]
  exact div_le_div_of_nonneg_right h (by norm_num)

noncomputable def inAnn_sound (cx cy : ℤ) (l : ℕ) (h : inAnn cx cy l = true) : cellCov cx cy l := by
  intro w hw1 hw2
  right
  unfold inAnn at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h11, h1m⟩, hm1⟩, hmm⟩ := h
  have hHR : (((2 : ℤ) ^ (8 - l) : ℤ) : ℝ) = (2 : ℝ) ^ (8 - l) := by push_cast; ring
  rw [← hHR] at hw1 hw2
  apply ann_dist
  exact ann_corner _ _ _ _ _ _ _ (ann_axis w.re cx _ C0X hw1) (ann_axis w.im cy _ C0Y hw2) h11 h1m hm1 hmm

noncomputable def half_up (v c q : ℝ) (h : |v - c| ≤ 2 * q) (hs : 0 ≤ v - c) : |v - (c + q)| ≤ q := by
  rw [abs_le] at h ⊢; constructor <;> linarith only [h.2, hs]

noncomputable def half_dn (v c q : ℝ) (h : |v - c| ≤ 2 * q) (hs : v - c ≤ 0) : |v - (c - q)| ≤ q := by
  rw [abs_le] at h ⊢; constructor <;> linarith only [h.1, hs]

noncomputable def cellCov_split (cx cy : ℤ) (l : ℕ) (hl : l < 8)
    (h1 : cellCov (cx + 2 ^ (7 - l)) (cy + 2 ^ (7 - l)) (l + 1))
    (h2 : cellCov (cx + 2 ^ (7 - l)) (cy - 2 ^ (7 - l)) (l + 1))
    (h3 : cellCov (cx - 2 ^ (7 - l)) (cy + 2 ^ (7 - l)) (l + 1))
    (h4 : cellCov (cx - 2 ^ (7 - l)) (cy - 2 ^ (7 - l)) (l + 1)) : cellCov cx cy l := by
  intro w hw1 hw2
  have e : (2 : ℝ) ^ (8 - l) / 4096 = 2 * ((2 : ℝ) ^ (8 - (l + 1)) / 4096) := by
    rw [show 8 - l = (8 - (l + 1)) + 1 by omega, pow_succ]; ring
  have eq : ((2 : ℝ) ^ (7 - l) : ℝ) = 2 ^ (8 - (l + 1)) := by rw [show 7 - l = 8 - (l + 1) by omega]
  rw [e] at hw1 hw2
  have cp : ∀ a : ℤ, (((a + 2 ^ (7 - l) : ℤ) : ℝ) / 4096) = (a : ℝ) / 4096 + (2 : ℝ) ^ (8 - (l + 1)) / 4096 := by
    intro a; push_cast; rw [eq]; ring
  have cm : ∀ a : ℤ, (((a - 2 ^ (7 - l) : ℤ) : ℝ) / 4096) = (a : ℝ) / 4096 - (2 : ℝ) ^ (8 - (l + 1)) / 4096 := by
    intro a; push_cast; rw [eq]; ring
  rcases le_total 0 (w.re - cx / 4096) with r | r <;> rcases le_total 0 (w.im - cy / 4096) with s | s
  · exact h1 w (by rw [cp]; exact half_up _ _ _ hw1 r) (by rw [cp]; exact half_up _ _ _ hw2 s)
  · exact h2 w (by rw [cp]; exact half_up _ _ _ hw1 r) (by rw [cm]; exact half_dn _ _ _ hw2 s)
  · exact h3 w (by rw [cm]; exact half_dn _ _ _ hw1 r) (by rw [cp]; exact half_up _ _ _ hw2 s)
  · exact h4 w (by rw [cm]; exact half_dn _ _ _ hw1 r) (by rw [cm]; exact half_dn _ _ _ hw2 s)

noncomputable def dir_vals (l : ℕ) : (dirX 0 * 2 ^ (7 - l) : ℤ) = 2 ^ (7 - l) ∧ (dirY 0 * 2 ^ (7 - l) : ℤ) = 2 ^ (7 - l) ∧
    (dirX 1 * 2 ^ (7 - l) : ℤ) = 2 ^ (7 - l) ∧ (dirY 1 * 2 ^ (7 - l) : ℤ) = -2 ^ (7 - l) ∧
    (dirX 2 * 2 ^ (7 - l) : ℤ) = -2 ^ (7 - l) ∧ (dirY 2 * 2 ^ (7 - l) : ℤ) = 2 ^ (7 - l) ∧
    (dirX 3 * 2 ^ (7 - l) : ℤ) = -2 ^ (7 - l) ∧ (dirY 3 * 2 ^ (7 - l) : ℤ) = -2 ^ (7 - l) := by
  simp [dirX, dirY]

noncomputable def child_bounds (a q lo hi : ℤ) (h1 : lo ≤ a - 2 * q) (h2 : a + 2 * q ≤ hi) (hq : 0 < q) :
    (lo ≤ a + q - q ∧ a + q + q ≤ hi) ∧ (lo ≤ a - q - q ∧ a - q + q ≤ hi) := by
  omega

noncomputable def qt_sound (hfac : ∀ l d, l < 8 → d < 4 → checkFac l d = true) :
    ∀ dep cx cy l (U : ℕ → CB), l + dep ≤ 7 → USound U (cplx cx cy) →
    2048 ≤ cx - 2 ^ (8 - l) → cx + 2 ^ (8 - l) ≤ 4096 →
    49664 ≤ cy - 2 ^ (8 - l) → cy + 2 ^ (8 - l) ≤ 65024 →
    qt dep cx cy l U = true → cellCov cx cy l := by
  intro dep
  induction dep with
  | zero =>
    intro cx cy l U hl hU h1 h2 h3 h4 hq
    simp only [qt, Bool.or_eq_true] at hq
    rcases hq with hq | hq
    · exact inAnn_sound cx cy l hq
    · intro w hw1 hw2; left
      exact cellOK_sound cx cy l (by omega) U hU h1 h2 h3 h4 hq w hw1 hw2
  | succ dep ih =>
    intro cx cy l U hl hU h1 h2 h3 h4 hq
    simp only [qt, Bool.or_eq_true, Bool.and_eq_true] at hq
    rcases hq with (hq | hq) | ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩
    · exact inAnn_sound cx cy l hq
    · intro w hw1 hw2; left
      exact cellOK_sound cx cy l (by omega) U hU h1 h2 h3 h4 hq w hw1 hw2
    · have hp : (2 : ℤ) ^ (8 - l) = 2 * 2 ^ (7 - l) := by
        rw [show 8 - l = (7 - l) + 1 by omega, pow_succ]; ring
      have hp' : (2 : ℤ) ^ (8 - (l + 1)) = 2 ^ (7 - l) := by rw [show 8 - (l + 1) = 7 - l by omega]
      have hq0 : (0 : ℤ) < 2 ^ (7 - l) := by positivity
      rw [hp] at h1 h2 h3 h4
      obtain ⟨⟨bx1, bx2⟩, ⟨bx3, bx4⟩⟩ := child_bounds cx _ 2048 4096 h1 h2 hq0
      obtain ⟨⟨by1, by2⟩, ⟨by3, by4⟩⟩ := child_bounds cy _ 49664 65024 h3 h4 hq0
      have ih' : ∀ cx cy (U : ℕ → CB), USound U (cplx cx cy) →
          2048 ≤ cx - 2 ^ (7 - l) → cx + 2 ^ (7 - l) ≤ 4096 →
          49664 ≤ cy - 2 ^ (7 - l) → cy + 2 ^ (7 - l) ≤ 65024 →
          qt dep cx cy (l + 1) U = true → cellCov cx cy (l + 1) := by
        intro cx cy U hU a1 a2 a3 a4 hq
        rw [← hp'] at a1 a2 a3 a4
        exact ih cx cy (l + 1) U (by omega) hU a1 a2 a3 a4 hq
      obtain ⟨d0x, d0y, d1x, d1y, d2x, d2y, d3x, d3y⟩ := dir_vals l
      have sF : ∀ dd, dd < 4 → ∀ n, 1 ≤ n → n ≤ 30 →
          CB.mem (uu n (cplx (dirX dd * 2 ^ (7 - l)) (dirY dd * 2 ^ (7 - l)))) (facF l dd n) :=
        fun dd hd n a b => facF_mem l dd (hfac l dd (by omega) hd) n a b
      apply cellCov_split cx cy l (by omega)
      · have hU' := stepU_sound hU (sF 0 (by norm_num))
        rw [cplx_add, d0x, d0y] at hU'
        exact ih' _ _ _ hU' bx1 bx2 by1 by2 q1
      · have hU' := stepU_sound hU (sF 1 (by norm_num))
        rw [cplx_add, d1x, d1y, ← sub_eq_add_neg] at hU'
        exact ih' _ _ _ hU' bx1 bx2 by3 by4 q2
      · have hU' := stepU_sound hU (sF 2 (by norm_num))
        rw [cplx_add, d2x, d2y, ← sub_eq_add_neg] at hU'
        exact ih' _ _ _ hU' bx3 bx4 by1 by2 q3
      · have hU' := stepU_sound hU (sF 3 (by norm_num))
        rw [cplx_add, d3x, d3y, ← sub_eq_add_neg, ← sub_eq_add_neg] at hU'
        exact ih' _ _ _ hU' bx3 bx4 by3 by4 q4

noncomputable def uAt_sound (cx cy : ℤ) : USound (uAt cx cy) (cplx cx cy) :=
  uAtC_sound _ _ (CB.mem_exact cx cy)

noncomputable def cellCov_split2 (cx cy : ℤ) (l : ℕ) (q x1 x2 y1 y2 : ℤ) (l' : ℕ) (hl : l < 8) (hq : q = 2 ^ (7 - l))
    (hl' : l' = l + 1) (e1 : x1 = cx + q) (e2 : x2 = cx - q) (e3 : y1 = cy + q) (e4 : y2 = cy - q)
    (h1 : cellCov x1 y1 l') (h2 : cellCov x1 y2 l') (h3 : cellCov x2 y1 l') (h4 : cellCov x2 y2 l') :
    cellCov cx cy l := by
  subst hq hl' e1 e2 e3 e4
  exact cellCov_split cx cy l hl h1 h2 h3 h4

noncomputable def jobOK (dep : ℕ) (cx cy : ℤ) (l : ℕ) : Bool :=
  decide (l + dep ≤ 7) && decide (2048 ≤ cx - 2 ^ (8 - l)) && decide (cx + 2 ^ (8 - l) ≤ 4096) &&
    decide (49664 ≤ cy - 2 ^ (8 - l)) && decide (cy + 2 ^ (8 - l) ≤ 65024)

noncomputable def qt_cov (hfac : ∀ l d, l < 8 → d < 4 → checkFac l d = true) (dep : ℕ) (cx cy : ℤ) (l : ℕ)
    (hb : jobOK dep cx cy l = true) (hq : qt dep cx cy l (uAt cx cy) = true) : cellCov cx cy l := by
  simp only [jobOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hb
  exact qt_sound hfac dep cx cy l _ h0 (uAt_sound cx cy) h1 h2 h3 h4 hq

noncomputable def splitOK (cx cy : ℤ) (l : ℕ) (q x1 x2 y1 y2 : ℤ) (l' : ℕ) : Bool :=
  decide (l < 8) && decide (q = 2 ^ (7 - l)) && decide (l' = l + 1) && decide (x1 = cx + q) &&
    decide (x2 = cx - q) && decide (y1 = cy + q) && decide (y2 = cy - q)

noncomputable def cellCov_split3 (cx cy : ℤ) (l : ℕ) (q x1 x2 y1 y2 : ℤ) (l' : ℕ)
    (hb : splitOK cx cy l q x1 x2 y1 y2 l' = true)
    (h1 : cellCov x1 y1 l') (h2 : cellCov x1 y2 l') (h3 : cellCov x2 y1 l') (h4 : cellCov x2 y2 l') :
    cellCov cx cy l := by
  simp only [splitOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := hb
  exact cellCov_split2 cx cy l q x1 x2 y1 y2 l' e0 e1 e2 e3 e4 e5 e6 h1 h2 h3 h4

noncomputable def aNB24_mem (cx cy : ℤ) (hcy : 0 < cy) : CB.mem (aNt (cplx24 cx cy)) (aNB24 cx cy) := by
  have hS := SS_pos
  have hSv : (SS : ℝ) = 2 ^ 64 := by unfold SS; norm_num
  set dx := cx - 16777216 with hdx
  set D := dx * dx + cy * cy with hDdef
  have hD : 0 < D := by rw [hDdef]; nlinarith [mul_self_nonneg dx, mul_pos hcy hcy]
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hc1 : cplx24 cx cy - 1 = ⟨(dx : ℝ) / 16777216, (cy : ℝ) / 16777216⟩ := by
    apply Complex.ext <;> simp [cplx24, hdx] <;> ring
  have hne : cplx24 cx cy - 1 ≠ 0 := by
    rw [hc1]; intro h; have := congrArg Complex.im h; simp at this; omega
  have e2 : (30 : ℂ) / (cplx24 cx cy - 1) = ⟨30 * 16777216 * dx / D, -30 * 16777216 * cy / D⟩ := by
    rw [div_eq_iff hne, hc1]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]; push_cast
      have : (D : ℝ) = (dx:ℝ) * dx + (cy:ℝ) * cy := by rw [hDdef]; push_cast; ring
      rw [this]; field_simp; ring
    · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; push_cast
      have : (D : ℝ) = (dx:ℝ) * dx + (cy:ℝ) * cy := by rw [hDdef]; push_cast; ring
      rw [this]; field_simp; ring
  have m1 : CB.mem (1 / 2 : ℂ) ⟨(SS : ℤ) / 2, 0, 0⟩ := by
    unfold CB.mem CB.c
    have : ((SS : ℤ) / 2 : ℤ) = 9223372036854775808 := by unfold SS; norm_num
    rw [this]
    have : (⟨((9223372036854775808 : ℤ) : ℝ) / SS, ((0 : ℤ) : ℝ) / SS⟩ : ℂ) = 1 / 2 := by
      apply Complex.ext <;> simp [hSv] <;> norm_num
    rw [this]; simp
  have m2 : CB.mem ((30 : ℂ) / (cplx24 cx cy - 1)) ⟨(30 * dx * 16777216 * SS) / D, (-30 * cy * 16777216 * SS) / D, 2⟩ := by
    rw [e2]
    apply CB.mem_round2
    · apply div_round _ _ hD; push_cast; field_simp
    · apply div_round _ _ hD; push_cast; field_simp
  have m3 : CB.mem (cplx24 cx cy / 360) ⟨(cx * 2 ^ 40) / 360, (cy * 2 ^ 40) / 360, 2⟩ := by
    apply CB.mem_round2
    · apply div_round _ _ (by norm_num); simp [cplx24]; rw [hSv]; push_cast; field_simp; ring
    · apply div_round _ _ (by norm_num); simp [cplx24]; rw [hSv]; push_cast; field_simp; ring
  unfold aNt aNB24
  exact CB.add_sound (CB.add_sound m1 m2) m3

noncomputable def c0C_eq : cplx24 C0X C0Y = c0C := by
  apply Complex.ext <;> simp [cplx24, c0C, C0X] <;> norm_num

noncomputable def c0C_re : c0C.re = 1 / 2 := by simp [c0C]

noncomputable def c0C_im : c0C.im = 237141337 / 16777216 := by simp [c0C, C0Y]

noncomputable def U0_sound : USound (uAtC (cB24 C0X C0Y)) c0C := by
  rw [← c0C_eq]; exact uAtC_sound _ _ (CB.mem_exact24 C0X C0Y)

noncomputable def a0_mem : CB.mem (aNt c0C) (aNB24 C0X C0Y) := by
  rw [← c0C_eq]; exact aNB24_mem C0X C0Y (by unfold C0Y; norm_num)

noncomputable def norm_le_of_sq (z : ℂ) (v : ℝ) (hv : 0 ≤ v) (h : z.re ^ 2 + z.im ^ 2 ≤ v ^ 2) : ‖z‖ ≤ v := by
  rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_sq hv]
  apply Real.sqrt_le_sqrt; nlinarith

noncomputable def le_norm_of_sq (z : ℂ) (v : ℝ) (hv : 0 ≤ v) (h : v ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : v ≤ ‖z‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_sq hv]
  apply Real.sqrt_le_sqrt; nlinarith

noncomputable def ball_upper (z : ℂ) (b : CB) (M : ℤ) (h : CB.mem z b) (hM0 : 0 ≤ M) (hM : b.x ^ 2 + b.y ^ 2 ≤ M ^ 2) :
    ‖z‖ ≤ ((M : ℝ) + b.r) / SS := by
  have hS := SS_pos
  unfold CB.mem at h
  have hc : ‖b.c‖ ≤ (M : ℝ) / SS := by
    apply norm_le_of_sq _ _ (by positivity)
    unfold CB.c; simp only
    rw [div_pow, div_pow, div_pow, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hM
  calc ‖z‖ ≤ ‖z - b.c‖ + ‖b.c‖ := norm_le_norm_sub_add z b.c
    _ ≤ (b.r : ℝ) / SS + (M : ℝ) / SS := add_le_add h hc
    _ = _ := by ring

noncomputable def ball_lower (z : ℂ) (b : CB) (M : ℤ) (h : CB.mem z b) (hM0 : 0 ≤ M) (hM : M ^ 2 ≤ b.x ^ 2 + b.y ^ 2) :
    ((M : ℝ) - b.r) / SS ≤ ‖z‖ := by
  have hS := SS_pos
  unfold CB.mem at h
  have hc : (M : ℝ) / SS ≤ ‖b.c‖ := by
    apply le_norm_of_sq _ _ (by positivity)
    unfold CB.c; simp only
    rw [div_pow, div_pow, div_pow, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hM
  have := norm_sub_norm_le b.c (b.c - z)
  rw [sub_sub_cancel, norm_sub_rev] at this
  calc ((M : ℝ) - b.r) / SS = (M : ℝ) / SS - (b.r : ℝ) / SS := by ring
    _ ≤ ‖b.c‖ - ‖z - b.c‖ := sub_le_sub hc h
    _ ≤ ‖z‖ := by linarith

noncomputable def c0_facts : ‖At c0C‖ ≤ ((MA0 : ℝ) + RA0) / SS ∧ ((MB0 : ℝ) - RB0) / SS ≤ ‖Bt c0C‖ ∧
    Kt c0C ≤ (KK0 : ℝ) / SS := by
  have h := c0chk_ok
  unfold c0chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hS := SS_pos
  have mA := A_mem _ _ a0_mem _ U0_sound
  have mB := B_mem _ _ a0_mem _ U0_sound
  have kK := K_le _ _ a0_mem _ U0_sound
  refine ⟨?_, ?_, ?_⟩
  · refine (ball_upper _ _ MA0 mA (by unfold MA0; norm_num) h1).trans ?_
    apply div_le_div_of_nonneg_right _ hS.le
    have : ((Aof (aNB24 C0X C0Y) (uAtC (cB24 C0X C0Y))).r : ℝ) ≤ RA0 := by exact_mod_cast h2
    linarith
  · refine le_trans ?_ (ball_lower _ _ MB0 mB (by unfold MB0; norm_num) h3)
    apply div_le_div_of_nonneg_right _ hS.le
    have : ((Bof (aNB24 C0X C0Y) (uAtC (cB24 C0X C0Y))).r : ℝ) ≤ RB0 := by exact_mod_cast h4
    linarith
  · refine kK.trans ?_
    apply div_le_div_of_nonneg_right _ hS.le
    exact_mod_cast h5

noncomputable def kappa0 (h : ℂ) (hh : ‖h‖ ≤ 1 / 100) :
    ‖uu 30 (c0C + h)‖ * (30 / (‖c0C + h - 1‖ * ‖c0C - 1‖) + 1 / 360) ≤ 29 / 1000 := by
  have e := uu_add 30 (by norm_num) c0C h
  have hexp : ‖Complex.exp (-(((Real.log ((30:ℕ):ℝ) : ℝ) : ℂ) * h))‖ ≤ 1 / (1 - 3402 / 100000) := by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    refine le_trans ?_ (Real.exp_bound_div_one_sub_of_interval' (x := 3402 / 100000) (by norm_num) (by norm_num)).le
    apply Real.exp_le_exp.2
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have := log30_le
    push_cast
    calc Real.log 30 * ‖h‖ ≤ 3402 / 1000 * (1 / 100) := mul_le_mul this hh (norm_nonneg _) (by norm_num)
      _ = 3402 / 100000 := by norm_num
  have hu : ‖uu 30 c0C‖ ≤ 182576 / 1000000 := by
    unfold uu
    rw [Complex.norm_natCast_cpow_of_pos (by norm_num)]
    rw [show (-c0C).re = -(1 / 2) by simp [c0C], Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have : (5477200 / 1000000 : ℝ) ≤ Real.sqrt ((30:ℕ):ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hi := Complex.abs_im_le_norm h
  have n1 : 237141337 / 16777216 ≤ ‖c0C - 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, Complex.one_im, sub_zero, c0C_im]; norm_num
  have n2 : 237141337 / 16777216 - 1 / 100 ≤ ‖c0C + h - 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, sub_zero, c0C_im]
    rw [abs_le] at hi
    refine le_trans ?_ (le_abs_self _)
    linarith [hi.1]
  have q : 30 / (‖c0C + h - 1‖ * ‖c0C - 1‖) + 1 / 360 ≤
      30 / ((237141337 / 16777216 - 1 / 100) * (237141337 / 16777216)) + 1 / 360 := by
    gcongr
  rw [e, norm_mul]
  calc ‖uu 30 c0C‖ * ‖Complex.exp (-(((Real.log ((30:ℕ):ℝ) : ℝ) : ℂ) * h))‖ * (30 / (‖c0C + h - 1‖ * ‖c0C - 1‖) + 1 / 360)
      ≤ (182576 / 1000000) * (1 / (1 - 3402 / 100000)) *
        (30 / ((237141337 / 16777216 - 1 / 100) * (237141337 / 16777216)) + 1 / 360) := by gcongr
    _ ≤ 29 / 1000 := by norm_num

noncomputable def aff0 (h : ℂ) (hh : ‖h‖ ≤ 1 / 100) :
    ‖EMmain 30 (c0C + h) - At c0C - Bt c0C * h‖ ≤ (KK0 : ℝ) / SS * ‖h‖ ^ 2 + 29 / 1000 * ‖h‖ := by
  have hne : c0C ≠ 1 := by
    intro e; have := congrArg Complex.im e; rw [c0C_im] at this; norm_num at this
  have hne2 : c0C + h ≠ 1 := by
    intro e; have := congrArg Complex.im e
    have hi := Complex.abs_im_le_norm h
    rw [Complex.add_im, c0C_im, Complex.one_im] at this
    rw [abs_le] at hi; linarith [hi.1]
  have hlog : Real.log 30 * ‖h‖ ≤ 1 := by
    have := log30_le
    calc Real.log 30 * ‖h‖ ≤ 3402 / 1000 * (1 / 100) := mul_le_mul this hh (norm_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  have a := affine c0C h hlog hne hne2
  have k := kappa0 h hh
  have kk := (c0_facts).2.2
  refine a.trans ?_
  have e : ‖uu 30 (c0C + h)‖ * ‖h‖ * (30 / (‖c0C + h - 1‖ * ‖c0C - 1‖) + 1 / 360)
      = (‖uu 30 (c0C + h)‖ * (30 / (‖c0C + h - 1‖ * ‖c0C - 1‖) + 1 / 360)) * ‖h‖ := by ring
  rw [e]
  have hn := norm_nonneg h
  have := mul_le_mul_of_nonneg_right k hn
  have := mul_le_mul_of_nonneg_right kk (sq_nonneg ‖h‖)
  linarith

noncomputable def norm_c0k (k : ℕ) (v : ℝ) (hv : 0 ≤ v) (h : (1 / 2 + (k : ℝ)) ^ 2 + (237141337 / 16777216) ^ 2 ≤ v ^ 2) :
    ‖c0C + k‖ ≤ v := by
  apply norm_le_of_sq _ _ hv
  simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, c0C_re, c0C_im, add_zero]
  exact h

noncomputable def rpow29_3 (σ : ℝ) (h : 0 ≤ σ) : (29 : ℝ) ^ (-(σ + 3)) ≤ 1 / 24389 := by
  have h1 : (29 : ℝ) ^ (-(σ + 3)) ≤ (29 : ℝ) ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine h1.trans (le_of_eq ?_)
  rw [Real.rpow_neg (by norm_num), show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num

noncomputable def BR0_bound : ‖riemannZeta c0C - EMmain 30 c0C‖ ≤ 24 / 100000 := by
  have hem := zeta_EM 30 (by norm_num) c0C (by rw [c0C_re]; norm_num) (by rw [c0C_im]; norm_num)
  refine hem.trans ?_
  have b0 := norm_c0k 0 (14144 / 1000) (by norm_num) (by norm_num)
  have b1 := norm_c0k 1 (14215 / 1000) (by norm_num) (by norm_num)
  have b2 := norm_c0k 2 (14355 / 1000) (by norm_num) (by norm_num)
  have b3 := norm_c0k 3 (14562 / 1000) (by norm_num) (by norm_num)
  push_cast at b0 b1 b2 b3
  simp only [add_zero] at b0
  have hp : ‖c0C * (c0C + 1) * (c0C + 2) * (c0C + 3)‖ ≤ 14144 / 1000 * (14215 / 1000) * (14355 / 1000) * (14562 / 1000) := by
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul b0 b1 (norm_nonneg _) (by norm_num)) b2 (norm_nonneg _) (by norm_num))
      b3 (norm_nonneg _) (by norm_num)
  have hr := rpow29 c0C.re (by rw [c0C_re])
  have e29 : ((30 : ℕ) : ℝ) - 1 = 29 := by norm_num
  rw [e29, c0C_re]
  rw [c0C_re] at hr
  have hpos : (0:ℝ) ≤ (29 : ℝ) ^ (-((1:ℝ) / 2 + 3)) := by positivity
  calc ‖c0C * (c0C + 1) * (c0C + 2) * (c0C + 3)‖ / 384 * ((29 : ℝ) ^ (-((1:ℝ) / 2 + 3)) / (1 / 2 + 3))
      ≤ (14144 / 1000 * (14215 / 1000) * (14355 / 1000) * (14562 / 1000)) / 384 *
        ((1 / (24389 * (5385 / 1000))) / (1 / 2 + 3)) := by gcongr
    _ ≤ 24 / 100000 := by norm_num

noncomputable def BRR_bound (z : ℂ) (hz : ‖z - c0C‖ ≤ 1 / 4 + 1 / 625) :
    ‖riemannZeta z - EMmain 30 z‖ ≤ 226 / 100000 := by
  have hre := Complex.abs_re_le_norm (z - c0C)
  have him := Complex.abs_im_le_norm (z - c0C)
  rw [Complex.sub_re, c0C_re, abs_le] at hre
  rw [Complex.sub_im, c0C_im, abs_le] at him
  have hσ : 0 ≤ z.re := by linarith only [hre.1, hz]
  have hem := zeta_EM 30 (by norm_num) z (by linarith only [hσ]) (by linarith only [him.1, hz])
  refine hem.trans ?_
  have b0 := norm_c0k 0 (14144 / 1000) (by norm_num) (by norm_num)
  push_cast at b0
  simp only [add_zero] at b0
  have hzn : ‖z‖ ≤ 14144 / 1000 + (1 / 4 + 1 / 625) := by
    have := norm_le_norm_sub_add z c0C
    linarith only [this, b0, hz]
  have bk : ∀ k : ℝ, 0 ≤ k → ‖z + (k : ℂ)‖ ≤ 14144 / 1000 + (1 / 4 + 1 / 625) + k := by
    intro k hk
    have := norm_add_le z (k : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk] at this
    linarith only [this, hzn]
  have b1 := bk 1 (by norm_num)
  have b2 := bk 2 (by norm_num)
  have b3 := bk 3 (by norm_num)
  push_cast at b1 b2 b3
  have hp : ‖z * (z + 1) * (z + 2) * (z + 3)‖ ≤ (14144 / 1000 + (1 / 4 + 1 / 625)) * (14144 / 1000 + (1 / 4 + 1 / 625) + 1) *
      (14144 / 1000 + (1 / 4 + 1 / 625) + 2) * (14144 / 1000 + (1 / 4 + 1 / 625) + 3) := by
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul hzn b1 (norm_nonneg _) (by norm_num)) b2 (norm_nonneg _) (by norm_num))
      b3 (norm_nonneg _) (by norm_num)
  have hr := rpow29_3 z.re hσ
  have hq : 1 / (z.re + 3) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith only [hσ]) (by norm_num)]; linarith only [hσ]
  have e29 : ((30 : ℕ) : ℝ) - 1 = 29 := by norm_num
  rw [e29]
  have hpos : (0:ℝ) ≤ (29 : ℝ) ^ (-(z.re + 3)) := by positivity
  have hp0 : (0:ℝ) ≤ ‖z * (z + 1) * (z + 2) * (z + 3)‖ / 384 := by positivity
  have e : ‖z * (z + 1) * (z + 2) * (z + 3)‖ / 384 * ((29 : ℝ) ^ (-(z.re + 3)) / (z.re + 3))
      = ‖z * (z + 1) * (z + 2) * (z + 3)‖ / 384 * ((29 : ℝ) ^ (-(z.re + 3)) * (1 / (z.re + 3))) := by ring
  rw [e]
  have h3 : 0 < z.re + 3 := by linarith only [hσ]
  have m1 := mul_le_mul hr hq (by positivity) (by norm_num)
  have m2 := mul_le_mul (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 384)) m1 (by positivity) (by norm_num)
  refine m2.trans ?_
  norm_num

noncomputable def cauchy1 (f : ℂ → ℂ) (c : ℂ) (R C : ℝ) (hR : 0 < R)
    (hd : ∀ z, ‖z - c‖ ≤ R → DifferentiableAt ℂ f z) (hC : ∀ z, ‖z - c‖ = R → ‖f z‖ ≤ C) :
    ‖deriv f c‖ ≤ C / R := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hR.ne']
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hd z hz).differentiableWithinAt
  · intro z hz
    rw [mem_sphere_iff_norm] at hz
    exact hC z hz

noncomputable def c0_nums : ‖At c0C‖ ≤ 2734 / 100000000 ∧ 80409 / 100000 ≤ ‖Bt c0C‖ ∧ (KK0 : ℝ) / SS ≤ 5758 / 100 := by
  obtain ⟨h1, h2, _⟩ := c0_facts
  refine ⟨h1.trans ?_, le_trans ?_ h2, ?_⟩
  · unfold MA0 RA0 SS; norm_num
  · unfold MB0 RB0 SS; norm_num
  · unfold KK0 SS; norm_num

noncomputable def im_pos_near (z : ℂ) (hz : ‖z - c0C‖ ≤ 1 / 2) : 13 < z.im := by
  have him := Complex.abs_im_le_norm (z - c0C)
  rw [Complex.sub_im, c0C_im, abs_le] at him
  linarith [him.1]

noncomputable def ne_one_near (z : ℂ) (hz : ‖z - c0C‖ ≤ 1 / 2) : z ≠ 1 := by
  intro e; have := im_pos_near z hz; rw [e, Complex.one_im] at this; norm_num at this

noncomputable def hder0 (w : ℂ) (hw : ‖w - c0C‖ ≤ 1 / 625) :
    DifferentiableAt ℂ riemannZeta w ∧ ‖deriv riemannZeta w - Bt c0C‖ ≤ 436 / 1000 := by
  obtain ⟨_, _, hK⟩ := c0_nums
  have dZ : ∀ z, ‖z - c0C‖ ≤ 1 / 2 → DifferentiableAt ℂ riemannZeta z :=
    fun z hz => differentiableAt_riemannZeta (ne_one_near z hz)
  have dE : ∀ z, ‖z - c0C‖ ≤ 1 / 2 → DifferentiableAt ℂ (fun w => EMmain 30 w) z :=
    fun z hz => em_EM_diff 30 (by norm_num) z (by linarith [im_pos_near z hz])
  have tri : ∀ z, ‖z - c0C‖ ≤ ‖z - w‖ + 1 / 625 := by
    intro z
    calc ‖z - c0C‖ = ‖(z - w) + (w - c0C)‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - c0C‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  set G : ℂ → ℂ := fun z => EMmain 30 z - At c0C - Bt c0C * (z - c0C) with hGdef
  set R : ℂ → ℂ := fun z => riemannZeta z - EMmain 30 z with hRdef
  have dG : ∀ z, ‖z - c0C‖ ≤ 1 / 2 → DifferentiableAt ℂ G z := by
    intro z hz
    exact ((dE z hz).sub_const _).sub ((differentiableAt_id.sub_const _).const_mul _)
  have dR : ∀ z, ‖z - c0C‖ ≤ 1 / 2 → DifferentiableAt ℂ R z :=
    fun z hz => (dZ z hz).sub (dE z hz)
  have cG : ‖deriv G w‖ ≤ (5758 / 100 * (2 / 625) ^ 2 + 29 / 1000 * (2 / 625)) / (1 / 625) := by
    apply cauchy1 G w _ _ (by norm_num)
    · intro z hz; apply dG; linarith [tri z]
    · intro z hz
      have hh : ‖z - c0C‖ ≤ 2 / 625 := by linarith [tri z]
      have a := aff0 (z - c0C) (by linarith)
      rw [add_sub_cancel] at a
      have hn := norm_nonneg (z - c0C)
      have h0 : (0:ℝ) ≤ (KK0 : ℝ) / SS := by have := SS_pos; positivity
      have s1 : ‖z - c0C‖ ^ 2 ≤ (2 / 625) ^ 2 := pow_le_pow_left₀ hn hh 2
      have s2 := mul_le_mul hK s1 (sq_nonneg _) (by norm_num)
      have s3 := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 29 / 1000)
      simp only [hGdef]
      linarith only [a, s2, s3]
  have cR : ‖deriv R w‖ ≤ (226 / 100000) / (1 / 4) := by
    apply cauchy1 R w _ _ (by norm_num)
    · intro z hz; apply dR; linarith [tri z]
    · intro z hz
      exact BRR_bound z (by linarith [tri z])
  have hw' : ‖w - c0C‖ ≤ 1 / 2 := by linarith
  have hsum : HasDerivAt (fun z => G z + R z + (At c0C + Bt c0C * (z - c0C)))
      (deriv G w + deriv R w + Bt c0C * 1) w :=
    ((dG w hw').hasDerivAt.add (dR w hw').hasDerivAt).add
      ((((hasDerivAt_id w).sub_const c0C).const_mul (Bt c0C)).const_add (At c0C))
  have hfun : (fun z => G z + R z + (At c0C + Bt c0C * (z - c0C))) = riemannZeta := by
    funext z; simp only [hGdef, hRdef]; ring
  rw [hfun] at hsum
  refine ⟨dZ w hw', ?_⟩
  rw [hsum.deriv, mul_one, add_sub_cancel_right]
  calc ‖deriv G w + deriv R w‖ ≤ ‖deriv G w‖ + ‖deriv R w‖ := norm_add_le _ _
    _ ≤ _ := add_le_add cG cR
    _ ≤ 436 / 1000 := by norm_num

noncomputable def hval0 : ‖riemannZeta c0C‖ ≤ 2734 / 100000000 + 24 / 100000 := by
  obtain ⟨hA, _, _⟩ := c0_nums
  have hb := BR0_bound
  have he : EMmain 30 c0C = At c0C := by
    rw [EMmain_eq c0C (ne_one_near c0C (by simp))]
    unfold At aNt; ring
  rw [he] at hb
  calc ‖riemannZeta c0C‖ = ‖(riemannZeta c0C - At c0C) + At c0C‖ := by ring_nf
    _ ≤ ‖riemannZeta c0C - At c0C‖ + ‖At c0C‖ := norm_add_le _ _
    _ ≤ _ := by linarith

noncomputable def annulus0 (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 1) (h3 : 97 / 8 ≤ w.im) (h4 : w.im ≤ 127 / 8)
    (hlo : 1 / 625 < dist w c0C) (hhi : dist w c0C ≤ r1R) : riemannZeta w ≠ 0 := by
  obtain ⟨hA, hB, hK⟩ := c0_nums
  rw [dist_eq_norm] at hlo hhi
  have hr1 : r1R ≤ 8 / 1000 := by unfold r1R R1u; norm_num
  set t := ‖w - c0C‖ with ht
  have a := aff0 (w - c0C) (by linarith)
  rw [add_sub_cancel] at a
  have eb := em_bound_R w h1 h2 h3 h4
  have hBR : (BRc : ℝ) / SS ≤ 60001 / 100000000 := by unfold BRc SS; norm_num
  intro hz
  rw [hz, zero_sub, norm_neg] at eb
  have hBt : ‖Bt c0C * (w - c0C)‖ = ‖Bt c0C‖ * t := norm_mul _ _
  have key : ‖Bt c0C‖ * t ≤ ‖EMmain 30 w - At c0C - Bt c0C * (w - c0C)‖ + ‖EMmain 30 w‖ + ‖At c0C‖ := by
    rw [← hBt]
    calc ‖Bt c0C * (w - c0C)‖ = ‖-(EMmain 30 w - At c0C - Bt c0C * (w - c0C)) + EMmain 30 w - At c0C‖ := by ring_nf
      _ ≤ ‖-(EMmain 30 w - At c0C - Bt c0C * (w - c0C)) + EMmain 30 w‖ + ‖At c0C‖ := norm_sub_le _ _
      _ ≤ _ := by
        have := norm_add_le (-(EMmain 30 w - At c0C - Bt c0C * (w - c0C))) (EMmain 30 w)
        rw [norm_neg] at this; linarith
  have h0 : (0:ℝ) ≤ (KK0 : ℝ) / SS := by have := SS_pos; positivity
  have ht0 : 0 ≤ t := norm_nonneg _
  have hKt : (KK0 : ℝ) / SS * t ^ 2 ≤ 5758 / 100 * t ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg t)
  have hBl : 80409 / 100000 * t ≤ ‖Bt c0C‖ * t := mul_le_mul_of_nonneg_right hB ht0
  have hq : t ^ 2 ≤ (1 / 625 + 8 / 1000) * t - 1 / 625 * (8 / 1000) := by
    have := mul_nonneg (by linarith only [hlo] : (0:ℝ) ≤ t - 1 / 625) (by linarith only [hhi, hr1] : (0:ℝ) ≤ 8 / 1000 - t)
    linarith only [this, sq t]
  linarith only [key, a, eb, hBR, hA, hKt, hBl, hq, hlo, hhi, hr1]

noncomputable def cv_2304_49920_0 : cellCov 2304 49920 0 :=
  qt_cov facAll_b 7 2304 49920 0 rfl jb_0

noncomputable def cv_2304_50432_0 : cellCov 2304 50432 0 :=
  qt_cov facAll_b 7 2304 50432 0 rfl jb_1

noncomputable def cv_2304_50944_0 : cellCov 2304 50944 0 :=
  qt_cov facAll_b 7 2304 50944 0 rfl jb_2

noncomputable def cv_2304_51456_0 : cellCov 2304 51456 0 :=
  qt_cov facAll_b 7 2304 51456 0 rfl jb_3

noncomputable def cv_2304_51968_0 : cellCov 2304 51968 0 :=
  qt_cov facAll_b 7 2304 51968 0 rfl jb_4

noncomputable def cv_2304_52480_0 : cellCov 2304 52480 0 :=
  qt_cov facAll_b 7 2304 52480 0 rfl jb_5

noncomputable def cv_2304_52992_0 : cellCov 2304 52992 0 :=
  qt_cov facAll_b 7 2304 52992 0 rfl jb_6

noncomputable def cv_2304_53504_0 : cellCov 2304 53504 0 :=
  qt_cov facAll_b 7 2304 53504 0 rfl jb_7

noncomputable def cv_2304_54016_0 : cellCov 2304 54016 0 :=
  qt_cov facAll_b 7 2304 54016 0 rfl jb_8

noncomputable def cv_2304_54528_0 : cellCov 2304 54528 0 :=
  qt_cov facAll_b 7 2304 54528 0 rfl jb_9

noncomputable def cv_2304_55040_0 : cellCov 2304 55040 0 :=
  qt_cov facAll_b 7 2304 55040 0 rfl jb_10

noncomputable def cv_2304_55552_0 : cellCov 2304 55552 0 :=
  qt_cov facAll_b 7 2304 55552 0 rfl jb_11

noncomputable def cv_2304_56064_0 : cellCov 2304 56064 0 :=
  qt_cov facAll_b 7 2304 56064 0 rfl jb_12

noncomputable def cv_2304_56576_0 : cellCov 2304 56576 0 :=
  qt_cov facAll_b 7 2304 56576 0 rfl jb_13

noncomputable def cv_2304_57088_0 : cellCov 2304 57088 0 :=
  qt_cov facAll_b 7 2304 57088 0 rfl jb_14

noncomputable def cv_2432_57728_1 : cellCov 2432 57728 1 :=
  qt_cov facAll_b 6 2432 57728 1 rfl jb_15

noncomputable def cv_2432_57472_1 : cellCov 2432 57472 1 :=
  qt_cov facAll_b 6 2432 57472 1 rfl jb_16

noncomputable def cv_2240_57792_2 : cellCov 2240 57792 2 :=
  qt_cov facAll_b 5 2240 57792 2 rfl jb_17

noncomputable def cv_2240_57664_2 : cellCov 2240 57664 2 :=
  qt_cov facAll_b 5 2240 57664 2 rfl jb_18

noncomputable def cv_2112_57792_2 : cellCov 2112 57792 2 :=
  qt_cov facAll_b 5 2112 57792 2 rfl jb_19

noncomputable def cv_2112_57664_2 : cellCov 2112 57664 2 :=
  qt_cov facAll_b 5 2112 57664 2 rfl jb_20

noncomputable def cv_2176_57728_1 : cellCov 2176 57728 1 :=
  cellCov_split3 2176 57728 1 64 2240 2112 57792 57664 2 rfl cv_2240_57792_2 cv_2240_57664_2 cv_2112_57792_2 cv_2112_57664_2

noncomputable def cv_2176_57472_1 : cellCov 2176 57472 1 :=
  qt_cov facAll_b 6 2176 57472 1 rfl jb_21

noncomputable def cv_2304_57600_0 : cellCov 2304 57600 0 :=
  cellCov_split3 2304 57600 0 128 2432 2176 57728 57472 1 rfl cv_2432_57728_1 cv_2432_57472_1 cv_2176_57728_1 cv_2176_57472_1

noncomputable def cv_2432_58240_1 : cellCov 2432 58240 1 :=
  qt_cov facAll_b 6 2432 58240 1 rfl jb_22

noncomputable def cv_2432_57984_1 : cellCov 2432 57984 1 :=
  qt_cov facAll_b 6 2432 57984 1 rfl jb_23

noncomputable def cv_2176_58240_1 : cellCov 2176 58240 1 :=
  qt_cov facAll_b 6 2176 58240 1 rfl jb_24

noncomputable def cv_2240_58048_2 : cellCov 2240 58048 2 :=
  qt_cov facAll_b 5 2240 58048 2 rfl jb_25

noncomputable def cv_2240_57920_2 : cellCov 2240 57920 2 :=
  qt_cov facAll_b 5 2240 57920 2 rfl jb_26

noncomputable def cv_2112_58048_2 : cellCov 2112 58048 2 :=
  qt_cov facAll_b 5 2112 58048 2 rfl jb_27

noncomputable def cv_2144_57952_3 : cellCov 2144 57952 3 :=
  qt_cov facAll_b 4 2144 57952 3 rfl jb_28

noncomputable def cv_2144_57888_3 : cellCov 2144 57888 3 :=
  qt_cov facAll_b 4 2144 57888 3 rfl jb_29

noncomputable def cv_2080_57952_3 : cellCov 2080 57952 3 :=
  qt_cov facAll_b 4 2080 57952 3 rfl jb_30

noncomputable def cv_2096_57904_4 : cellCov 2096 57904 4 :=
  qt_cov facAll_b 3 2096 57904 4 rfl jb_31

noncomputable def cv_2096_57872_4 : cellCov 2096 57872 4 :=
  qt_cov facAll_b 3 2096 57872 4 rfl jb_32

noncomputable def cv_2064_57904_4 : cellCov 2064 57904 4 :=
  qt_cov facAll_b 3 2064 57904 4 rfl jb_33

noncomputable def cv_2064_57872_4 : cellCov 2064 57872 4 :=
  qt_cov facAll_b 3 2064 57872 4 rfl jb_34

noncomputable def cv_2080_57888_3 : cellCov 2080 57888 3 :=
  cellCov_split3 2080 57888 3 16 2096 2064 57904 57872 4 rfl cv_2096_57904_4 cv_2096_57872_4 cv_2064_57904_4 cv_2064_57872_4

noncomputable def cv_2112_57920_2 : cellCov 2112 57920 2 :=
  cellCov_split3 2112 57920 2 32 2144 2080 57952 57888 3 rfl cv_2144_57952_3 cv_2144_57888_3 cv_2080_57952_3 cv_2080_57888_3

noncomputable def cv_2176_57984_1 : cellCov 2176 57984 1 :=
  cellCov_split3 2176 57984 1 64 2240 2112 58048 57920 2 rfl cv_2240_58048_2 cv_2240_57920_2 cv_2112_58048_2 cv_2112_57920_2

noncomputable def cv_2304_58112_0 : cellCov 2304 58112 0 :=
  cellCov_split3 2304 58112 0 128 2432 2176 58240 57984 1 rfl cv_2432_58240_1 cv_2432_57984_1 cv_2176_58240_1 cv_2176_57984_1

noncomputable def cv_2432_58752_1 : cellCov 2432 58752 1 :=
  qt_cov facAll_b 6 2432 58752 1 rfl jb_35

noncomputable def cv_2432_58496_1 : cellCov 2432 58496 1 :=
  qt_cov facAll_b 6 2432 58496 1 rfl jb_36

noncomputable def cv_2176_58752_1 : cellCov 2176 58752 1 :=
  qt_cov facAll_b 6 2176 58752 1 rfl jb_37

noncomputable def cv_2176_58496_1 : cellCov 2176 58496 1 :=
  qt_cov facAll_b 6 2176 58496 1 rfl jb_38

noncomputable def cv_2304_58624_0 : cellCov 2304 58624 0 :=
  cellCov_split3 2304 58624 0 128 2432 2176 58752 58496 1 rfl cv_2432_58752_1 cv_2432_58496_1 cv_2176_58752_1 cv_2176_58496_1

noncomputable def cv_2304_59136_0 : cellCov 2304 59136 0 :=
  qt_cov facAll_b 7 2304 59136 0 rfl jb_39

noncomputable def cv_2304_59648_0 : cellCov 2304 59648 0 :=
  qt_cov facAll_b 7 2304 59648 0 rfl jb_40

noncomputable def cv_2304_60160_0 : cellCov 2304 60160 0 :=
  qt_cov facAll_b 7 2304 60160 0 rfl jb_41

noncomputable def cv_2304_60672_0 : cellCov 2304 60672 0 :=
  qt_cov facAll_b 7 2304 60672 0 rfl jb_42

noncomputable def cv_2304_61184_0 : cellCov 2304 61184 0 :=
  qt_cov facAll_b 7 2304 61184 0 rfl jb_43

noncomputable def cv_2304_61696_0 : cellCov 2304 61696 0 :=
  qt_cov facAll_b 7 2304 61696 0 rfl jb_44

noncomputable def cv_2304_62208_0 : cellCov 2304 62208 0 :=
  qt_cov facAll_b 7 2304 62208 0 rfl jb_45

noncomputable def cv_2304_62720_0 : cellCov 2304 62720 0 :=
  qt_cov facAll_b 7 2304 62720 0 rfl jb_46

noncomputable def cv_2304_63232_0 : cellCov 2304 63232 0 :=
  qt_cov facAll_b 7 2304 63232 0 rfl jb_47

noncomputable def cv_2304_63744_0 : cellCov 2304 63744 0 :=
  qt_cov facAll_b 7 2304 63744 0 rfl jb_48

noncomputable def cv_2304_64256_0 : cellCov 2304 64256 0 :=
  qt_cov facAll_b 7 2304 64256 0 rfl jb_49

noncomputable def cv_2304_64768_0 : cellCov 2304 64768 0 :=
  qt_cov facAll_b 7 2304 64768 0 rfl jb_50

noncomputable def cv_2816_49920_0 : cellCov 2816 49920 0 :=
  qt_cov facAll_b 7 2816 49920 0 rfl jb_51

noncomputable def cv_2816_50432_0 : cellCov 2816 50432 0 :=
  qt_cov facAll_b 7 2816 50432 0 rfl jb_52

noncomputable def cv_2816_50944_0 : cellCov 2816 50944 0 :=
  qt_cov facAll_b 7 2816 50944 0 rfl jb_53

noncomputable def cv_2816_51456_0 : cellCov 2816 51456 0 :=
  qt_cov facAll_b 7 2816 51456 0 rfl jb_54

noncomputable def cv_2816_51968_0 : cellCov 2816 51968 0 :=
  qt_cov facAll_b 7 2816 51968 0 rfl jb_55

noncomputable def cv_2816_52480_0 : cellCov 2816 52480 0 :=
  qt_cov facAll_b 7 2816 52480 0 rfl jb_56

noncomputable def cv_2816_52992_0 : cellCov 2816 52992 0 :=
  qt_cov facAll_b 7 2816 52992 0 rfl jb_57

noncomputable def cv_2816_53504_0 : cellCov 2816 53504 0 :=
  qt_cov facAll_b 7 2816 53504 0 rfl jb_58

noncomputable def cv_2816_54016_0 : cellCov 2816 54016 0 :=
  qt_cov facAll_b 7 2816 54016 0 rfl jb_59

noncomputable def cv_2816_54528_0 : cellCov 2816 54528 0 :=
  qt_cov facAll_b 7 2816 54528 0 rfl jb_60

noncomputable def cv_2816_55040_0 : cellCov 2816 55040 0 :=
  qt_cov facAll_b 7 2816 55040 0 rfl jb_61

noncomputable def cv_2816_55552_0 : cellCov 2816 55552 0 :=
  qt_cov facAll_b 7 2816 55552 0 rfl jb_62

noncomputable def cv_2816_56064_0 : cellCov 2816 56064 0 :=
  qt_cov facAll_b 7 2816 56064 0 rfl jb_63

noncomputable def cv_2816_56576_0 : cellCov 2816 56576 0 :=
  qt_cov facAll_b 7 2816 56576 0 rfl jb_64

noncomputable def cv_2816_57088_0 : cellCov 2816 57088 0 :=
  qt_cov facAll_b 7 2816 57088 0 rfl jb_65

noncomputable def cv_2816_57600_0 : cellCov 2816 57600 0 :=
  qt_cov facAll_b 7 2816 57600 0 rfl jb_66

noncomputable def cv_2816_58112_0 : cellCov 2816 58112 0 :=
  qt_cov facAll_b 7 2816 58112 0 rfl jb_67

noncomputable def cv_2816_58624_0 : cellCov 2816 58624 0 :=
  qt_cov facAll_b 7 2816 58624 0 rfl jb_68

noncomputable def cv_2816_59136_0 : cellCov 2816 59136 0 :=
  qt_cov facAll_b 7 2816 59136 0 rfl jb_69

noncomputable def cv_2816_59648_0 : cellCov 2816 59648 0 :=
  qt_cov facAll_b 7 2816 59648 0 rfl jb_70

noncomputable def cv_2816_60160_0 : cellCov 2816 60160 0 :=
  qt_cov facAll_b 7 2816 60160 0 rfl jb_71

noncomputable def cv_2816_60672_0 : cellCov 2816 60672 0 :=
  qt_cov facAll_b 7 2816 60672 0 rfl jb_72

noncomputable def cv_2816_61184_0 : cellCov 2816 61184 0 :=
  qt_cov facAll_b 7 2816 61184 0 rfl jb_73

noncomputable def cv_2816_61696_0 : cellCov 2816 61696 0 :=
  qt_cov facAll_b 7 2816 61696 0 rfl jb_74

noncomputable def cv_2816_62208_0 : cellCov 2816 62208 0 :=
  qt_cov facAll_b 7 2816 62208 0 rfl jb_75

noncomputable def cv_2816_62720_0 : cellCov 2816 62720 0 :=
  qt_cov facAll_b 7 2816 62720 0 rfl jb_76

noncomputable def cv_2816_63232_0 : cellCov 2816 63232 0 :=
  qt_cov facAll_b 7 2816 63232 0 rfl jb_77

noncomputable def cv_2816_63744_0 : cellCov 2816 63744 0 :=
  qt_cov facAll_b 7 2816 63744 0 rfl jb_78

noncomputable def cv_2816_64256_0 : cellCov 2816 64256 0 :=
  qt_cov facAll_b 7 2816 64256 0 rfl jb_79

noncomputable def cv_2816_64768_0 : cellCov 2816 64768 0 :=
  qt_cov facAll_b 7 2816 64768 0 rfl jb_80

noncomputable def cv_3328_49920_0 : cellCov 3328 49920 0 :=
  qt_cov facAll_b 7 3328 49920 0 rfl jb_81

noncomputable def cv_3328_50432_0 : cellCov 3328 50432 0 :=
  qt_cov facAll_b 7 3328 50432 0 rfl jb_82

noncomputable def cv_3328_50944_0 : cellCov 3328 50944 0 :=
  qt_cov facAll_b 7 3328 50944 0 rfl jb_83

noncomputable def cv_3328_51456_0 : cellCov 3328 51456 0 :=
  qt_cov facAll_b 7 3328 51456 0 rfl jb_84

noncomputable def cv_3328_51968_0 : cellCov 3328 51968 0 :=
  qt_cov facAll_b 7 3328 51968 0 rfl jb_85

noncomputable def cv_3328_52480_0 : cellCov 3328 52480 0 :=
  qt_cov facAll_b 7 3328 52480 0 rfl jb_86

noncomputable def cv_3328_52992_0 : cellCov 3328 52992 0 :=
  qt_cov facAll_b 7 3328 52992 0 rfl jb_87

noncomputable def cv_3328_53504_0 : cellCov 3328 53504 0 :=
  qt_cov facAll_b 7 3328 53504 0 rfl jb_88

noncomputable def cv_3328_54016_0 : cellCov 3328 54016 0 :=
  qt_cov facAll_b 7 3328 54016 0 rfl jb_89

noncomputable def cv_3328_54528_0 : cellCov 3328 54528 0 :=
  qt_cov facAll_b 7 3328 54528 0 rfl jb_90

noncomputable def cv_3328_55040_0 : cellCov 3328 55040 0 :=
  qt_cov facAll_b 7 3328 55040 0 rfl jb_91

noncomputable def cv_3328_55552_0 : cellCov 3328 55552 0 :=
  qt_cov facAll_b 7 3328 55552 0 rfl jb_92

noncomputable def cv_3328_56064_0 : cellCov 3328 56064 0 :=
  qt_cov facAll_b 7 3328 56064 0 rfl jb_93

noncomputable def cv_3328_56576_0 : cellCov 3328 56576 0 :=
  qt_cov facAll_b 7 3328 56576 0 rfl jb_94

noncomputable def cv_3328_57088_0 : cellCov 3328 57088 0 :=
  qt_cov facAll_b 7 3328 57088 0 rfl jb_95

noncomputable def cv_3328_57600_0 : cellCov 3328 57600 0 :=
  qt_cov facAll_b 7 3328 57600 0 rfl jb_96

noncomputable def cv_3328_58112_0 : cellCov 3328 58112 0 :=
  qt_cov facAll_b 7 3328 58112 0 rfl jb_97

noncomputable def cv_3328_58624_0 : cellCov 3328 58624 0 :=
  qt_cov facAll_b 7 3328 58624 0 rfl jb_98

noncomputable def cv_3328_59136_0 : cellCov 3328 59136 0 :=
  qt_cov facAll_b 7 3328 59136 0 rfl jb_99

noncomputable def cv_3328_59648_0 : cellCov 3328 59648 0 :=
  qt_cov facAll_b 7 3328 59648 0 rfl jb_100

noncomputable def cv_3328_60160_0 : cellCov 3328 60160 0 :=
  qt_cov facAll_b 7 3328 60160 0 rfl jb_101

noncomputable def cv_3328_60672_0 : cellCov 3328 60672 0 :=
  qt_cov facAll_b 7 3328 60672 0 rfl jb_102

noncomputable def cv_3328_61184_0 : cellCov 3328 61184 0 :=
  qt_cov facAll_b 7 3328 61184 0 rfl jb_103

noncomputable def cv_3328_61696_0 : cellCov 3328 61696 0 :=
  qt_cov facAll_b 7 3328 61696 0 rfl jb_104

noncomputable def cv_3328_62208_0 : cellCov 3328 62208 0 :=
  qt_cov facAll_b 7 3328 62208 0 rfl jb_105

noncomputable def cv_3328_62720_0 : cellCov 3328 62720 0 :=
  qt_cov facAll_b 7 3328 62720 0 rfl jb_106

noncomputable def cv_3328_63232_0 : cellCov 3328 63232 0 :=
  qt_cov facAll_b 7 3328 63232 0 rfl jb_107

noncomputable def cv_3328_63744_0 : cellCov 3328 63744 0 :=
  qt_cov facAll_b 7 3328 63744 0 rfl jb_108

noncomputable def cv_3328_64256_0 : cellCov 3328 64256 0 :=
  qt_cov facAll_b 7 3328 64256 0 rfl jb_109

noncomputable def cv_3328_64768_0 : cellCov 3328 64768 0 :=
  qt_cov facAll_b 7 3328 64768 0 rfl jb_110

noncomputable def cv_3840_49920_0 : cellCov 3840 49920 0 :=
  qt_cov facAll_b 7 3840 49920 0 rfl jb_111

noncomputable def cv_3840_50432_0 : cellCov 3840 50432 0 :=
  qt_cov facAll_b 7 3840 50432 0 rfl jb_112

noncomputable def cv_3840_50944_0 : cellCov 3840 50944 0 :=
  qt_cov facAll_b 7 3840 50944 0 rfl jb_113

noncomputable def cv_3840_51456_0 : cellCov 3840 51456 0 :=
  qt_cov facAll_b 7 3840 51456 0 rfl jb_114

noncomputable def cv_3840_51968_0 : cellCov 3840 51968 0 :=
  qt_cov facAll_b 7 3840 51968 0 rfl jb_115

noncomputable def cv_3840_52480_0 : cellCov 3840 52480 0 :=
  qt_cov facAll_b 7 3840 52480 0 rfl jb_116

noncomputable def cv_3840_52992_0 : cellCov 3840 52992 0 :=
  qt_cov facAll_b 7 3840 52992 0 rfl jb_117

noncomputable def cv_3840_53504_0 : cellCov 3840 53504 0 :=
  qt_cov facAll_b 7 3840 53504 0 rfl jb_118

noncomputable def cv_3840_54016_0 : cellCov 3840 54016 0 :=
  qt_cov facAll_b 7 3840 54016 0 rfl jb_119

noncomputable def cv_3840_54528_0 : cellCov 3840 54528 0 :=
  qt_cov facAll_b 7 3840 54528 0 rfl jb_120

noncomputable def cv_3840_55040_0 : cellCov 3840 55040 0 :=
  qt_cov facAll_b 7 3840 55040 0 rfl jb_121

noncomputable def cv_3840_55552_0 : cellCov 3840 55552 0 :=
  qt_cov facAll_b 7 3840 55552 0 rfl jb_122

noncomputable def cv_3840_56064_0 : cellCov 3840 56064 0 :=
  qt_cov facAll_b 7 3840 56064 0 rfl jb_123

noncomputable def cv_3840_56576_0 : cellCov 3840 56576 0 :=
  qt_cov facAll_b 7 3840 56576 0 rfl jb_124

noncomputable def cv_3840_57088_0 : cellCov 3840 57088 0 :=
  qt_cov facAll_b 7 3840 57088 0 rfl jb_125

noncomputable def cv_3840_57600_0 : cellCov 3840 57600 0 :=
  qt_cov facAll_b 7 3840 57600 0 rfl jb_126

noncomputable def cv_3840_58112_0 : cellCov 3840 58112 0 :=
  qt_cov facAll_b 7 3840 58112 0 rfl jb_127

noncomputable def cv_3840_58624_0 : cellCov 3840 58624 0 :=
  qt_cov facAll_b 7 3840 58624 0 rfl jb_128

noncomputable def cv_3840_59136_0 : cellCov 3840 59136 0 :=
  qt_cov facAll_b 7 3840 59136 0 rfl jb_129

noncomputable def cv_3840_59648_0 : cellCov 3840 59648 0 :=
  qt_cov facAll_b 7 3840 59648 0 rfl jb_130

noncomputable def cv_3840_60160_0 : cellCov 3840 60160 0 :=
  qt_cov facAll_b 7 3840 60160 0 rfl jb_131

noncomputable def cv_3840_60672_0 : cellCov 3840 60672 0 :=
  qt_cov facAll_b 7 3840 60672 0 rfl jb_132

noncomputable def cv_3840_61184_0 : cellCov 3840 61184 0 :=
  qt_cov facAll_b 7 3840 61184 0 rfl jb_133

noncomputable def cv_3840_61696_0 : cellCov 3840 61696 0 :=
  qt_cov facAll_b 7 3840 61696 0 rfl jb_134

noncomputable def cv_3840_62208_0 : cellCov 3840 62208 0 :=
  qt_cov facAll_b 7 3840 62208 0 rfl jb_135

noncomputable def cv_3840_62720_0 : cellCov 3840 62720 0 :=
  qt_cov facAll_b 7 3840 62720 0 rfl jb_136

noncomputable def cv_3840_63232_0 : cellCov 3840 63232 0 :=
  qt_cov facAll_b 7 3840 63232 0 rfl jb_137

noncomputable def cv_3840_63744_0 : cellCov 3840 63744 0 :=
  qt_cov facAll_b 7 3840 63744 0 rfl jb_138

noncomputable def cv_3840_64256_0 : cellCov 3840 64256 0 :=
  qt_cov facAll_b 7 3840 64256 0 rfl jb_139

noncomputable def cv_3840_64768_0 : cellCov 3840 64768 0 :=
  qt_cov facAll_b 7 3840 64768 0 rfl jb_140

noncomputable def col_0 (j : ℕ) (hj : j < 30) : cellCov 2304 (49920 + 512 * (j : ℤ)) 0 := by
  interval_cases j
  · exact cv_2304_49920_0
  · exact cv_2304_50432_0
  · exact cv_2304_50944_0
  · exact cv_2304_51456_0
  · exact cv_2304_51968_0
  · exact cv_2304_52480_0
  · exact cv_2304_52992_0
  · exact cv_2304_53504_0
  · exact cv_2304_54016_0
  · exact cv_2304_54528_0
  · exact cv_2304_55040_0
  · exact cv_2304_55552_0
  · exact cv_2304_56064_0
  · exact cv_2304_56576_0
  · exact cv_2304_57088_0
  · exact cv_2304_57600_0
  · exact cv_2304_58112_0
  · exact cv_2304_58624_0
  · exact cv_2304_59136_0
  · exact cv_2304_59648_0
  · exact cv_2304_60160_0
  · exact cv_2304_60672_0
  · exact cv_2304_61184_0
  · exact cv_2304_61696_0
  · exact cv_2304_62208_0
  · exact cv_2304_62720_0
  · exact cv_2304_63232_0
  · exact cv_2304_63744_0
  · exact cv_2304_64256_0
  · exact cv_2304_64768_0

noncomputable def col_1 (j : ℕ) (hj : j < 30) : cellCov 2816 (49920 + 512 * (j : ℤ)) 0 := by
  interval_cases j
  · exact cv_2816_49920_0
  · exact cv_2816_50432_0
  · exact cv_2816_50944_0
  · exact cv_2816_51456_0
  · exact cv_2816_51968_0
  · exact cv_2816_52480_0
  · exact cv_2816_52992_0
  · exact cv_2816_53504_0
  · exact cv_2816_54016_0
  · exact cv_2816_54528_0
  · exact cv_2816_55040_0
  · exact cv_2816_55552_0
  · exact cv_2816_56064_0
  · exact cv_2816_56576_0
  · exact cv_2816_57088_0
  · exact cv_2816_57600_0
  · exact cv_2816_58112_0
  · exact cv_2816_58624_0
  · exact cv_2816_59136_0
  · exact cv_2816_59648_0
  · exact cv_2816_60160_0
  · exact cv_2816_60672_0
  · exact cv_2816_61184_0
  · exact cv_2816_61696_0
  · exact cv_2816_62208_0
  · exact cv_2816_62720_0
  · exact cv_2816_63232_0
  · exact cv_2816_63744_0
  · exact cv_2816_64256_0
  · exact cv_2816_64768_0

noncomputable def col_2 (j : ℕ) (hj : j < 30) : cellCov 3328 (49920 + 512 * (j : ℤ)) 0 := by
  interval_cases j
  · exact cv_3328_49920_0
  · exact cv_3328_50432_0
  · exact cv_3328_50944_0
  · exact cv_3328_51456_0
  · exact cv_3328_51968_0
  · exact cv_3328_52480_0
  · exact cv_3328_52992_0
  · exact cv_3328_53504_0
  · exact cv_3328_54016_0
  · exact cv_3328_54528_0
  · exact cv_3328_55040_0
  · exact cv_3328_55552_0
  · exact cv_3328_56064_0
  · exact cv_3328_56576_0
  · exact cv_3328_57088_0
  · exact cv_3328_57600_0
  · exact cv_3328_58112_0
  · exact cv_3328_58624_0
  · exact cv_3328_59136_0
  · exact cv_3328_59648_0
  · exact cv_3328_60160_0
  · exact cv_3328_60672_0
  · exact cv_3328_61184_0
  · exact cv_3328_61696_0
  · exact cv_3328_62208_0
  · exact cv_3328_62720_0
  · exact cv_3328_63232_0
  · exact cv_3328_63744_0
  · exact cv_3328_64256_0
  · exact cv_3328_64768_0

noncomputable def col_3 (j : ℕ) (hj : j < 30) : cellCov 3840 (49920 + 512 * (j : ℤ)) 0 := by
  interval_cases j
  · exact cv_3840_49920_0
  · exact cv_3840_50432_0
  · exact cv_3840_50944_0
  · exact cv_3840_51456_0
  · exact cv_3840_51968_0
  · exact cv_3840_52480_0
  · exact cv_3840_52992_0
  · exact cv_3840_53504_0
  · exact cv_3840_54016_0
  · exact cv_3840_54528_0
  · exact cv_3840_55040_0
  · exact cv_3840_55552_0
  · exact cv_3840_56064_0
  · exact cv_3840_56576_0
  · exact cv_3840_57088_0
  · exact cv_3840_57600_0
  · exact cv_3840_58112_0
  · exact cv_3840_58624_0
  · exact cv_3840_59136_0
  · exact cv_3840_59648_0
  · exact cv_3840_60160_0
  · exact cv_3840_60672_0
  · exact cv_3840_61184_0
  · exact cv_3840_61696_0
  · exact cv_3840_62208_0
  · exact cv_3840_62720_0
  · exact cv_3840_63232_0
  · exact cv_3840_63744_0
  · exact cv_3840_64256_0
  · exact cv_3840_64768_0

noncomputable def top_cov (i j : ℕ) (hi : i < 4) (hj : j < 30) : cellCov (2304 + 512 * (i : ℤ)) (49920 + 512 * (j : ℤ)) 0 := by
  interval_cases i
  · exact col_0 j hj
  · exact col_1 j hj
  · exact col_2 j hj
  · exact col_3 j hj

noncomputable def rect_cov (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 1) (h3 : 97 / 8 ≤ w.im) (h4 : w.im ≤ 127 / 8) :
    riemannZeta w ≠ 0 ∨ dist w c0C ≤ r1R := by
  set i : ℕ := min 3 ⌊w.re * 8 - 4⌋₊ with hi
  set j : ℕ := min 29 ⌊w.im * 8 - 97⌋₊ with hj
  have hi4 : i < 4 := by omega
  have hj30 : j < 30 := by omega
  have hc := top_cov i j hi4 hj30
  apply hc w
  · have f1 := Nat.floor_le (show 0 ≤ w.re * 8 - 4 by linarith)
    have f2 := Nat.lt_floor_add_one (w.re * 8 - 4)
    have m1 : (i : ℝ) ≤ ⌊w.re * 8 - 4⌋₊ := by rw [hi]; exact_mod_cast min_le_right _ _
    have m2 : (i : ℝ) ≤ 3 := by rw [hi]; exact_mod_cast min_le_left _ _
    have m3 : (i : ℝ) = 3 ∨ (i : ℝ) = ⌊w.re * 8 - 4⌋₊ := by
      rw [hi]; rcases min_choice 3 ⌊w.re * 8 - 4⌋₊ with e | e <;> rw [e] <;> simp
    rw [abs_le]; push_cast; norm_num
    rcases m3 with e | e <;> constructor <;> linarith
  · have f1 := Nat.floor_le (show 0 ≤ w.im * 8 - 97 by linarith)
    have f2 := Nat.lt_floor_add_one (w.im * 8 - 97)
    have m1 : (j : ℝ) ≤ ⌊w.im * 8 - 97⌋₊ := by rw [hj]; exact_mod_cast min_le_right _ _
    have m2 : (j : ℝ) ≤ 29 := by rw [hj]; exact_mod_cast min_le_left _ _
    have m3 : (j : ℝ) = 29 ∨ (j : ℝ) = ⌊w.im * 8 - 97⌋₊ := by
      rw [hj]; rcases min_choice 29 ⌊w.im * 8 - 97⌋₊ with e | e <;> rw [e] <;> simp
    rw [abs_le]; push_cast; norm_num
    rcases m3 with e | e <;> constructor <;> linarith

open Finset

noncomputable def T (h w : ℂ) (m : ℕ) (a : ℂ) : ℂ :=
  ∑ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) / (w - (a + i * h))

noncomputable def shift_eq (a h : ℂ) (i : ℕ) : a + ((i + 1 : ℕ) : ℂ) * h = a + h + i * h := by push_cast; ring

noncomputable def T_succ (h w : ℂ) (m : ℕ) (a : ℂ) : T h w (m + 1) a = T h w m a - T h w m (a + h) := by
  unfold T
  rw [sum_range_succ' _ (m + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add (m.choose _), mul_add, add_div, sum_add_distrib]
  have h1 : ∑ i ∈ range (m + 1), (-1 : ℂ) ^ (i + 1) * (m.choose i : ℂ) / (w - (a + ((i + 1 : ℕ) : ℂ) * h))
      = - ∑ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) / (w - (a + h + i * h)) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [shift_eq, pow_succ]; ring
  have h2 : ∑ i ∈ range (m + 1), (-1 : ℂ) ^ (i + 1) * (m.choose (i + 1) : ℂ) / (w - (a + ((i + 1 : ℕ) : ℂ) * h))
      + (-1 : ℂ) ^ 0 * ((m + 1).choose 0 : ℂ) / (w - (a + ((0 : ℕ) : ℂ) * h))
      = ∑ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) / (w - (a + i * h)) := by
    have := sum_range_succ' (fun i => (-1 : ℂ) ^ i * (m.choose i : ℂ) / (w - (a + (i : ℂ) * h))) (m + 1)
    rw [sum_range_succ, Nat.choose_succ_self] at this
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero] at this
    rw [this, Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_zero]
  linear_combination h1 + h2

noncomputable def sub_div_step (X Y A B d0 dm P : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hPne : P ≠ 0)
    (hP : A * dm = P) (hP2 : B * d0 = P) (hY : X * (dm - d0) = Y) : X / A - X / B = Y / P := by
  rw [div_sub_div _ _ hA hB, div_eq_div_iff (mul_ne_zero hA hB) hPne]
  linear_combination (-(X * B)) * hP + (X * A) * hP2 + (A * B) * hY

noncomputable def T_eq (h w : ℂ) (m : ℕ) (a : ℂ) (hw : ∀ i ≤ m + 1, w - (a + i * h) ≠ 0) :
    T h w m a = (-1 : ℂ) ^ m * (m.factorial : ℂ) * h ^ m /
      ∏ i ∈ range (m + 1), (w - (a + i * h)) := by
  induction m generalizing a with
  | zero => simp [T]
  | succ m ih =>
    rw [T_succ]
    have hB' : ∀ i ≤ m + 1, w - (a + h + i * h) ≠ 0 := fun i hi => by
      rw [← shift_eq]; exact hw (i + 1) (by omega)
    rw [ih a (fun i hi => hw i (by omega)), ih (a + h) hB']
    have hAne : ∏ i ∈ range (m + 1), (w - (a + i * h)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi => hw i (by have := mem_range.1 hi; omega)
    have hBne : ∏ i ∈ range (m + 1), (w - (a + h + i * h)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi => hB' i (by have := mem_range.1 hi; omega)
    have hP1 : (∏ i ∈ range (m + 1), (w - (a + i * h))) * (w - (a + ((m + 1 : ℕ) : ℂ) * h)) =
        ∏ i ∈ range (m + 1 + 1), (w - (a + i * h)) :=
      (prod_range_succ (fun i : ℕ => w - (a + i * h)) (m + 1)).symm
    have hP2 : (∏ i ∈ range (m + 1), (w - (a + h + i * h))) * (w - (a + ((0 : ℕ) : ℂ) * h)) =
        ∏ i ∈ range (m + 1 + 1), (w - (a + i * h)) := by
      rw [prod_range_succ' (fun i : ℕ => w - (a + i * h)) (m + 1)]
      congr 1; refine prod_congr rfl fun i _ => ?_
      show _ = w - (a + ((i + 1 : ℕ) : ℂ) * h); rw [shift_eq]
    have hPne : ∏ i ∈ range (m + 1 + 1), (w - (a + i * h)) ≠ 0 := by
      rw [← hP1]; exact mul_ne_zero hAne (hw (m + 1) (by omega))
    apply sub_div_step _ _ _ _ _ _ _ hAne hBne hPne hP1 hP2
    rw [Nat.factorial_succ]; push_cast; ring

noncomputable def T_norm (h w a : ℂ) (m : ℕ) (hw : ∀ i ≤ m + 1, w - (a + i * h) ≠ 0) :
    ‖T h w m a‖ = (m.factorial : ℝ) * ‖h‖ ^ m / ∏ i ∈ range (m + 1), ‖w - (a + i * h)‖ := by
  rw [T_eq h w m a hw, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_prod, Complex.norm_natCast, norm_pow]

open Metric Real Complex in
noncomputable def dd_bound (f : ℂ → ℂ) (c a h : ℂ) (r K : ℝ) (m : ℕ) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c r))
    (hx : ∀ i ≤ m, a + i * h ∈ ball c r)
    (hK : ∀ z ∈ sphere c r, ‖T h z m a * f z‖ ≤ K) :
    ‖∑ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) * f (a + i * h)‖ ≤ r * K := by
  have hcf : ∀ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) * f (a + i * h) =
      (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, r), ((-1 : ℂ) ^ i * (m.choose i : ℂ) / (z - (a + i * h))) * f z := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have e := hf.circleIntegral_sub_inv_smul (hx i hi')
    have e2 : (∮ z in C(c, r), ((-1 : ℂ) ^ i * (m.choose i : ℂ) / (z - (a + i * h))) * f z) =
        ((-1 : ℂ) ^ i * (m.choose i : ℂ)) * ∮ z in C(c, r), (z - (a + i * h))⁻¹ • f z := by
      show _ = ((-1 : ℂ) ^ i * (m.choose i : ℂ)) • (_ : ℂ)
      rw [← circleIntegral.integral_smul]
      congr 1; ext z; rw [smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_assoc]
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [e2, e, smul_eq_mul, mul_left_comm ((2 * π * I : ℂ)⁻¹), inv_mul_cancel_left₀ h2pi]
  rw [sum_congr rfl hcf, ← mul_sum, ← circleIntegral.integral_fun_sum]
  · have hT : ∀ z, ∑ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) / (z - (a + i * h)) * f z
        = T h z m a * f z := by
      intro z; unfold T; rw [sum_mul]
    simp_rw [hT]
    rw [norm_mul]
    have hb := circleIntegral.norm_integral_le_of_norm_le_const hr.le hK
    have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
      rw [norm_inv, norm_mul, norm_I, mul_one, norm_mul]; simp [Real.pi_pos.le]
    rw [h2]
    have hpi : 0 < 2 * π := by positivity
    calc (2 * π)⁻¹ * ‖∮ z in C(c, r), T h z m a * f z‖ ≤ (2 * π)⁻¹ * (2 * π * r * K) := by gcongr
      _ = r * K := by rw [mul_assoc (2 * π), ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]
  · intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    apply ContinuousOn.circleIntegrable hr.le
    apply ContinuousOn.mul
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro z hz hz0
      have h1 := hx i hi'
      rw [sub_eq_zero] at hz0; subst hz0
      simp [mem_ball] at hz h1; rw [dist_eq_norm] at h1; linarith
    · exact hf.continuousOn.mono sphere_subset_closedBall

open Metric in
noncomputable def decomp (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (ρ : ℂ) (hρ : ρ ∈ U) (h0 : F ρ = 0) (hd : deriv F ρ ≠ 0)
    (hnz : ∀ w ∈ U, w ≠ ρ → F w ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ w ∈ U, w ≠ ρ → (F w)⁻¹ = (deriv F ρ)⁻¹ / (w - ρ) + g w := by
  have hUn : U ∈ nhds ρ := hU.mem_nhds hρ
  set Q := dslope F ρ
  have hQ : DifferentiableOn ℂ Q U := (Complex.differentiableOn_dslope hUn).2 hF
  have hQρ : Q ρ = deriv F ρ := dslope_same F ρ
  have hQw : ∀ w, w ≠ ρ → (w - ρ) * Q w = F w := by
    intro w hw
    have := sub_smul_dslope F ρ w
    rw [h0, sub_zero, smul_eq_mul] at this; exact this
  have hQne : ∀ w ∈ U, Q w ≠ 0 := by
    intro w hw
    by_cases h : w = ρ
    · subst h; rw [hQρ]; exact hd
    · intro hq; apply hnz w hw h; rw [← hQw w h, hq, mul_zero]
  set P := fun w => (Q w)⁻¹
  have hP : DifferentiableOn ℂ P U := hQ.inv hQne
  refine ⟨dslope P ρ, (Complex.differentiableOn_dslope hUn).2 hP, ?_⟩
  intro w hw hne
  have hPρ : P ρ = (deriv F ρ)⁻¹ := by rw [← hQρ]
  rw [← hQw w hne, dslope_of_ne _ hne, slope_def_field, hPρ, ← add_div, add_sub_cancel, mul_inv,
    div_eq_inv_mul]

open OMA.S_mo_375886

noncomputable def altSum_eq (m : ℕ) (t : ℂ) : altSum (m + 1) t =
    ∑ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) *
      (riemannZeta ((t + 1 / ((m : ℂ) + 1)) + (i : ℂ) * (1 / ((m : ℂ) + 1))))⁻¹ := by
  unfold altSum
  refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
  · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
  · intro k hk; simp only [mem_Icc] at hk; show k - 1 + 1 = k; omega
  · intro i _; exact Nat.add_sub_cancel i 1
  · intro k hk
    simp only [mem_Icc] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, div_eq_mul_inv]
    congr 2
    push_cast
    ring

noncomputable def term_split (s c g d : ℂ) : s * (c / -d + g) = -c * (s / d) + s * g := by ring

open Metric in
noncomputable def block (ρ c c0 : ℂ) (g : ℂ → ℂ) (M : ℝ) (m : ℕ) (a h : ℂ)
    (hg : DifferentiableOn ℂ g (closedBall c0 (7/4)))
    (hM : ∀ z ∈ sphere c0 (7/4), ‖g z‖ ≤ M)
    (hdec : ∀ i ≤ m, (riemannZeta (a + i * h))⁻¹ = c / ((a + i * h) - ρ) + g (a + i * h))
    (hp1 : ∀ i ≤ m + 1, ‖a + i * h - c0‖ ≤ 3/5)
    (hp2 : ∀ i ≤ m, ‖a + i * h - c0‖ ≤ 11/20)
    (hp3 : ∀ i ≤ m, ‖ρ - (a + i * h)‖ ≤ 23/20)
    (hp4 : ∀ i ≤ m + 1, ρ - (a + i * h) ≠ 0) :
    ∃ E : ℂ, ∑ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) * (riemannZeta (a + i * h))⁻¹
        = -c * T h ρ m a + E ∧
      ‖E‖ ≤ 7/4 * (M * ((m.factorial : ℝ) * ‖h‖ ^ m / (6/5) ^ (m + 1))) ∧
      (m.factorial : ℝ) * ‖h‖ ^ m / (23/20) ^ (m + 1) ≤ ‖T h ρ m a‖ := by
  refine ⟨∑ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) * g (a + i * h), ?_, ?_, ?_⟩
  · unfold T
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [hdec i hi', ← neg_sub ρ (a + i * h)]
    exact term_split _ _ _ _
  · apply dd_bound g c0 a h (7/4) _ m (by norm_num) hg
    · intro i hi; rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (hp1 i (by omega)) (by norm_num)
    · intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      have hzx : ∀ i ≤ m + 1, z - (a + i * h) ≠ 0 := by
        intro i hi h'
        have := hp1 i hi
        have e : z - c0 = (a + i * h - c0) + (z - (a + i * h)) := by ring
        rw [h', add_zero] at e; rw [e] at hz; rw [hz] at this; norm_num at this
      rw [norm_mul, T_norm h z a m hzx]
      have hprod : (6/5 : ℝ) ^ (m + 1) ≤ ∏ i ∈ range (m + 1), ‖z - (a + i * h)‖ := by
        rw [show (6/5 : ℝ) ^ (m + 1) = ∏ _i ∈ range (m + 1), (6/5 : ℝ) by rw [prod_const, card_range]]
        apply prod_le_prod (fun _ _ => by norm_num)
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
        have h2 := hp2 i hi'
        have e : z - c0 = (a + i * h - c0) + (z - (a + i * h)) := by ring
        have h3 := norm_add_le (a + i * h - c0) (z - (a + i * h))
        rw [← e, hz] at h3; linarith only [h2, h3]
      have hpos : (0 : ℝ) < (6/5) ^ (m + 1) := by positivity
      have hgz := hM z (by rw [mem_sphere, dist_eq_norm, hz])
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hgz
      rw [mul_comm M]
      exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hpos hprod) hgz (norm_nonneg _)
        (by positivity)
  · rw [T_norm h ρ a m hp4]
    have hprod : ∏ i ∈ range (m + 1), ‖ρ - (a + i * h)‖ ≤ (23/20 : ℝ) ^ (m + 1) := by
      rw [show (23/20 : ℝ) ^ (m + 1) = ∏ _i ∈ range (m + 1), (23/20 : ℝ) by rw [prod_const, card_range]]
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
      exact hp3 i hi'
    have hpos : 0 < ∏ i ∈ range (m + 1), ‖ρ - (a + i * h)‖ :=
      prod_pos fun i hi => norm_pos_iff.2 (hp4 i (by have := mem_range.1 hi; omega))
    exact div_le_div_of_nonneg_left (by positivity) hpos hprod

noncomputable def T_ratio (h ρ a : ℂ) (m : ℕ) (hh : h ≠ 0) (hne : ∀ i ≤ m + 2, ρ - (a + i * h) ≠ 0) :
    T h ρ m a / T h ρ m (a + h) = (ρ - (a + ((m + 1 : ℕ) : ℂ) * h)) / (ρ - a) := by
  have hB : ∀ i ≤ m + 1, ρ - (a + h + i * h) ≠ 0 := fun i hi => by
    rw [← shift_eq]; exact hne (i + 1) (by omega)
  rw [T_eq h ρ m a (fun i hi => hne i (by omega)), T_eq h ρ m (a + h) hB]
  have hP1 := prod_range_succ (fun i : ℕ => ρ - (a + i * h)) (m + 1)
  have hP2 : ∏ i ∈ range (m + 1 + 1), (ρ - (a + i * h)) =
      (∏ i ∈ range (m + 1), (ρ - (a + h + i * h))) * (ρ - (a + ((0 : ℕ) : ℂ) * h)) := by
    rw [prod_range_succ' (fun i : ℕ => ρ - (a + i * h)) (m + 1)]
    congr 1; refine prod_congr rfl fun i _ => ?_
    show ρ - (a + ((i + 1 : ℕ) : ℂ) * h) = _; rw [shift_eq]
  have hAne : ∏ i ∈ range (m + 1), (ρ - (a + i * h)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => hne i (by have := mem_range.1 hi; omega)
  have h0 : ρ - a ≠ 0 := by
    have := hne 0 (by omega); rwa [Nat.cast_zero, zero_mul, add_zero] at this
  have e1 := hP1.symm.trans hP2
  have hf : ((-1 : ℂ) ^ m * (m.factorial : ℂ) * h ^ m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.2 m.factorial_ne_zero))
      (pow_ne_zero _ hh)
  rw [div_div_div_cancel_left' _ _ hf, div_eq_div_iff hAne h0]
  rw [Nat.cast_zero, zero_mul, add_zero] at e1
  linear_combination -e1

noncomputable def s0_re : s0.re = 1/3 := by simp [s0]
noncomputable def s0_im : s0.im = 14 := by simp [s0]

noncomputable def pt_re_im (m j : ℕ) : (s0 + (j : ℂ) * (1 / ((m : ℂ) + 1))).re = 1/3 + (j : ℝ) / ((m : ℝ) + 1) ∧
    (s0 + (j : ℂ) * (1 / ((m : ℂ) + 1))).im = 14 := by
  have e : (j : ℂ) * (1 / ((m : ℂ) + 1)) = (((j : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im]; simp [s0]

noncomputable def c_re : (5/6 + 14 * Complex.I : ℂ).re = 5/6 := by norm_num
noncomputable def c_im : (5/6 + 14 * Complex.I : ℂ).im = 14 := by norm_num

noncomputable def abs_sub_le_of (q c lo hi r : ℝ) (h0 : lo ≤ q) (h1 : q ≤ hi) (hlo : c - r ≤ lo)
    (hhi : hi ≤ c + r) : |q - c| ≤ r :=
  abs_sub_le_iff.2 ⟨by linarith only [h1, hhi], by linarith only [h0, hlo]⟩

noncomputable def pt_scalar (q y : ℝ) (hq0 : 0 ≤ q) (hy0 : 0 ≤ y - 14) (hy1 : y ≤ 14 + 1/4) :
    (q ≤ 1 + 1/10 → |q - 1/2| ≤ 3/5) ∧ (q ≤ 1 + 1/20 → |q - 1/2| ≤ 11/20) ∧
    (q ≤ 1 + 1/20 → |1/6 - q| + |y - 14| ≤ 23/20) := by
  refine ⟨fun h => abs_sub_le_of _ _ _ _ _ hq0 h (by norm_num) (by norm_num),
    fun h => abs_sub_le_of _ _ _ _ _ hq0 h (by norm_num) (by norm_num), fun h => ?_⟩
  rw [abs_of_nonneg hy0, abs_sub_comm]
  calc |q - 1/6| + (y - 14) ≤ 53/60 + 1/4 :=
        add_le_add (abs_sub_le_of _ _ _ _ _ hq0 h (by norm_num) (by norm_num))
          (sub_le_iff_le_add'.2 hy1)
    _ ≤ 23/20 := by norm_num

noncomputable def pt_bounds (ρ : ℂ) (hre : ρ.re = 1/2) (him1 : 14 < ρ.im) (him2 : ρ.im ≤ 14 + 1/4)
    (m j : ℕ) (hm : 19 ≤ m) (hj1 : 1 ≤ j) :
    (j ≤ m + 3 → ‖s0 + (j : ℂ) * (1 / ((m : ℂ) + 1)) - (5/6 + 14 * Complex.I)‖ ≤ 3/5) ∧
    (j ≤ m + 2 → ‖s0 + (j : ℂ) * (1 / ((m : ℂ) + 1)) - (5/6 + 14 * Complex.I)‖ ≤ 11/20) ∧
    (j ≤ m + 2 → ‖ρ - (s0 + (j : ℂ) * (1 / ((m : ℂ) + 1)))‖ ≤ 23/20) ∧
    ρ - (s0 + (j : ℂ) * (1 / ((m : ℂ) + 1))) ≠ 0 := by
  obtain ⟨hr, hi⟩ := pt_re_im m j
  have hm' : (19 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := Nat.cast_add_one_pos m
  have hq0 : 0 ≤ (j : ℝ) / ((m : ℝ) + 1) := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hq1 : j ≤ m + 3 → (j : ℝ) / ((m : ℝ) + 1) ≤ 1 + 1/10 := fun hj => by
    have : (j : ℝ) ≤ m + 3 := by exact_mod_cast hj
    rw [div_le_iff₀ hpos]; linarith only [this, hm']
  have hq2 : j ≤ m + 2 → (j : ℝ) / ((m : ℝ) + 1) ≤ 1 + 1/20 := fun hj => by
    have : (j : ℝ) ≤ m + 2 := by exact_mod_cast hj
    rw [div_le_iff₀ hpos]; linarith only [this, hm']
  have nb := Complex.norm_le_abs_re_add_abs_im
  have e1 : (s0 + (j : ℂ) * (1 / ((m : ℂ) + 1)) - (5/6 + 14 * Complex.I)).re =
      (j : ℝ) / ((m : ℝ) + 1) - 1/2 := by rw [Complex.sub_re, hr, c_re]; ring
  have e2 : (s0 + (j : ℂ) * (1 / ((m : ℂ) + 1)) - (5/6 + 14 * Complex.I)).im = 0 := by
    rw [Complex.sub_im, hi, c_im]; ring
  have e3 : (ρ - (s0 + (j : ℂ) * (1 / ((m : ℂ) + 1)))).re = 1/6 - (j : ℝ) / ((m : ℝ) + 1) := by
    rw [Complex.sub_re, hr, hre]; ring
  have e4 : (ρ - (s0 + (j : ℂ) * (1 / ((m : ℂ) + 1)))).im = ρ.im - 14 := by
    rw [Complex.sub_im, hi]
  have S := pt_scalar _ _ hq0 (sub_nonneg.2 him1.le) him2
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_, ?_⟩
  · refine (nb _).trans ?_
    rw [e1, e2, abs_zero, add_zero]; exact S.1 (hq1 hj)
  · refine (nb _).trans ?_
    rw [e1, e2, abs_zero, add_zero]; exact S.2.1 (hq2 hj)
  · refine (nb _).trans ?_
    rw [e3, e4]; exact S.2.2 (hq2 hj)
  · intro h0
    have := congrArg Complex.im h0
    rw [e4, Complex.zero_im] at this
    exact absurd (sub_eq_zero.1 this) (ne_of_gt him1)

noncomputable def delta_bound (E Tt c : ℂ) (M F : ℝ) (n : ℕ) (hF : 0 < F) (hc : c ≠ 0) (hM : 0 ≤ M)
    (hE : ‖E‖ ≤ 7/4 * (M * (F / (6/5) ^ n))) (hT : F / (23/20) ^ n ≤ ‖Tt‖) :
    ‖E / (c * Tt)‖ ≤ (7/4 * M / ‖c‖) * (23/24) ^ n := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have ha1 : (0:ℝ) < (6/5) ^ n := by positivity
  have ha2 : (0:ℝ) < (23/20) ^ n := by positivity
  rw [norm_div, norm_mul]
  calc ‖E‖ / (‖c‖ * ‖Tt‖) ≤ (7/4 * (M * (F / (6/5) ^ n))) / (‖c‖ * (F / (23/20) ^ n)) := by
        apply div_le_div₀ (by positivity) hE (by positivity)
        exact mul_le_mul_of_nonneg_left hT hcpos.le
    _ = (7/4 * M / ‖c‖) * ((23/20) ^ n / (6/5) ^ n) := by
        field_simp
    _ = (7/4 * M / ‖c‖) * (23/24) ^ n := by
        rw [← div_pow]; norm_num

noncomputable def two_shift (t h : ℂ) : t + ((2 : ℕ) : ℂ) * h = t + ((1 : ℕ) : ℂ) * h + h := by push_cast; ring

noncomputable def factor_out (c T E : ℂ) (hc : c ≠ 0) (hT : T ≠ 0) : -c * T + E = -c * T * (1 - E / (c * T)) := by
  linear_combination -(div_mul_cancel₀ E (mul_ne_zero hc hT))

noncomputable def z_step (ρ c EA EB h : ℂ) (n : ℕ) (hh1 : h = 1 / ((n : ℂ) + 1)) (hc : c ≠ 0)
    (hre : ρ.re = 1/2) (him1 : 14 < ρ.im) (him2 : ρ.im ≤ 14 + 1/4) (hn : 19 ≤ n)
    (hTA : T h ρ n (s0 + ((1 : ℕ) : ℂ) * h) ≠ 0) (hTB : T h ρ n (s0 + ((2 : ℕ) : ℂ) * h) ≠ 0)
    (hsA : ∑ i ∈ range (n + 1), (-1 : ℂ) ^ i * (n.choose i : ℂ) *
      (riemannZeta (s0 + ((1 : ℕ) : ℂ) * h + i * h))⁻¹ = -c * T h ρ n (s0 + ((1 : ℕ) : ℂ) * h) + EA)
    (hsB : ∑ i ∈ range (n + 1), (-1 : ℂ) ^ i * (n.choose i : ℂ) *
      (riemannZeta (s0 + ((2 : ℕ) : ℂ) * h + i * h))⁻¹ = -c * T h ρ n (s0 + ((2 : ℕ) : ℂ) * h) + EB) :
    z (n + 1) = (1 - ((ρ - s0 - h - 1) / (ρ - s0 - h)) *
      ((1 - EA / (c * T h ρ n (s0 + ((1 : ℕ) : ℂ) * h))) /
        (1 - EB / (c * T h ρ n (s0 + ((2 : ℕ) : ℂ) * h)))))⁻¹ + h + s0 := by
  have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hcast : (1 : ℂ) / ((n + 1 : ℕ) : ℂ) = h := by rw [hh1]; push_cast; rfl
  have hh : h ≠ 0 := by rw [← hcast]; exact one_div_ne_zero hn0
  have hmh : ((n + 1 : ℕ) : ℂ) * h = 1 := by rw [← hcast, mul_one_div_cancel hn0]
  have hA : altSum (n + 1) s0 = -c * T h ρ n (s0 + ((1 : ℕ) : ℂ) * h) + EA := by
    rw [altSum_eq, ← hsA]
    refine sum_congr rfl fun i _ => ?_
    rw [hh1, Nat.cast_one, one_mul]
  have hB : altSum (n + 1) (s0 + h) = -c * T h ρ n (s0 + ((2 : ℕ) : ℂ) * h) + EB := by
    rw [altSum_eq, ← hsB]
    refine sum_congr rfl fun i _ => ?_
    rw [← hh1, two_shift, Nat.cast_one, one_mul]
  have hne : ∀ i ≤ n + 2, ρ - (s0 + ((1 : ℕ) : ℂ) * h + i * h) ≠ 0 := by
    intro i hi
    have := (pt_bounds ρ hre him1 him2 n (1 + i) hn (by omega)).2.2.2
    convert this using 2; rw [hh1, Nat.cast_add, Nat.cast_one, one_mul, add_mul, one_mul, add_assoc]
  have hrat := T_ratio h ρ (s0 + ((1 : ℕ) : ℂ) * h) n hh hne
  have hTBe : T h ρ n (s0 + ((2 : ℕ) : ℂ) * h) = T h ρ n (s0 + ((1 : ℕ) : ℂ) * h + h) := by
    rw [two_shift]
  rw [hTBe] at hTB hB ⊢
  generalize T h ρ n (s0 + ((1 : ℕ) : ℂ) * h) = TA at *
  generalize T h ρ n (s0 + ((1 : ℕ) : ℂ) * h + h) = TB at *
  have hA' := factor_out c TA EA hc hTA
  have hB' := factor_out c TB EB hc hTB
  unfold z
  rw [hcast, hA, hB, hA', hB', mul_div_mul_comm, mul_div_mul_left _ _ (neg_ne_zero.2 hc), hrat, hmh,
    show ρ - (s0 + ((1 : ℕ) : ℂ) * h + 1) = ρ - s0 - h - 1 by push_cast; ring,
    show ρ - (s0 + ((1 : ℕ) : ℂ) * h) = ρ - s0 - h by push_cast; ring]

open Filter Topology in
noncomputable def tend_delta (δ : ℕ → ℂ) (K : ℝ) (hb : ∀ m, ‖δ m‖ ≤ K * (23/24) ^ (m + 19 + 1)) :
    Tendsto δ atTop (𝓝 0) := by
  apply squeeze_zero_norm hb
  have : Tendsto (fun m : ℕ => (23/24 : ℝ) ^ (m + 19 + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat (19 + 1))
  have h2 := this.const_mul K
  rw [mul_zero] at h2
  exact h2

open Filter Topology in
noncomputable def lim_core (ρ : ℂ) (Hs δA δB : ℕ → ℂ) (hv : ρ - s0 ≠ 0) (hH0 : Tendsto Hs atTop (𝓝 0))
    (hδA0 : Tendsto δA atTop (𝓝 0)) (hδB0 : Tendsto δB atTop (𝓝 0)) :
    Tendsto (fun m => (1 - ((ρ - s0 - Hs m - 1) / (ρ - s0 - Hs m)) *
      ((1 - δA m) / (1 - δB m)))⁻¹ + Hs m + s0) atTop (𝓝 ρ) := by
  have e : (1 : ℂ) - (ρ - s0 - 0 - 1) / (ρ - s0 - 0) * ((1 - 0) / (1 - 0)) = 1 / (ρ - s0) := by
    rw [sub_zero, sub_zero, div_one, mul_one, sub_div, div_self hv, sub_sub_cancel]
  have hval : (1 - ((ρ - s0 - 0 - 1) / (ρ - s0 - 0)) * ((1 - 0) / (1 - 0)))⁻¹ + 0 + s0 = ρ := by
    rw [e, one_div, inv_inv, add_zero, sub_add_cancel]
  have h1 : Tendsto (fun m => ρ - s0 - Hs m) atTop (𝓝 (ρ - s0 - 0)) :=
    tendsto_const_nhds.sub hH0
  have h2 := (h1.sub (tendsto_const_nhds (x := (1 : ℂ)))).div h1 (by rwa [sub_zero])
  have h3 := (tendsto_const_nhds (x := (1 : ℂ))).sub hδA0
  have h4 := (tendsto_const_nhds (x := (1 : ℂ))).sub hδB0
  have h5 := h3.div h4 (by rw [sub_zero]; exact one_ne_zero)
  have h6 := (tendsto_const_nhds (x := (1 : ℂ))).sub (h2.mul h5)
  have hne : (1 : ℂ) - (ρ - s0 - 0 - 1) / (ρ - s0 - 0) * ((1 - 0) / (1 - 0)) ≠ 0 := by
    rw [e]; exact div_ne_zero one_ne_zero hv
  have := ((h6.inv₀ hne).add hH0).add (tendsto_const_nhds (x := s0))
  rw [hval] at this
  exact this

open Metric in
noncomputable def key_lem (ρ c : ℂ) (g : ℂ → ℂ) (M : ℝ) (hre : ρ.re = 1/2) (him1 : 14 < ρ.im)
    (him2 : ρ.im ≤ 14 + 1/4)
    (hgc : DifferentiableOn ℂ g (closedBall (5/6 + 14 * Complex.I) (7/4)))
    (hM : ∀ z ∈ sphere (5/6 + 14 * Complex.I : ℂ) (7/4), ‖g z‖ ≤ M)
    (hdec : ∀ w ∈ ball (5/6 + 14 * Complex.I : ℂ) (9/5), w ≠ ρ → (riemannZeta w)⁻¹ = c / (w - ρ) + g w)
    (m : ℕ) (hm : 19 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    ∃ E : ℂ, ∑ i ∈ range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) *
        (riemannZeta (s0 + (k : ℂ) * (1 / ((m : ℂ) + 1)) + i * (1 / ((m : ℂ) + 1))))⁻¹ =
          -c * T (1 / ((m : ℂ) + 1)) ρ m (s0 + (k : ℂ) * (1 / ((m : ℂ) + 1))) + E ∧
      ‖E‖ ≤ 7/4 * (M * ((m.factorial : ℝ) * ‖1 / ((m : ℂ) + 1)‖ ^ m / (6/5) ^ (m + 1))) ∧
      (m.factorial : ℝ) * ‖1 / ((m : ℂ) + 1)‖ ^ m / (23/20) ^ (m + 1) ≤
        ‖T (1 / ((m : ℂ) + 1)) ρ m (s0 + (k : ℂ) * (1 / ((m : ℂ) + 1)))‖ := by
  have hpt : ∀ i : ℕ, s0 + (k : ℂ) * (1 / ((m : ℂ) + 1)) + i * (1 / ((m : ℂ) + 1)) =
      s0 + ((k + i : ℕ) : ℂ) * (1 / ((m : ℂ) + 1)) := by
    intro i; rw [Nat.cast_add, add_mul, ← add_assoc]
  have PB := fun i => pt_bounds ρ hre him1 him2 m (k + i) hm (by omega)
  apply block ρ c _ g M m (s0 + (k : ℂ) * (1 / ((m : ℂ) + 1))) (1 / ((m : ℂ) + 1)) hgc hM
  · intro i hi
    have hxU : s0 + (k : ℂ) * (1 / ((m : ℂ) + 1)) + i * (1 / ((m : ℂ) + 1)) ∈
        ball (5/6 + 14 * Complex.I : ℂ) (9/5) := by
      rw [hpt, mem_ball, dist_eq_norm]; exact lt_of_le_of_lt ((PB i).1 (by omega)) (by norm_num)
    have hxρ : s0 + (k : ℂ) * (1 / ((m : ℂ) + 1)) + i * (1 / ((m : ℂ) + 1)) ≠ ρ := by
      rw [hpt]; intro h'; exact (PB i).2.2.2 (by rw [h', sub_self])
    rw [hdec _ hxU hxρ]
  · intro i hi; rw [hpt]; exact (PB i).1 (by omega)
  · intro i hi; rw [hpt]; exact (PB i).2.1 (by omega)
  · intro i hi; rw [hpt]; exact (PB i).2.2.1 (by omega)
  · intro i hi; rw [hpt]; exact (PB i).2.2.2

noncomputable def F_pos (n : ℕ) : 0 < (n.factorial : ℝ) * ‖1 / ((n : ℂ) + 1)‖ ^ n := by
  have : (0:ℝ) < ‖1 / ((n : ℂ) + 1)‖ := norm_pos_iff.2 (one_div_ne_zero (Nat.cast_add_one_ne_zero n))
  positivity

noncomputable def T_ne (Tt : ℂ) (F : ℝ) (n : ℕ) (hF : 0 < F) (h : F / (23/20) ^ n ≤ ‖Tt‖) : Tt ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)

open Metric Filter Topology in
noncomputable def reduction (ρ : ℂ) (h0 : riemannZeta ρ = 0) (hre : ρ.re = 1/2) (him1 : 14 < ρ.im)
    (him2 : ρ.im ≤ 14 + 1/4) (hd : deriv riemannZeta ρ ≠ 0)
    (hnz : ∀ w ∈ ball (5/6 + 14 * Complex.I : ℂ) (9/5), w ≠ ρ → riemannZeta w ≠ 0) :
    Tendsto z atTop (𝓝 ρ) := by
  have hζ : DifferentiableOn ℂ riemannZeta (ball (5/6 + 14 * Complex.I : ℂ) (9/5)) := by
    intro w hw
    apply (differentiableAt_riemannZeta _).differentiableWithinAt
    rintro rfl
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := Complex.abs_im_le_norm ((1:ℂ) - (5/6 + 14 * Complex.I))
    rw [Complex.sub_im, Complex.one_im, c_im, zero_sub, abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 14)] at h1
    linarith only [h1, hw]
  have hρU : ρ ∈ ball (5/6 + 14 * Complex.I : ℂ) (9/5) := by
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [Complex.sub_re, Complex.sub_im, hre, c_re, c_im,
      abs_of_nonneg (by linarith only [him1] : (0:ℝ) ≤ ρ.im - 14),
      show (1/2 : ℝ) - 5/6 = -(1/3) by norm_num, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
    linarith only [him2]
  obtain ⟨g, hg, hdec⟩ := decomp riemannZeta _ isOpen_ball hζ ρ hρU h0 hd hnz
  have hc : (deriv riemannZeta ρ)⁻¹ ≠ 0 := inv_ne_zero hd
  have hgc : DifferentiableOn ℂ g (closedBall (5/6 + 14 * Complex.I : ℂ) (7/4)) :=
    hg.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨M, hM⟩ := (isCompact_sphere (5/6 + 14 * Complex.I : ℂ) (7/4)).exists_bound_of_continuousOn
    (hgc.continuousOn.mono sphere_subset_closedBall)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _)
    (hM ((5/6 + 14 * Complex.I : ℂ) + (7/4 : ℝ)) (by simp [mem_sphere, dist_eq_norm]))
  have kA := fun m : ℕ => key_lem ρ _ g M hre him1 him2 hgc hM hdec (m + 19) (by omega) 1 le_rfl (by norm_num)
  have kB := fun m : ℕ => key_lem ρ _ g M hre him1 him2 hgc hM hdec (m + 19) (by omega) 2 (by norm_num) le_rfl
  choose EA hEA using kA
  choose EB hEB using kB
  have hv : ρ - s0 ≠ 0 := by
    intro h'; have := congrArg Complex.im h'
    rw [Complex.sub_im, s0_im, Complex.zero_im] at this; linarith only [this, him1]
  have hH0 : Tendsto (fun m : ℕ => 1 / (((m + 19 : ℕ) : ℂ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 19)
  have hlim := lim_core ρ (fun m : ℕ => 1 / (((m + 19 : ℕ) : ℂ) + 1))
    (fun m => EA m / ((deriv riemannZeta ρ)⁻¹ * T (1 / (((m + 19 : ℕ) : ℂ) + 1)) ρ (m + 19)
      (s0 + ((1 : ℕ) : ℂ) * (1 / (((m + 19 : ℕ) : ℂ) + 1)))))
    (fun m => EB m / ((deriv riemannZeta ρ)⁻¹ * T (1 / (((m + 19 : ℕ) : ℂ) + 1)) ρ (m + 19)
      (s0 + ((2 : ℕ) : ℂ) * (1 / (((m + 19 : ℕ) : ℂ) + 1)))))
    hv hH0
    (tend_delta _ _ fun m => delta_bound _ _ _ M _ (m + 19 + 1) (F_pos _) hc hM0 (hEA m).2.1 (hEA m).2.2)
    (tend_delta _ _ fun m => delta_bound _ _ _ M _ (m + 19 + 1) (F_pos _) hc hM0 (hEB m).2.1 (hEB m).2.2)
  have hz := fun m : ℕ => (z_step ρ _ (EA m) (EB m) _ (m + 19) rfl hc hre him1 him2 (by omega)
    (T_ne _ _ _ (F_pos _) (hEA m).2.2) (T_ne _ _ _ (F_pos _) (hEB m).2.2) (hEA m).1 (hEB m).1).symm
  exact (tendsto_add_atTop_iff_nat 20).1 (hlim.congr hz)

open Metric Filter Topology ComplexConjugate

noncomputable def fa_sym (s : ℂ) (him : s.im ≠ 0) (hz : riemannZeta s = 0) :
    riemannZeta (1 - conj s) = 0 := by
  have h1 : ∀ n : ℕ, s ≠ -n := fun n h => him (by rw [h]; simp)
  have h2 : s ≠ 1 := fun h => him (by rw [h]; simp)
  have h3 := riemannZeta_one_sub h1 h2
  rw [hz, mul_zero] at h3
  have : 1 - conj s = conj (1 - s) := by simp [map_sub]
  rw [this, riemannZeta_conj, h3, map_zero]

noncomputable def fa_lip (c0 : ℂ) (r0 : ℝ) (L : ℂ) (k : ℝ)
    (hder : ∀ w ∈ closedBall c0 r0, DifferentiableAt ℂ riemannZeta w ∧ ‖deriv riemannZeta w - L‖ ≤ k * ‖L‖)
    (a : ℂ) (ha : a ∈ closedBall c0 r0) (b : ℂ) (hb : b ∈ closedBall c0 r0) :
    (1 - k) * ‖L‖ * ‖b - a‖ ≤ ‖riemannZeta b - riemannZeta a‖ := by
  have hg : ‖(riemannZeta b - L * b) - (riemannZeta a - L * a)‖ ≤ k * ‖L‖ * ‖b - a‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => riemannZeta w - L * w)
      (fun x hx => ((hder x hx).1.sub ((differentiableAt_id).const_mul L))) (fun x hx => ?_)
      (convex_closedBall c0 r0) ha hb
    have hd := (hder x hx).1
    have : deriv (fun w => riemannZeta w - L * w) x = deriv riemannZeta x - L := by
      have h2 : HasDerivAt (fun w => L * w) L x := by
        simpa using (hasDerivAt_id x).const_mul L
      exact (hd.hasDerivAt.sub h2).deriv
    rw [this]; exact (hder x hx).2
  have e : riemannZeta b - riemannZeta a
      = L * (b - a) + ((riemannZeta b - L * b) - (riemannZeta a - L * a)) := by ring
  have t := norm_sub_norm_le (L * (b - a)) (-((riemannZeta b - L * b) - (riemannZeta a - L * a)))
  rw [norm_neg, sub_neg_eq_add, ← e, norm_mul] at t
  linarith only [t, hg]

noncomputable def fa_inj (D : Set ℂ) (q : ℝ) (hq : 0 < q)
    (key : ∀ a ∈ D, ∀ b ∈ D, q * ‖b - a‖ ≤ ‖riemannZeta b - riemannZeta a‖)
    (a : ℂ) (ha : a ∈ D) (b : ℂ) (hb : b ∈ D) (h : riemannZeta b = riemannZeta a) : b = a := by
  have := key a ha b hb
  rw [h, sub_self, norm_zero] at this
  have : ‖b - a‖ ≤ 0 := le_of_mul_le_mul_left (by rwa [mul_zero]) hq
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

noncomputable def fa_exists (c0 : ℂ) (r0 q : ℝ) (hr0 : 0 < r0)
    (hdiff : ∀ w ∈ closedBall c0 r0, DifferentiableAt ℂ riemannZeta w)
    (key : ∀ a ∈ closedBall c0 r0, ∀ b ∈ closedBall c0 r0,
      q * ‖b - a‖ ≤ ‖riemannZeta b - riemannZeta a‖)
    (inj : ∀ a ∈ closedBall c0 r0, ∀ b ∈ closedBall c0 r0, riemannZeta b = riemannZeta a → b = a)
    (hval : ‖riemannZeta c0‖ < q * r0 / 2) :
    ∃ ρ ∈ closedBall c0 r0, riemannZeta ρ = 0 := by
  have hc0D : c0 ∈ closedBall c0 r0 := mem_closedBall_self hr0.le
  have hd : DiffContOnCl ℂ riemannZeta (ball c0 r0) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c0 hr0.ne']
    intro x hx; exact (hdiff x hx).differentiableWithinAt
  have hsph : ∀ z ∈ sphere c0 r0, q * r0 ≤ ‖riemannZeta z - riemannZeta c0‖ := by
    intro z hz
    have := key c0 hc0D z (sphere_subset_closedBall hz)
    rw [mem_sphere, dist_eq_norm] at hz
    rwa [hz] at this
  have hfreq : ∃ᶠ z in 𝓝 c0, riemannZeta z ≠ riemannZeta c0 := by
    by_contra hc
    rw [not_frequently] at hc
    have h2 : ∀ᶠ z in 𝓝 c0, z ∈ ball c0 r0 := ball_mem_nhds c0 hr0
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (hc.and h2)
    set m := min (ε / 2) (r0 / 2)
    have hm : 0 < m := lt_min (half_pos hε) (half_pos hr0)
    have hdist : dist (c0 + (m : ℂ)) c0 = m := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    have := hε' (show dist (c0 + (m : ℂ)) c0 < ε by rw [hdist]; exact (min_le_left _ _).trans_lt (half_lt_self hε))
    have hb : c0 + (m : ℂ) ∈ closedBall c0 r0 := by
      rw [mem_closedBall, hdist]; exact (min_le_right _ _).trans (half_lt_self hr0).le
    have e := inj c0 hc0D _ hb (not_not.1 this.1)
    have : (m : ℂ) = 0 := by simpa using e
    exact hm.ne' (by exact_mod_cast this)
  have hsub := hd.ball_subset_image_closedBall hr0 hsph hfreq
  have h0mem : (0 : ℂ) ∈ ball (riemannZeta c0) (q * r0 / 2) := by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; exact hval
  obtain ⟨ρ, hρD, hρ0⟩ := hsub h0mem
  exact ⟨ρ, hρD, hρ0⟩

noncomputable def fa_nz (ρ : ℂ)
    (H : ∀ v : ℂ, 1/2 ≤ v.re → v.re ≤ 1 → 97/8 ≤ v.im → v.im ≤ 127/8 → v ≠ ρ → riemannZeta v ≠ 0)
    (hre : ρ.re = 1/2) :
    ∀ w ∈ ball (5/6 + 14 * Complex.I : ℂ) (9/5), w ≠ ρ → riemannZeta w ≠ 0 := by
  intro w hw hwρ
  rw [mem_ball, dist_eq_norm] at hw
  have hi0 := Complex.abs_im_le_norm (w - (5/6 + 14 * Complex.I))
  rw [Complex.sub_im, c_im] at hi0
  have hi : |w.im - 14| < 9/5 := lt_of_le_of_lt hi0 hw
  have hi1 : 97/8 ≤ w.im := by linarith only [(abs_lt.1 hi).1]
  have hi2 : w.im ≤ 127/8 := by linarith only [(abs_lt.1 hi).2]
  have hcr : (1 - conj w).re = 1 - w.re := by rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
  have hci : (1 - conj w).im = w.im := by
    rw [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
  rcases le_or_gt 1 w.re with h | h
  · exact riemannZeta_ne_zero_of_one_le_re h
  rcases le_or_gt (1/2) w.re with h' | h'
  · exact H w h' h.le hi1 hi2 hwρ
  · intro hz
    have hz' := fa_sym w (lt_of_lt_of_le (by norm_num) hi1).ne' hz
    rcases le_or_gt w.re 0 with h0 | h0
    · exact riemannZeta_ne_zero_of_one_le_re (by rw [hcr]; linarith only [h0]) hz'
    · refine H (1 - conj w) (by rw [hcr]; linarith only [h']) (by rw [hcr]; linarith only [h0])
        (by rw [hci]; exact hi1) (by rw [hci]; exact hi2) ?_ hz'
      intro he
      have := congrArg Complex.re he
      rw [hcr, hre] at this; linarith only [this, h']

noncomputable def final_assembly (c0 : ℂ) (r0 : ℝ) (hr0 : 0 < r0) (hc0re : c0.re = 1/2)
    (hc0im1 : 14 + r0 < c0.im) (hc0im2 : c0.im + r0 ≤ 14 + 1/4)
    (L : ℂ) (k : ℝ) (hk : k < 1)
    (hder : ∀ w ∈ Metric.closedBall c0 r0, DifferentiableAt ℂ riemannZeta w ∧ ‖deriv riemannZeta w - L‖ ≤ k * ‖L‖)
    (hval : ‖riemannZeta c0‖ < (1 - k) * ‖L‖ * r0 / 2)
    (hcover : ∀ w : ℂ, 1/2 ≤ w.re → w.re ≤ 1 → 97/8 ≤ w.im → w.im ≤ 127/8 → r0 < dist w c0 → riemannZeta w ≠ 0) :
    ∃ Lim : ℂ, Filter.Tendsto OMA.S_mo_375886.z Filter.atTop (nhds Lim) ∧ Lim.re = 1/2 := by
  have hL : 0 < ‖L‖ := norm_pos_iff.2 fun hL0 => by
    rw [hL0, norm_zero, mul_zero, zero_mul, zero_div] at hval; exact absurd hval (not_lt.2 (norm_nonneg _))
  have hpos : 0 < (1 - k) * ‖L‖ := mul_pos (sub_pos.2 hk) hL
  have key := fa_lip c0 r0 L k hder
  have inj := fa_inj _ _ hpos key
  obtain ⟨ρ, hρD, hρ0⟩ := fa_exists c0 r0 _ hr0 (fun w hw => (hder w hw).1) key inj hval
  have hρim : |ρ.im - c0.im| ≤ r0 := by
    have := Complex.abs_im_le_norm (ρ - c0); rw [Complex.sub_im] at this
    have h2 : ‖ρ - c0‖ ≤ r0 := by rw [← dist_eq_norm]; exact hρD
    linarith only [this, h2]
  have him1 : 14 < ρ.im := by have := (abs_le.1 hρim).1; linarith only [this, hc0im1]
  have him2 : ρ.im ≤ 14 + 1/4 := by have := (abs_le.1 hρim).2; linarith only [this, hc0im2]
  have hderρ : deriv riemannZeta ρ ≠ 0 := by
    intro h
    have := (hder ρ hρD).2
    rw [h, zero_sub, norm_neg] at this
    have h3 := mul_lt_mul_of_pos_right hk hL
    linarith only [this, h3]
  have hc0sym : 1 - conj c0 = c0 := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.conj_re, hc0re]; norm_num
    · rw [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
  have symD : 1 - conj ρ ∈ closedBall c0 r0 := by
    rw [mem_closedBall, dist_eq_norm] at hρD ⊢
    have : 1 - conj ρ - c0 = conj (c0 - ρ) := by
      conv_lhs => rw [← hc0sym]
      rw [map_sub]; ring
    rw [this, Complex.norm_conj, norm_sub_rev]; exact hρD
  have hre : ρ.re = 1/2 := by
    have hz' := fa_sym ρ (lt_trans (by norm_num) him1).ne' hρ0
    have := inj ρ hρD _ symD (by rw [hz', hρ0])
    have hr := congrArg Complex.re this
    rw [Complex.sub_re, Complex.one_re, Complex.conj_re] at hr; linarith only [hr]
  have H : ∀ v : ℂ, 1/2 ≤ v.re → v.re ≤ 1 → 97/8 ≤ v.im → v.im ≤ 127/8 → v ≠ ρ →
      riemannZeta v ≠ 0 := by
    intro v h1 h2 h3 h4 hv
    by_cases hd : dist v c0 ≤ r0
    · intro hz
      exact hv (inj ρ hρD v hd (by rw [hz, hρ0]))
    · exact hcover v h1 h2 h3 h4 (lt_of_not_ge hd)
  exact ⟨ρ, reduction ρ hρ0 hre him1 him2 hderρ (fa_nz ρ H hre), hre⟩

noncomputable def main_aux : ∃ Lim : ℂ, Filter.Tendsto OMA.S_mo_375886.z Filter.atTop (nhds Lim) ∧ Lim.re = 1 / 2 := by
  obtain ⟨_, hB, _⟩ := c0_nums
  have hL : (0:ℝ) < ‖Bt c0C‖ := by linarith
  have hk : (436 / 1000) / ‖Bt c0C‖ < 1 := by rw [div_lt_one hL]; linarith
  have hkL : (436 / 1000) / ‖Bt c0C‖ * ‖Bt c0C‖ = 436 / 1000 := div_mul_cancel₀ _ hL.ne'
  refine final_assembly c0C (1 / 625) (by norm_num) c0C_re (by rw [c0C_im]; norm_num) (by rw [c0C_im]; norm_num)
    (Bt c0C) ((436 / 1000) / ‖Bt c0C‖) hk ?_ ?_ ?_
  · intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [hkL]
    exact hder0 w hw
  · have e : (1 - (436 / 1000) / ‖Bt c0C‖) * ‖Bt c0C‖ = ‖Bt c0C‖ - 436 / 1000 := by
      rw [sub_mul, one_mul, hkL]
    rw [e]
    have := hval0
    linarith only [this, hB]
  · intro w h1 h2 h3 h4 hd
    rcases rect_cov w h1 h2 h3 h4 with h | h
    · exact h
    · exact annulus0 w h1 h2 h3 h4 hd h

end OMA.Aux375886

theorem OMA.solution : type_of% @OMA.S_mo_375886.main := OMA.Aux375886.main_aux
