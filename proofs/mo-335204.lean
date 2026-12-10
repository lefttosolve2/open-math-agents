import OMAStatements.S_mo_335204
open Finset MeasureTheory Set OMA.S_mo_335204

namespace OMA_Helpers

private theorem q0 (t : ℝ) :
    density t = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2) / 2) := by
  simp [density, ProbabilityTheory.gaussianPDFReal_def]

private theorem q1 (t : ℝ) : density (-t) = density t := by
  simp only [q0, neg_sq]

private theorem q2 (t : ℝ) : 0 < density t :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero

private theorem q3 : Integrable density :=
  ProbabilityTheory.integrable_gaussianPDFReal 0 1

private theorem q4 (t : ℝ) : HasDerivAt density (-t * density t) t := by
  rw [show density = _ from funext q0]
  have h := ((((hasDerivAt_id t).pow 2).neg.div_const 2).exp).const_mul
    (1 / Real.sqrt (2 * Real.pi))
  refine h.congr_deriv ?_
  change (1 / Real.sqrt (2 * Real.pi)) *
      (Real.exp (-(t ^ 2) / 2) * (-(2 * t ^ (2 - 1) * 1) / 2)) = _
  norm_num
  ring

private theorem q5 (t : ℝ) : cdf (-t) = 1 - cdf t := by
  have href : cdf (-t) = ∫ z in Ioi t, density z := by
    simpa only [cdf, q1, neg_neg] using integral_comp_neg_Iic (-t) density
  have htotal := intervalIntegral.integral_Iic_add_Ioi (b := t)
    q3.integrableOn q3.integrableOn
  have hnorm : (∫ z, density z) = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [href]
  change cdf t + (∫ z in Ioi t, density z) = (∫ z, density z) at htotal
  linarith

private theorem q6 (t : ℝ) : 0 < cdf t := by
  unfold cdf
  apply (integral_pos_iff_support_of_nonneg (fun z => (q2 z).le)
    q3.integrableOn).2
  have hs : Function.support density = univ := by
    ext z
    simp [Function.mem_support, (q2 z).ne']
  rw [hs, Measure.restrict_apply_univ, Real.volume_Iic]
  exact ENNReal.zero_lt_top

private theorem q7 (t : ℝ) : HasDerivAt cdf (density t) t := by
  have hc : Continuous density := by
    rw [show density = _ from funext q0]
    fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right
    (q3.intervalIntegrable (a := 0) (b := t))
    q3.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : cdf = fun y => (∫ z in (0 : ℝ)..y, density z) + cdf 0 := by
    funext y
    exact (sub_eq_iff_eq_add).mp
      (intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := y)
        q3.integrableOn q3.integrableOn)
  rw [he]
  exact h.add_const _

private theorem q8 (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, f (max i j)) =
      ∑ j ∈ range m, (2 * (j : ℝ) + 1) * f j := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (f := fun i => ∑ j ∈ range (n+1), f (max i j)),
      sum_range_succ (f := fun j => (2 * (j : ℝ) + 1) * f j)]
    have h₁ : (∑ i ∈ range n, ∑ j ∈ range (n+1), f (max i j)) =
        ∑ i ∈ range n, ((∑ j ∈ range n, f (max i j)) + f n) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_range_succ, max_eq_right (Nat.le_of_lt (mem_range.mp hi))]
    have h₂ : (∑ j ∈ range (n+1), f (max n j)) = ((n : ℝ) + 1) * f n := by
      calc
        _ = ∑ j ∈ range (n+1), f n := by
          apply sum_congr rfl
          intro j hj
          rw [max_eq_left (show j ≤ n by have := mem_range.mp hj; omega)]
        _ = _ := by simp [nsmul_eq_mul]
    rw [h₁, sum_add_distrib, ih, h₂]
    simp [nsmul_eq_mul]
    ring

private theorem q9 (m : ℕ) (x : ℝ) :
    pairSum m x = ((m : ℝ) / 2) ^ 2 +
      2 * ∑ j ∈ range m, offset m j * cdf (-(offset m j * x)) := by
  let q : ℕ → ℝ := fun j => cdf (-(offset m j * x))
  have href : (∑ j ∈ range m, q j) = ∑ j ∈ range m, (1 - q j) := by
    calc
      _ = ∑ j ∈ range m, q (m - 1 - j) := (sum_range_reflect q m).symm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have ho : offset m (m - 1 - j) = -offset m j := by
          unfold offset
          rw [Nat.cast_sub (show j ≤ m - 1 by omega),
            Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
          ring
        dsimp [q]
        rw [ho, neg_mul, neg_neg]
        linarith [q5 (offset m j * x)]
  have hq : (∑ j ∈ range m, q j) = (m : ℝ) / 2 := by
    rw [sum_sub_distrib] at href
    simp at href
    linarith
  have hp (i j : ℕ) :
      cdf (-(offset m (max i j) * x)) * cdf (offset m (min i j) * x) =
        q (max i j) - q i * q j := by
    have hc : cdf (offset m (min i j) * x) = 1 - q (min i j) := by
      dsimp [q]
      linarith [q5 (offset m (min i j) * x)]
    rw [hc]
    change q (max i j) * (1 - q (min i j)) = _
    rcases le_total i j with hij | hji
    · rw [max_eq_right hij, min_eq_left hij]
      ring
    · rw [max_eq_left hji, min_eq_right hji]
      ring
  have hw : (∑ j ∈ range m, (2 * (j : ℝ) + 1) * q j) =
      (m : ℝ) * (∑ j ∈ range m, q j) +
      2 * ∑ j ∈ range m, offset m j * q j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold offset
    ring
  change pairSum m x = ((m : ℝ) / 2) ^ 2 + 2 * ∑ j ∈ range m, offset m j * q j
  unfold pairSum
  simp_rw [hp, sum_sub_distrib]
  rw [q8, ← sum_mul_sum, hw, hq]
  ring

private noncomputable def qa (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, offset m j ^ 2 * density (offset m j * x)

private theorem qb (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    0 < densitySum m x := by
  apply sum_pos (fun j _ => q2 _)
  exact ⟨0, mem_range.mpr (by omega)⟩

private theorem qc (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    0 < pairSum m x := by
  have hn : (range m).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  apply sum_pos _ hn
  intro i _
  exact sum_pos (fun j _ => mul_pos (q6 _) (q6 _)) hn

private theorem qd (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    0 < qa m x := by
  have hc : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have ho : offset m 0 < 0 := by
    unfold offset
    simp
    linarith
  apply sum_pos'
  · intro j _
    exact mul_nonneg (sq_nonneg _) (q2 _).le
  · exact ⟨0, mem_range.mpr (by omega),
      mul_pos (sq_pos_of_ne_zero ho.ne) (q2 _)⟩

private theorem qe (a x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y) a x := by
  simpa using (hasDerivAt_id x).const_mul a

private theorem qf (m : ℕ) (x : ℝ) :
    HasDerivAt (densitySum m) (-x * qa m x) x := by
  unfold qa
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  apply ((q4 _).comp x (qe (offset m j) x)).congr_deriv
  ring

private theorem qg (m : ℕ) (x : ℝ) :
    HasDerivAt (pairSum m) (-2 * qa m x) x := by
  have hs : HasDerivAt (fun y => ∑ j ∈ range m, offset m j * cdf (-(offset m j * y)))
      (-qa m x) x := by
    unfold qa
    rw [← neg_one_mul, mul_sum]
    apply HasDerivAt.fun_sum
    intro j _
    apply (((q7 _).comp x (qe (offset m j) x).neg).const_mul
      (offset m j)).congr_deriv
    change offset m j * (density (-(offset m j * x)) * (-offset m j)) = _
    rw [q1]
    ring
  rw [show pairSum m = _ from funext (q9 m)]
  exact ((hs.const_mul 2).const_add _).congr_deriv (by ring)

private theorem qh (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    HasDerivAt (ratio m)
      (2 * densitySum m x * qa m x * (densitySum m x - x * pairSum m x) /
        (pairSum m x) ^ 2) x := by
  exact (((qf m x).pow 2).div (qg m x)
    (qc m hm x).ne').congr_deriv (by
      simp only [Pi.pow_apply]
      ring)

private theorem stationary (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    deriv (ratio m) x = 0 ↔ densitySum m x = x * pairSum m x := by
  rw [(qh m hm x).deriv, div_eq_zero_iff]
  simp [(qb m hm x).ne', (qc m hm x).ne',
    (qd m hm x).ne', sub_eq_zero]

private theorem qi (m : ℕ) (g x : ℝ) :
    HasDerivAt (distortion m g) (2 * g * (x - g) * qa m x) x := by
  exact ((((qf m x).const_mul (2 * g)).const_sub 1).add
    ((qg m x).const_mul (g ^ 2))).congr_deriv (by ring)

private theorem qj (m : ℕ) (hm : 2 ≤ m) (g x : ℝ) (hg : 0 < g) :
    distortion m g g ≤ distortion m g x := by
  have hc : Continuous (distortion m g) :=
    continuous_iff_continuousAt.mpr fun y => (qi m g y).continuousAt
  rcases lt_trichotomy x g with h | rfl | h
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (distortion m g)
      (fun y => 2 * g * (y - g) * qa m y) h hc.continuousOn
      (fun y _ => qi m g y)
    have hsign : 2 * g * (t - g) * qa m t ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht.2.le))
        (qd m hm t).le
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    have hsub := mul_nonpos_of_nonpos_of_nonneg hsign (sub_nonneg.mpr h.le)
    linarith
  · exact le_rfl
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (distortion m g)
      (fun y => 2 * g * (y - g) * qa m y) h hc.continuousOn
      (fun y _ => qi m g y)
    have hsign : 0 ≤ 2 * g * (t - g) * qa m t := by
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1.le))
        (qd m hm t).le
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    have hsub := mul_nonneg hsign (sub_nonneg.mpr h.le)
    linarith

private theorem qk (m : ℕ) (hm : 2 ≤ m) (g x : ℝ) :
    distortion m g x = 1 - ratio m x +
      pairSum m x * (g - densitySum m x / pairSum m x) ^ 2 := by
  unfold distortion ratio
  field_simp [(qc m hm x).ne']
  ring

private theorem ql (m : ℕ) (hm : 2 ≤ m) (g x : ℝ) :
    1 - ratio m x ≤ distortion m g x := by
  rw [qk m hm]
  exact le_add_of_nonneg_right (mul_nonneg (qc m hm x).le (sq_nonneg _))

private theorem qm (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx : 0 < x)
    (h : ∀ y : ℝ, 0 < y → ratio m y ≤ ratio m x) :
    distortion m x x = 1 - ratio m x := by
  have hmax : IsMaxOn (ratio m) (Ioi 0) x := by
    intro y hy
    exact h y hy
  have hs := (stationary m hm x).mp (hmax.isLocalMax (isOpen_Ioi.mem_nhds hx)).deriv_eq_zero
  have he : x = densitySum m x / pairSum m x :=
    (eq_div_iff (qc m hm x).ne').mpr hs.symm
  rw [qk m hm, show x - densitySum m x / pairSum m x = 0 from sub_eq_zero.mpr he]
  ring

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_335204.main := by
  intro m hm x hx
  refine ⟨q9 m x, stationary m hm x, fun g hg => qj m hm g x hg,
    ?_, qm m hm x hx⟩
  constructor
  · intro h y hy
    rw [qm m hm x hx h]
    exact (sub_le_sub_left (h y hy) 1).trans (ql m hm y y)
  · intro h y hy
    let g := densitySum m y / pairSum m y
    have hg : 0 < g := div_pos (qb m hm y) (qc m hm y)
    have he : distortion m g y = 1 - ratio m y := by
      rw [qk m hm]
      simp [g]
    have hle := (ql m hm x x).trans
      ((h g hg).trans ((qj m hm g y hg).trans_eq he))
    linarith
