import OMAStatements.S_mo_487221
import Mathlib

open scoped Real Topology BigOperators FourierTransform
open Real MeasureTheory Filter Set Asymptotics

namespace OMA.S_mo_487221

section Helpers

private lemma exp_neg_mul_rpow_summable_nat {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < y) (c : ℝ)
    (hc : 0 ≤ c) :
    Summable fun i : ℕ => Real.exp (-y * ((i : ℝ) + c) ^ x) := by
  have h1 : Summable fun i : ℕ => (Real.exp (-y)) ^ i :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) ?_ (h1.mul_left 1)
  intro i
  rw [one_mul, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [Nat.cast_zero, zero_mul, zero_add]
    have hnn : 0 ≤ c ^ x := Real.rpow_nonneg hc x
    nlinarith
  · have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi)
    have hbase : (i : ℝ) ≤ (i : ℝ) + c := by linarith
    have hpow : (i : ℝ) ≤ ((i : ℝ) + c) ^ x := by
      calc (i : ℝ) = (i : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((i : ℝ) + c) ^ (1 : ℝ) := by simpa using hbase
        _ ≤ ((i : ℝ) + c) ^ x := Real.rpow_le_rpow_of_exponent_le (by linarith) hx
    nlinarith

/-! ### Case 1: `5 / 2 ≤ x` (explicit witness `y = 2`) -/

private lemma case_large_x {x : ℝ} (hx : (5 : ℝ) / 2 ≤ x) :
    B x 2 + 1 / 2 < A x 2 := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hsumA : Summable fun i : ℕ => Real.exp (-2 * ((i : ℝ) + 1 / 2) ^ x) :=
    exp_neg_mul_rpow_summable_nat hx1 (by norm_num) (1 / 2) (by norm_num)
  have hsumB : Summable fun i : ℕ => Real.exp (-2 * ((i : ℝ) + 1) ^ x) :=
    exp_neg_mul_rpow_summable_nat hx1 (by norm_num) 1 (by norm_num)
  have hA_ge : Real.exp (-2 * (1 / 2 : ℝ) ^ x) ≤ A x 2 := by
    have h0 := hsumA.le_tsum (0 : ℕ) (fun i _ => (Real.exp_pos _).le)
    simpa [A] using h0
  have hhalf_pow : (1 / 2 : ℝ) ^ x ≤ 3 / 16 := by
    have h1 : (1 / 2 : ℝ) ^ x ≤ (1 / 2 : ℝ) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hx
    have h2 : ((1 / 2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 < (3 / 16 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have h3 : (1 / 2 : ℝ) ^ ((5 : ℝ) / 2) < 3 / 16 := by
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ((5 : ℝ) / 2)]
    linarith
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hA_lb : (2 : ℝ) / 3 < A x 2 := by
    have hexp_pow : (Real.exp (3 / 8 : ℝ)) ^ 8 < (3 / 2 : ℝ) ^ 8 := by
      rw [← Real.exp_nat_mul]
      have h3 : Real.exp ((8 : ℕ) * (3 / 8 : ℝ)) = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [h3]
      have : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      norm_num at this ⊢
      linarith
    have hexp_lt : Real.exp (3 / 8 : ℝ) < 3 / 2 := by
      by_contra h
      push Not at h
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) h 8
      linarith
    have hneg : (2 : ℝ) / 3 < Real.exp (-(3 / 8 : ℝ)) := by
      rw [Real.exp_neg]
      have hp : 0 < Real.exp (3 / 8 : ℝ) := Real.exp_pos _
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
      have : 2 < 3 * (Real.exp (3 / 8 : ℝ))⁻¹ := by
        rw [lt_mul_inv_iff₀ hp]; linarith
      linarith
    have hmon : Real.exp (-(3 / 8 : ℝ)) ≤ Real.exp (-2 * (1 / 2 : ℝ) ^ x) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hB_split : B x 2 = Real.exp (-2) + ∑' i : ℕ, Real.exp (-2 * ((i + 1 : ℕ) + 1 : ℝ) ^ x) := by
    unfold B
    rw [hsumB.tsum_eq_zero_add]
    simp
  have hB0 : Real.exp (-2 : ℝ) < 1 / 7 := by
    rw [Real.exp_neg]
    have he2 : (7 : ℝ) < Real.exp 2 := by
      have : (2.71 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at this
      norm_num at this ⊢
      linarith
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 7)]
    norm_num
    linarith
  have hB_tail_le : ∑' i : ℕ, Real.exp (-2 * ((i + 1 : ℕ) + 1 : ℝ) ^ x) ≤
      ∑' i : ℕ, (1 / 49 : ℝ) ^ 2 * (1 / 49 : ℝ) ^ i := by
    have hsum_tail : Summable fun i : ℕ => Real.exp (-2 * ((i + 1 : ℕ) + 1 : ℝ) ^ x) := by
      have := hsumB.comp_injective Nat.succ_injective
      simpa [Function.comp_def, Nat.cast_succ] using this
    have hsum_geom : Summable fun i : ℕ => (1 / 49 : ℝ) ^ 2 * (1 / 49 : ℝ) ^ i :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hsum_tail.tsum_le_tsum (fun i => ?_) hsum_geom
    have hge2 : (2 : ℝ) ≤ ((i + 1 : ℕ) + 1 : ℝ) := by
      push_cast; linarith
    have hpow : 2 * ((i + 1 : ℕ) + 1 : ℝ) ≤ ((i + 1 : ℕ) + 1 : ℝ) ^ x := by
      have hsq : ((i + 1 : ℕ) + 1 : ℝ) ^ (2 : ℝ) ≤ ((i + 1 : ℕ) + 1 : ℝ) ^ x :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_two] at hsq
      nlinarith
    have hexp_le : Real.exp (-2 * ((i + 1 : ℕ) + 1 : ℝ) ^ x) ≤
        (Real.exp (-4 : ℝ)) ^ (i + 2) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast at hpow ⊢
      nlinarith
    have he4 : Real.exp (-4 : ℝ) ≤ 1 / 49 := by
      have hsq : Real.exp (-4 : ℝ) = (Real.exp (-2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos (-2 : ℝ)]
    have hpow_le : (Real.exp (-4 : ℝ)) ^ (i + 2) ≤ (1 / 49 : ℝ) ^ (i + 2) :=
      pow_le_pow_left₀ (Real.exp_pos _).le he4 (i + 2)
    calc Real.exp (-2 * ((i + 1 : ℕ) + 1 : ℝ) ^ x)
        ≤ (1 / 49 : ℝ) ^ (i + 2) := hexp_le.trans hpow_le
      _ = (1 / 49 : ℝ) ^ 2 * (1 / 49 : ℝ) ^ i := by rw [pow_add, mul_comm]
  have hgeom_val : ∑' i : ℕ, (1 / 49 : ℝ) ^ 2 * (1 / 49 : ℝ) ^ i = 1 / 2352 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

/-! ### Case 2: `2 < x < 5 / 2` (Poisson summation + 5-step IBP) -/

private lemma hasDerivAt_rpow_mul_exp (x α p s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ p * Real.exp (-α * t ^ x))
      ((p * s ^ (p - 1) - α * x * s ^ (p + x - 1)) * Real.exp (-α * s ^ x)) s := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ p) (p * s ^ (p - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have h2 : HasDerivAt (fun t : ℝ => t ^ x) (x * s ^ (x - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (-α * t ^ x))
      (Real.exp (-α * s ^ x) * (-α * (x * s ^ (x - 1)))) s :=
    (h2.const_mul (-α)).exp
  refine (h1.mul h3).congr_deriv ?_
  have hpow : s ^ p * s ^ (x - 1) = s ^ (p + x - 1) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  rw [← hpow]
  ring

private lemma tendsto_rpow_mul_exp_atTop {x α : ℝ} (hx : 1 < x) (hα : 0 < α) (p : ℝ) :
    Tendsto (fun s : ℝ => s ^ p * Real.exp (-α * s ^ x)) atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_rpow_isLittleO_exp_neg p hx hα
  have h0 : Tendsto (fun s : ℝ => Real.exp (-(1 / 2) * s)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
  have hmul : Tendsto (fun s : ℝ =>
      (s ^ p * Real.exp (-α * s ^ x) / Real.exp (-(1 / 2) * s)) * Real.exp (-(1 / 2) * s))
      atTop (𝓝 (0 * 0)) :=
    ho.tendsto_div_nhds_zero.mul h0
  rw [mul_zero] at hmul
  exact hmul.congr (fun s => div_mul_cancel₀ _ (Real.exp_pos _).ne')

private lemma tendsto_rpow_mul_exp_mul_trig_atTop {x α : ℝ} (hx : 1 < x) (hα : 0 < α)
    (p : ℝ) {g : ℝ → ℝ} (hg : ∀ s, |g s| ≤ 1) :
    Tendsto (fun s : ℝ => (s ^ p * Real.exp (-α * s ^ x)) * g s) atTop (𝓝 0) := by
  have ht := tendsto_rpow_mul_exp_atTop hx hα p
  refine squeeze_zero_norm (fun s => ?_) (by simpa using ht.norm)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |s ^ p| * Real.exp (-α * s ^ x) * |g s|
      ≤ |s ^ p| * Real.exp (-α * s ^ x) * 1 :=
        mul_le_mul_of_nonneg_left (hg s) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ = |s ^ p| * Real.exp (-(α * s ^ x)) := by rw [mul_one, neg_mul]

private lemma integrableOn_rpow_mul_exp_mul_trig {x α p : ℝ} (hx : 0 < x) (hα : 0 < α)
    (hp : -1 < p) {g : ℝ → ℝ} (hgc : Continuous g) (hgb : ∀ s, |g s| ≤ 1) :
    IntegrableOn (fun s : ℝ => s ^ p * Real.exp (-α * s ^ x) * g s) (Ioi 0) := by
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow hp hx hα
  refine hint.mono' ?_ ?_
  · have hm1 : Measurable fun s : ℝ => s ^ p := measurable_id.pow_const p
    have hm2 : Measurable fun s : ℝ => Real.exp (-α * s ^ x) :=
      Real.continuous_exp.measurable.comp ((measurable_id.pow_const x).const_mul (-α))
    exact ((hm1.mul hm2).mul hgc.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs0 p), abs_of_pos (Real.exp_pos _)]
    calc s ^ p * Real.exp (-α * s ^ x) * |g s|
        ≤ s ^ p * Real.exp (-α * s ^ x) * 1 :=
          mul_le_mul_of_nonneg_left (hgb s) (mul_nonneg (Real.rpow_nonneg hs0.le p) (Real.exp_pos _).le)
      _ = s ^ p * Real.exp (-α * s ^ x) := mul_one _

/-- The 5-IBP exact representation of `∫_0^∞ exp(-α s^x) cos s ds` for `2 < x`. -/
private lemma integral_exp_mul_cos_eq {x α : ℝ} (hx2 : 2 < x) (hα : 0 < α) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ x) * Real.cos s =
      -(α * x * (x - 1) * (x - 2)) *
        (∫ s in Ioi (0 : ℝ), s ^ (x - 3) * Real.exp (-α * s ^ x) * Real.sin s) -
      α ^ 2 * x ^ 2 *
        (∫ s in Ioi (0 : ℝ),
          ((3 * (x - 1) * (2 * x - 3) * (2 * x - 4)) * s ^ (2 * x - 5) +
           (-3 * (x - 1) * (2 * x - 3) - 6 * (x - 1) * (3 * x - 4)) * (α * x) * s ^ (3 * x - 5) +
           (6 * (x - 1) + (4 * x - 4)) * (α * x) ^ 2 * s ^ (4 * x - 5) -
           (α * x) ^ 3 * s ^ (5 * x - 5)) * Real.exp (-α * s ^ x) * Real.sin s) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let E : ℝ → ℝ → ℝ := fun p s => s ^ p * Real.exp (-α * s ^ x)
  let a2 : ℝ := 3 * (x - 1) * (2 * x - 3)
  let a3 : ℝ := -6 * (x - 1)
  let G : ℝ → ℝ := fun s =>
    E 0 s * Real.sin s +
    (-α * x) * (E (x - 1) s * Real.cos s) -
    ((-α * x * (x - 1)) * (E (x - 2) s * Real.sin s) +
      (α * x) ^ 2 * (E (2 * x - 2) s * Real.sin s)) +
    α ^ 2 * x ^ 2 *
      (-(3 * (x - 1) * (E (2 * x - 3) s * Real.cos s) -
          (α * x) * (E (3 * x - 3) s * Real.cos s)) +
        (a2 * (E (2 * x - 4) s * Real.sin s) +
          a3 * (α * x) * (E (3 * x - 4) s * Real.sin s) +
          (α * x) ^ 2 * (E (4 * x - 4) s * Real.sin s)))
  let b2 : ℝ := a2 * (2 * x - 4)
  let b3 : ℝ := -a2 + a3 * (3 * x - 4)
  let b4 : ℝ := -a3 + (4 * x - 4)
  let T : ℝ → ℝ := fun s =>
    (b2 * E (2 * x - 5) s + b3 * (α * x) * E (3 * x - 5) s +
      b4 * (α * x) ^ 2 * E (4 * x - 5) s - (α * x) ^ 3 * E (5 * x - 5) s) * Real.sin s
  let G' : ℝ → ℝ := fun s =>
    Real.exp (-α * s ^ x) * Real.cos s +
    (α * x * (x - 1) * (x - 2)) * (E (x - 3) s * Real.sin s) +
    α ^ 2 * x ^ 2 * T s
  have hd_sin : ∀ p s, 0 < s →
      HasDerivAt (fun t => E p t * Real.sin t)
        (((p * s ^ (p - 1) - α * x * s ^ (p + x - 1)) * Real.exp (-α * s ^ x)) * Real.sin s +
          E p s * Real.cos s) s := fun p s hs =>
    (hasDerivAt_rpow_mul_exp x α p s hs).mul (Real.hasDerivAt_sin s)
  have hd_cos : ∀ p s, 0 < s →
      HasDerivAt (fun t => E p t * Real.cos t)
        (((p * s ^ (p - 1) - α * x * s ^ (p + x - 1)) * Real.exp (-α * s ^ x)) * Real.cos s +
          E p s * (-Real.sin s)) s := fun p s hs =>
    (hasDerivAt_rpow_mul_exp x α p s hs).mul (Real.hasDerivAt_cos s)
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt G (G' s) s := by
    intro s hs
    have h0 := hd_sin 0 s hs
    have h1 := (hd_cos (x - 1) s hs).const_mul (-α * x)
    have h2a := (hd_sin (x - 2) s hs).const_mul (-α * x * (x - 1))
    have h2b := (hd_sin (2 * x - 2) s hs).const_mul ((α * x) ^ 2)
    have h3a := (hd_cos (2 * x - 3) s hs).const_mul (3 * (x - 1))
    have h3b := (hd_cos (3 * x - 3) s hs).const_mul (α * x)
    have h4a := (hd_sin (2 * x - 4) s hs).const_mul a2
    have h4b := (hd_sin (3 * x - 4) s hs).const_mul (a3 * (α * x))
    have h4c := (hd_sin (4 * x - 4) s hs).const_mul ((α * x) ^ 2)
    have hcomb := ((h0.add h1).sub (h2a.add h2b)).add
      (((h3a.sub h3b).neg.add ((h4a.add h4b).add h4c)).const_mul (α ^ 2 * x ^ 2))
    refine hcomb.congr_deriv ?_
    simp only [G', T, E, a2, a3, b2, b3, b4]
    have hs0 : s ^ (0 : ℝ) = 1 := Real.rpow_zero s
    have hp1 : s ^ ((0 : ℝ) + x - 1) = s ^ (x - 1) := by congr 1; ring
    have hp2 : s ^ (x - 1 - 1) = s ^ (x - 2) := by congr 1; ring
    have hp3 : s ^ (x - 1 + x - 1) = s ^ (2 * x - 2) := by congr 1; ring
    have hp4 : s ^ (x - 2 - 1) = s ^ (x - 3) := by congr 1; ring
    have hp5 : s ^ (x - 2 + x - 1) = s ^ (2 * x - 3) := by congr 1; ring
    have hp6 : s ^ (2 * x - 2 - 1) = s ^ (2 * x - 3) := by congr 1; ring
    have hp7 : s ^ (2 * x - 2 + x - 1) = s ^ (3 * x - 3) := by congr 1; ring
    have hp8 : s ^ (2 * x - 3 - 1) = s ^ (2 * x - 4) := by congr 1; ring
    have hp9 : s ^ (2 * x - 3 + x - 1) = s ^ (3 * x - 4) := by congr 1; ring
    have hp10 : s ^ (3 * x - 3 - 1) = s ^ (3 * x - 4) := by congr 1; ring
    have hp11 : s ^ (3 * x - 3 + x - 1) = s ^ (4 * x - 4) := by congr 1; ring
    have hp12 : s ^ (2 * x - 4 - 1) = s ^ (2 * x - 5) := by congr 1; ring
    have hp13 : s ^ (2 * x - 4 + x - 1) = s ^ (3 * x - 5) := by congr 1; ring
    have hp14 : s ^ (3 * x - 4 - 1) = s ^ (3 * x - 5) := by congr 1; ring
    have hp15 : s ^ (3 * x - 4 + x - 1) = s ^ (4 * x - 5) := by congr 1; ring
    have hp16 : s ^ (4 * x - 4 - 1) = s ^ (4 * x - 5) := by congr 1; ring
    have hp17 : s ^ (4 * x - 4 + x - 1) = s ^ (5 * x - 5) := by congr 1; ring
    rw [hs0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hp17]
    ring
  have hcont_E : ∀ p : ℝ, 0 < p → ContinuousWithinAt (fun s : ℝ => E p s) (Ici 0) 0 := by
    intro p hp
    have h1 : ContinuousWithinAt (fun s : ℝ => s ^ p) (Ici 0) 0 :=
      (Real.continuous_rpow_const hp.le).continuousWithinAt
    have h2 : ContinuousWithinAt (fun s : ℝ => Real.exp (-α * s ^ x)) (Ici 0) 0 :=
      (Real.continuous_exp.comp ((Real.continuous_rpow_const hx0.le).const_mul (-α))).continuousWithinAt
    exact h1.mul h2
  have hcont_E0_sin : ContinuousWithinAt (fun s : ℝ => E 0 s * Real.sin s) (Ici 0) 0 := by
    have h2 : Continuous (fun s : ℝ => Real.exp (-α * s ^ x) * Real.sin s) :=
      (Real.continuous_exp.comp ((Real.continuous_rpow_const hx0.le).const_mul (-α))).mul Real.continuous_sin
    have heq : (fun s : ℝ => E 0 s * Real.sin s) = fun s : ℝ => Real.exp (-α * s ^ x) * Real.sin s := by
      ext s; simp [E, Real.rpow_zero]
    rw [heq]; exact h2.continuousWithinAt
  have hGcont : ContinuousWithinAt G (Ici 0) 0 := by
    refine (((hcont_E0_sin.add
      (((hcont_E (x - 1) (by linarith)).mul Real.continuous_cos.continuousWithinAt).const_mul _)).sub
      ((((hcont_E (x - 2) (by linarith)).mul Real.continuous_sin.continuousWithinAt).const_mul _).add
       (((hcont_E (2 * x - 2) (by linarith)).mul Real.continuous_sin.continuousWithinAt).const_mul _))).add
      (((((hcont_E (2 * x - 3) (by linarith)).mul Real.continuous_cos.continuousWithinAt).const_mul _).sub
        (((hcont_E (3 * x - 3) (by linarith)).mul Real.continuous_cos.continuousWithinAt).const_mul _)).neg.add
       ((((hcont_E (2 * x - 4) (by linarith)).mul Real.continuous_sin.continuousWithinAt).const_mul _).add
        (((hcont_E (3 * x - 4) (by linarith)).mul Real.continuous_sin.continuousWithinAt).const_mul _) |>.add
        (((hcont_E (4 * x - 4) (by linarith)).mul Real.continuous_sin.continuousWithinAt).const_mul _)) |>.const_mul _))
  have hG0 : G 0 = 0 := by
    have hE0 : ∀ p : ℝ, 0 < p → E p 0 = 0 := fun p hp => by
      simp [E, Real.zero_rpow hp.ne']
    simp only [G, Real.sin_zero, mul_zero,
      hE0 (x - 1) (by linarith), hE0 (x - 2) (by linarith),
      hE0 (2 * x - 2) (by linarith), hE0 (2 * x - 3) (by linarith),
      hE0 (3 * x - 3) (by linarith), hE0 (2 * x - 4) (by linarith),
      hE0 (3 * x - 4) (by linarith), hE0 (4 * x - 4) (by linarith),
      zero_mul, sub_zero, add_zero, neg_zero]
  have hGtop : Tendsto G atTop (𝓝 0) := by
    have tsin : ∀ p, Tendsto (fun s => E p s * Real.sin s) atTop (𝓝 0) :=
      fun p => tendsto_rpow_mul_exp_mul_trig_atTop hx1 hα p Real.abs_sin_le_one
    have tcos : ∀ p, Tendsto (fun s => E p s * Real.cos s) atTop (𝓝 0) :=
      fun p => tendsto_rpow_mul_exp_mul_trig_atTop hx1 hα p Real.abs_cos_le_one
    have hres := (((tsin 0).add ((tcos (x - 1)).const_mul (-α * x))).sub
      (((tsin (x - 2)).const_mul (-α * x * (x - 1))).add
        ((tsin (2 * x - 2)).const_mul ((α * x) ^ 2)))).add
      ((((((tcos (2 * x - 3)).const_mul (3 * (x - 1))).sub
        ((tcos (3 * x - 3)).const_mul (α * x))).neg).add
        ((((tsin (2 * x - 4)).const_mul a2).add
          ((tsin (3 * x - 4)).const_mul (a3 * (α * x)))).add
          ((tsin (4 * x - 4)).const_mul ((α * x) ^ 2)))).const_mul (α ^ 2 * x ^ 2))
    simpa [G] using hres
  have hi0 : IntegrableOn (fun s : ℝ => Real.exp (-α * s ^ x) * Real.cos s) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_mul_trig hx0 hα (by norm_num : (-1 : ℝ) < 0)
      Real.continuous_cos Real.abs_cos_le_one
    simpa [Real.rpow_zero] using h
  have hi1 : IntegrableOn (fun s : ℝ => E (x - 3) s * Real.sin s) (Ioi 0) :=
    integrableOn_rpow_mul_exp_mul_trig hx0 hα (by linarith) Real.continuous_sin Real.abs_sin_le_one
  have hi2 : IntegrableOn (fun s : ℝ => E (2 * x - 5) s * Real.sin s) (Ioi 0) :=
    integrableOn_rpow_mul_exp_mul_trig hx0 hα (by linarith) Real.continuous_sin Real.abs_sin_le_one
  have hi3 : IntegrableOn (fun s : ℝ => E (3 * x - 5) s * Real.sin s) (Ioi 0) :=
    integrableOn_rpow_mul_exp_mul_trig hx0 hα (by linarith) Real.continuous_sin Real.abs_sin_le_one
  have hi4 : IntegrableOn (fun s : ℝ => E (4 * x - 5) s * Real.sin s) (Ioi 0) :=
    integrableOn_rpow_mul_exp_mul_trig hx0 hα (by linarith) Real.continuous_sin Real.abs_sin_le_one
  have hi5 : IntegrableOn (fun s : ℝ => E (5 * x - 5) s * Real.sin s) (Ioi 0) :=
    integrableOn_rpow_mul_exp_mul_trig hx0 hα (by linarith) Real.continuous_sin Real.abs_sin_le_one
  have hi_tail : IntegrableOn T (Ioi 0) := by
    have hsum := (((hi2.const_mul b2).add (hi3.const_mul (b3 * (α * x)))).add
      (hi4.const_mul (b4 * (α * x) ^ 2))).sub (hi5.const_mul ((α * x) ^ 3))
    exact IntegrableOn.congr_fun hsum (fun s _ => by
      simp only [T, Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hiG' : IntegrableOn G' (Ioi 0) :=
    (hi0.add (hi1.const_mul _)).add (hi_tail.const_mul _)
  have hftc : ∫ s in Ioi (0 : ℝ), G' s = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hGcont hderiv hiG' hGtop, hG0, sub_zero]
  have hsplit : ∫ s in Ioi (0 : ℝ), G' s =
      (∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ x) * Real.cos s) +
      (α * x * (x - 1) * (x - 2)) * (∫ s in Ioi (0 : ℝ), E (x - 3) s * Real.sin s) +
      α ^ 2 * x ^ 2 * (∫ s in Ioi (0 : ℝ), T s) := by
    have h1 : ∫ s in Ioi (0 : ℝ), G' s =
        (∫ s in Ioi (0 : ℝ), (Real.exp (-α * s ^ x) * Real.cos s +
          (α * x * (x - 1) * (x - 2)) * (E (x - 3) s * Real.sin s))) +
        ∫ s in Ioi (0 : ℝ), α ^ 2 * x ^ 2 * T s :=
      integral_add (hi0.add (hi1.const_mul _)) (hi_tail.const_mul _)
    have h2 : ∫ s in Ioi (0 : ℝ), (Real.exp (-α * s ^ x) * Real.cos s +
          (α * x * (x - 1) * (x - 2)) * (E (x - 3) s * Real.sin s)) =
        (∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ x) * Real.cos s) +
        ∫ s in Ioi (0 : ℝ), (α * x * (x - 1) * (x - 2)) * (E (x - 3) s * Real.sin s) :=
      integral_add hi0 (hi1.const_mul _)
    rw [h1, h2, integral_const_mul, integral_const_mul]
  have heq_tail : (∫ s in Ioi (0 : ℝ), T s) =
      ∫ s in Ioi (0 : ℝ),
        ((3 * (x - 1) * (2 * x - 3) * (2 * x - 4)) * s ^ (2 * x - 5) +
         (-3 * (x - 1) * (2 * x - 3) - 6 * (x - 1) * (3 * x - 4)) * (α * x) * s ^ (3 * x - 5) +
         (6 * (x - 1) + (4 * x - 4)) * (α * x) ^ 2 * s ^ (4 * x - 5) -
         (α * x) ^ 3 * s ^ (5 * x - 5)) * Real.exp (-α * s ^ x) * Real.sin s := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [T, E, a2, a3, b2, b3, b4]; ring
  rw [hftc, heq_tail] at hsplit
  linarith

/-- Helper bound for the 4-term remainder integral in `integral_exp_mul_cos_eq`. -/
private lemma tail_integral_bound {x α b2 b3 b4 : ℝ} (hx2 : 2 < x) (hα : 0 < α) :
    |α ^ 2 * x ^ 2 * ∫ s in Ioi (0 : ℝ),
      (b2 * s ^ (2 * x - 5) + b3 * (α * x) * s ^ (3 * x - 5) +
       b4 * (α * x) ^ 2 * s ^ (4 * x - 5) - (α * x) ^ 3 * s ^ (5 * x - 5)) *
        Real.exp (-α * s ^ x) * Real.sin s| ≤
    x ^ 2 *
      (|b2| * ((1 / x) * Real.Gamma ((2 * x - 4) / x)) +
       |b3| * x * ((1 / x) * Real.Gamma ((3 * x - 4) / x)) +
       |b4| * x ^ 2 * ((1 / x) * Real.Gamma ((4 * x - 4) / x)) +
       x ^ 3 * ((1 / x) * Real.Gamma ((5 * x - 4) / x))) * α ^ (4 / x) := by
  have hx0 : 0 < x := by linarith
  have hax : 0 < α * x := mul_pos hα hx0
  have hi2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := x) (s := 2 * x - 5) (b := α)
    (by linarith) hx0 hα
  have hi3 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := x) (s := 3 * x - 5) (b := α)
    (by linarith) hx0 hα
  have hi4 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := x) (s := 4 * x - 5) (b := α)
    (by linarith) hx0 hα
  have hi5 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := x) (s := 5 * x - 5) (b := α)
    (by linarith) hx0 hα
  let tailF : ℝ → ℝ := fun s =>
    (b2 * s ^ (2 * x - 5) + b3 * (α * x) * s ^ (3 * x - 5) +
     b4 * (α * x) ^ 2 * s ^ (4 * x - 5) - (α * x) ^ 3 * s ^ (5 * x - 5)) *
      Real.exp (-α * s ^ x) * Real.sin s
  let maj : ℝ → ℝ := fun s =>
    (|b2| * (s ^ (2 * x - 5) * Real.exp (-α * s ^ x)) +
     (|b3| * (α * x)) * (s ^ (3 * x - 5) * Real.exp (-α * s ^ x)) +
     (|b4| * (α * x) ^ 2) * (s ^ (4 * x - 5) * Real.exp (-α * s ^ x)) +
     (α * x) ^ 3 * (s ^ (5 * x - 5) * Real.exp (-α * s ^ x)))
  have hmaj_int : IntegrableOn maj (Ioi 0) :=
    (((hi2.const_mul _).add (hi3.const_mul _)).add (hi4.const_mul _)).add (hi5.const_mul _)
  have hti : IntegrableOn tailF (Ioi 0) := by
    have t2 := integrableOn_rpow_mul_exp_mul_trig hx0 hα (p := 2 * x - 5) (by linarith)
      Real.continuous_sin Real.abs_sin_le_one
    have t3 := integrableOn_rpow_mul_exp_mul_trig hx0 hα (p := 3 * x - 5) (by linarith)
      Real.continuous_sin Real.abs_sin_le_one
    have t4 := integrableOn_rpow_mul_exp_mul_trig hx0 hα (p := 4 * x - 5) (by linarith)
      Real.continuous_sin Real.abs_sin_le_one
    have t5 := integrableOn_rpow_mul_exp_mul_trig hx0 hα (p := 5 * x - 5) (by linarith)
      Real.continuous_sin Real.abs_sin_le_one
    exact IntegrableOn.congr_fun
      ((((t2.const_mul b2).add (t3.const_mul (b3 * (α * x)))).add
        (t4.const_mul (b4 * (α * x) ^ 2))).sub (t5.const_mul ((α * x) ^ 3)))
      (fun u _ => by simp only [tailF, Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioi
  have hnorm_le : |∫ s in Ioi (0 : ℝ), tailF s| ≤ ∫ s in Ioi (0 : ℝ), maj s := by
    calc |∫ s in Ioi (0 : ℝ), tailF s|
        = ‖∫ s in Ioi (0 : ℝ), tailF s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in Ioi (0 : ℝ), ‖tailF s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi (0 : ℝ), maj s := by
        refine setIntegral_mono_on hti.norm hmaj_int measurableSet_Ioi (fun s hs => ?_)
        have hs0 : 0 < s := hs
        rw [Real.norm_eq_abs]
        simp only [tailF, maj]
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsin1 : |Real.sin s| ≤ 1 := Real.abs_sin_le_one s
        have hsp2 : 0 ≤ s ^ (2 * x - 5) := Real.rpow_nonneg hs0.le _
        have hsp3 : 0 ≤ s ^ (3 * x - 5) := Real.rpow_nonneg hs0.le _
        have hsp4 : 0 ≤ s ^ (4 * x - 5) := Real.rpow_nonneg hs0.le _
        have hsp5 : 0 ≤ s ^ (5 * x - 5) := Real.rpow_nonneg hs0.le _
        have h1 : |b2 * s ^ (2 * x - 5)| = |b2| * s ^ (2 * x - 5) := by
          rw [abs_mul, abs_of_nonneg hsp2]
        have h2 : |b3 * (α * x) * s ^ (3 * x - 5)| = |b3| * (α * x) * s ^ (3 * x - 5) := by
          rw [abs_mul, abs_mul, abs_of_pos hax, abs_of_nonneg hsp3]
        have h3 : |b4 * (α * x) ^ 2 * s ^ (4 * x - 5)| = |b4| * (α * x) ^ 2 * s ^ (4 * x - 5) := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hax 2), abs_of_nonneg hsp4]
        have h4 : |(α * x) ^ 3 * s ^ (5 * x - 5)| = (α * x) ^ 3 * s ^ (5 * x - 5) := by
          rw [abs_mul, abs_of_pos (pow_pos hax 3), abs_of_nonneg hsp5]
        have htri : |b2 * s ^ (2 * x - 5) + b3 * (α * x) * s ^ (3 * x - 5) +
            b4 * (α * x) ^ 2 * s ^ (4 * x - 5) - (α * x) ^ 3 * s ^ (5 * x - 5)| ≤
            |b2| * s ^ (2 * x - 5) + |b3| * (α * x) * s ^ (3 * x - 5) +
            |b4| * (α * x) ^ 2 * s ^ (4 * x - 5) + (α * x) ^ 3 * s ^ (5 * x - 5) := by
          have t1 := abs_sub (b2 * s ^ (2 * x - 5) + b3 * (α * x) * s ^ (3 * x - 5) +
            b4 * (α * x) ^ 2 * s ^ (4 * x - 5)) ((α * x) ^ 3 * s ^ (5 * x - 5))
          have t2 := abs_add_le (b2 * s ^ (2 * x - 5) + b3 * (α * x) * s ^ (3 * x - 5))
            (b4 * (α * x) ^ 2 * s ^ (4 * x - 5))
          have t3 := abs_add_le (b2 * s ^ (2 * x - 5)) (b3 * (α * x) * s ^ (3 * x - 5))
          linarith
        have he_pos : 0 < Real.exp (-α * s ^ x) := Real.exp_pos _
        have hstep1 : |b2 * s ^ (2 * x - 5) + b3 * (α * x) * s ^ (3 * x - 5) +
            b4 * (α * x) ^ 2 * s ^ (4 * x - 5) - (α * x) ^ 3 * s ^ (5 * x - 5)| *
            Real.exp (-α * s ^ x) * |Real.sin s| ≤
            |b2 * s ^ (2 * x - 5) + b3 * (α * x) * s ^ (3 * x - 5) +
            b4 * (α * x) ^ 2 * s ^ (4 * x - 5) - (α * x) ^ 3 * s ^ (5 * x - 5)| *
            Real.exp (-α * s ^ x) := by
          calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hsin1
                (mul_nonneg (abs_nonneg _) he_pos.le)
            _ = _ := mul_one _
        have hstep2 : |b2 * s ^ (2 * x - 5) + b3 * (α * x) * s ^ (3 * x - 5) +
            b4 * (α * x) ^ 2 * s ^ (4 * x - 5) - (α * x) ^ 3 * s ^ (5 * x - 5)| *
            Real.exp (-α * s ^ x) ≤
            (|b2| * s ^ (2 * x - 5) + |b3| * (α * x) * s ^ (3 * x - 5) +
            |b4| * (α * x) ^ 2 * s ^ (4 * x - 5) + (α * x) ^ 3 * s ^ (5 * x - 5)) *
            Real.exp (-α * s ^ x) :=
          mul_le_mul_of_nonneg_right htri he_pos.le
        have hstep3 : (|b2| * s ^ (2 * x - 5) + |b3| * (α * x) * s ^ (3 * x - 5) +
            |b4| * (α * x) ^ 2 * s ^ (4 * x - 5) + (α * x) ^ 3 * s ^ (5 * x - 5)) *
            Real.exp (-α * s ^ x) =
            |b2| * (s ^ (2 * x - 5) * Real.exp (-α * s ^ x)) +
            |b3| * (α * x) * (s ^ (3 * x - 5) * Real.exp (-α * s ^ x)) +
            |b4| * (α * x) ^ 2 * (s ^ (4 * x - 5) * Real.exp (-α * s ^ x)) +
            (α * x) ^ 3 * (s ^ (5 * x - 5) * Real.exp (-α * s ^ x)) := by ring
        linarith
  have hmaj_eval : α ^ 2 * x ^ 2 * ∫ s in Ioi (0 : ℝ), maj s =
      x ^ 2 *
        (|b2| * ((1 / x) * Real.Gamma ((2 * x - 4) / x)) +
         |b3| * x * ((1 / x) * Real.Gamma ((3 * x - 4) / x)) +
         |b4| * x ^ 2 * ((1 / x) * Real.Gamma ((4 * x - 4) / x)) +
         x ^ 3 * ((1 / x) * Real.Gamma ((5 * x - 4) / x))) * α ^ (4 / x) := by
    have hsplit_maj : ∫ s in Ioi (0 : ℝ), maj s =
        |b2| * (∫ s in Ioi (0 : ℝ), s ^ (2 * x - 5) * Real.exp (-α * s ^ x)) +
        (|b3| * (α * x)) * (∫ s in Ioi (0 : ℝ), s ^ (3 * x - 5) * Real.exp (-α * s ^ x)) +
        (|b4| * (α * x) ^ 2) * (∫ s in Ioi (0 : ℝ), s ^ (4 * x - 5) * Real.exp (-α * s ^ x)) +
        (α * x) ^ 3 * (∫ s in Ioi (0 : ℝ), s ^ (5 * x - 5) * Real.exp (-α * s ^ x)) := by
      have h12 : ∫ s in Ioi (0 : ℝ),
          (|b2| * (s ^ (2 * x - 5) * Real.exp (-α * s ^ x)) +
           (|b3| * (α * x)) * (s ^ (3 * x - 5) * Real.exp (-α * s ^ x))) =
          (∫ s in Ioi (0 : ℝ), |b2| * (s ^ (2 * x - 5) * Real.exp (-α * s ^ x))) +
          ∫ s in Ioi (0 : ℝ), (|b3| * (α * x)) * (s ^ (3 * x - 5) * Real.exp (-α * s ^ x)) :=
        integral_add (hi2.const_mul _) (hi3.const_mul _)
      have h123 : ∫ s in Ioi (0 : ℝ),
          ((|b2| * (s ^ (2 * x - 5) * Real.exp (-α * s ^ x)) +
            (|b3| * (α * x)) * (s ^ (3 * x - 5) * Real.exp (-α * s ^ x))) +
           (|b4| * (α * x) ^ 2) * (s ^ (4 * x - 5) * Real.exp (-α * s ^ x))) =
          (∫ s in Ioi (0 : ℝ), (|b2| * (s ^ (2 * x - 5) * Real.exp (-α * s ^ x)) +
            (|b3| * (α * x)) * (s ^ (3 * x - 5) * Real.exp (-α * s ^ x)))) +
          ∫ s in Ioi (0 : ℝ), (|b4| * (α * x) ^ 2) * (s ^ (4 * x - 5) * Real.exp (-α * s ^ x)) :=
        integral_add ((hi2.const_mul _).add (hi3.const_mul _)) (hi4.const_mul _)
      have h1234 : ∫ s in Ioi (0 : ℝ), maj s =
          (∫ s in Ioi (0 : ℝ), ((|b2| * (s ^ (2 * x - 5) * Real.exp (-α * s ^ x)) +
            (|b3| * (α * x)) * (s ^ (3 * x - 5) * Real.exp (-α * s ^ x))) +
            (|b4| * (α * x) ^ 2) * (s ^ (4 * x - 5) * Real.exp (-α * s ^ x)))) +
          ∫ s in Ioi (0 : ℝ), (α * x) ^ 3 * (s ^ (5 * x - 5) * Real.exp (-α * s ^ x)) :=
        integral_add (((hi2.const_mul _).add (hi3.const_mul _)).add (hi4.const_mul _)) (hi5.const_mul _)
      rw [h1234, h123, h12, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsplit_maj,
      integral_rpow_mul_exp_neg_mul_rpow hx0 (by linarith : (-1 : ℝ) < 2 * x - 5) hα,
      integral_rpow_mul_exp_neg_mul_rpow hx0 (by linarith : (-1 : ℝ) < 3 * x - 5) hα,
      integral_rpow_mul_exp_neg_mul_rpow hx0 (by linarith : (-1 : ℝ) < 4 * x - 5) hα,
      integral_rpow_mul_exp_neg_mul_rpow hx0 (by linarith : (-1 : ℝ) < 5 * x - 5) hα]
    have ha2 : α ^ 2 * α ^ (-(2 * x - 5 + 1) / x) = α ^ (4 / x) := by
      rw [← Real.rpow_natCast α 2, ← Real.rpow_add hα]; congr 1; field_simp; ring
    have ha3 : α ^ 2 * α * α ^ (-(3 * x - 5 + 1) / x) = α ^ (4 / x) := by
      rw [show α ^ 2 * α = α ^ (3 : ℕ) by ring, ← Real.rpow_natCast α 3, ← Real.rpow_add hα]
      congr 1; field_simp; ring
    have ha4 : α ^ 2 * α ^ 2 * α ^ (-(4 * x - 5 + 1) / x) = α ^ (4 / x) := by
      rw [show α ^ 2 * α ^ 2 = α ^ (4 : ℕ) by ring, ← Real.rpow_natCast α 4, ← Real.rpow_add hα]
      congr 1; field_simp; ring
    have ha5 : α ^ 2 * α ^ 3 * α ^ (-(5 * x - 5 + 1) / x) = α ^ (4 / x) := by
      rw [show α ^ 2 * α ^ 3 = α ^ (5 : ℕ) by ring, ← Real.rpow_natCast α 5, ← Real.rpow_add hα]
      congr 1; field_simp; ring
    have h2eq : (2 * x - 5 + 1) / x = (2 * x - 4) / x := by ring
    have h3eq : (3 * x - 5 + 1) / x = (3 * x - 4) / x := by ring
    have h4eq : (4 * x - 5 + 1) / x = (4 * x - 4) / x := by ring
    have h5eq : (5 * x - 5 + 1) / x = (5 * x - 4) / x := by ring
    rw [h2eq, h3eq, h4eq, h5eq]
    have hrearr : α ^ 2 * x ^ 2 *
        (|b2| * (α ^ (-(2 * x - 5 + 1) / x) * (1 / x) * Real.Gamma ((2 * x - 4) / x)) +
         |b3| * (α * x) * (α ^ (-(3 * x - 5 + 1) / x) * (1 / x) * Real.Gamma ((3 * x - 4) / x)) +
         |b4| * (α * x) ^ 2 * (α ^ (-(4 * x - 5 + 1) / x) * (1 / x) * Real.Gamma ((4 * x - 4) / x)) +
         (α * x) ^ 3 * (α ^ (-(5 * x - 5 + 1) / x) * (1 / x) * Real.Gamma ((5 * x - 4) / x))) =
        x ^ 2 * (|b2| * ((α ^ 2 * α ^ (-(2 * x - 5 + 1) / x)) * ((1 / x) * Real.Gamma ((2 * x - 4) / x))) +
         |b3| * x * ((α ^ 2 * α * α ^ (-(3 * x - 5 + 1) / x)) * ((1 / x) * Real.Gamma ((3 * x - 4) / x))) +
         |b4| * x ^ 2 * ((α ^ 2 * α ^ 2 * α ^ (-(4 * x - 5 + 1) / x)) * ((1 / x) * Real.Gamma ((4 * x - 4) / x))) +
         x ^ 3 * ((α ^ 2 * α ^ 3 * α ^ (-(5 * x - 5 + 1) / x)) * ((1 / x) * Real.Gamma ((5 * x - 4) / x)))) := by
      ring
    rw [hrearr, ha2, ha3, ha4, ha5]
    ring
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg α) (sq_nonneg x))]
  calc α ^ 2 * x ^ 2 * |∫ s in Ioi (0 : ℝ), tailF s|
      ≤ α ^ 2 * x ^ 2 * ∫ s in Ioi (0 : ℝ), maj s :=
        mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg (sq_nonneg α) (sq_nonneg x))
    _ = _ := hmaj_eval

/-- Alternating-arch lower and upper bounds for `∫_0^∞ g(s) sin s ds` when `g` is antitone
and nonnegative on `(0, ∞)`. -/
private lemma alternating_sin_bounds {g : ℝ → ℝ}
    (hanti : AntitoneOn g (Ioi 0))
    (hint : IntegrableOn (fun s => g s * Real.sin s) (Ioi 0)) :
    (∫ u in Ioc (0 : ℝ) π, (g u - g (u + π)) * Real.sin u) ≤
      ∫ s in Ioi (0 : ℝ), g s * Real.sin s ∧
    (∫ s in Ioi (0 : ℝ), g s * Real.sin s) ≤
      ∫ u in Ioc (0 : ℝ) π, g u * Real.sin u := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpair_eq : ∀ a : ℝ, 0 ≤ a →
      ∫ s in Ioc a (a + 2 * π), g s * Real.sin s =
      ∫ u in Ioc (0 : ℝ) π, (g (a + u) - g (a + π + u)) * Real.sin (a + u) := by
    intro a ha
    have hsub1 : Ioc a (a + 2 * π) = Ioc a (a + π) ∪ Ioc (a + π) (a + 2 * π) := by
      rw [Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
    have hdisj : Disjoint (Ioc a (a + π)) (Ioc (a + π) (a + 2 * π)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hsubA : Ioc a (a + π) ⊆ Ioi 0 := fun s hs => lt_of_le_of_lt ha hs.1
    have hsubB : Ioc (a + π) (a + 2 * π) ⊆ Ioi 0 := fun s hs => lt_trans (by linarith : (0 : ℝ) < a + π) hs.1
    rw [hsub1, setIntegral_union hdisj measurableSet_Ioc (hint.mono_set hsubA) (hint.mono_set hsubB)]
    have htr1 : ∫ s in Ioc a (a + π), g s * Real.sin s =
        ∫ u in Ioc (0 : ℝ) π, g (a + u) * Real.sin (a + u) := by
      rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + π),
          ← intervalIntegral.integral_of_le hpi.le,
          intervalIntegral.integral_comp_add_left (fun s => g s * Real.sin s) a, add_zero]
    have htr2 : ∫ s in Ioc (a + π) (a + 2 * π), g s * Real.sin s =
        ∫ u in Ioc (0 : ℝ) π, -(g (a + π + u) * Real.sin (a + u)) := by
      rw [← intervalIntegral.integral_of_le (by linarith : a + π ≤ a + 2 * π),
          ← intervalIntegral.integral_of_le hpi.le]
      have h1 := intervalIntegral.integral_comp_add_left (fun s => g s * Real.sin s) (a + π)
        (a := (0 : ℝ)) (b := π)
      rw [add_zero, show a + π + π = a + 2 * π by ring] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      rw [show a + π + u = (a + u) + π by ring, Real.sin_add_pi]
      ring
    have hi1 : IntegrableOn (fun u => g (a + u) * Real.sin (a + u)) (Ioc 0 π) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le]
      have h0 : IntervalIntegrable (fun s => g s * Real.sin s) volume a (a + π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hint.mono_set hsubA)
      simpa [add_zero] using h0.comp_add_left a
    have hi2 : IntegrableOn (fun u => -(g (a + π + u) * Real.sin (a + u))) (Ioc 0 π) := by
      have h0 : IntervalIntegrable (fun s => g s * Real.sin s) volume (a + π) (a + 2 * π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hint.mono_set hsubB)
      have h1 : IntervalIntegrable (fun u => g (a + π + u) * Real.sin (a + π + u)) volume 0 π := by
        have := h0.comp_add_left (a + π)
        simpa [show a + 2 * π - (a + π) = π by ring] using this
      have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp h1
      exact IntegrableOn.congr_fun h2 (fun u _ => by
        rw [show a + π + u = (a + u) + π by ring, Real.sin_add_pi]; ring) measurableSet_Ioc
    rw [htr1, htr2, ← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => by ring)
  have hunion1 : (⋃ k : ℕ, Ioc ((2 * k : ℝ) * π) ((2 * k : ℝ) * π + 2 * π)) = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨k, h1, _⟩
      have hnn : (0 : ℝ) ≤ (2 * k : ℝ) * π := mul_nonneg (by positivity) hpi.le
      linarith
    · intro hs
      let k := Nat.floor (s / (2 * π))
      have hk1 : (k : ℝ) ≤ s / (2 * π) := Nat.floor_le (by positivity)
      have hk2 : s / (2 * π) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      by_cases hEq : s = (2 * k : ℝ) * π
      · rcases eq_or_ne k 0 with hk0 | hkne
        · rw [hk0] at hEq; simp at hEq; linarith
        · refine ⟨k - 1, ?_, ?_⟩
          · have hkpos : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hkne)
            rw [Nat.cast_sub (Nat.pos_of_ne_zero hkne), Nat.cast_one]
            nlinarith
          · rw [Nat.cast_sub (Nat.pos_of_ne_zero hkne), Nat.cast_one]
            nlinarith
      · refine ⟨k, ?_, ?_⟩
        · have hle : (2 * k : ℝ) * π ≤ s := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp hk1
            linarith
          exact lt_of_le_of_ne hle (Ne.symm hEq)
        · have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp hk2
          linarith
  have hdisj1 : Pairwise (Function.onFun Disjoint fun k : ℕ =>
      Ioc ((2 * k : ℝ) * π) ((2 * k : ℝ) * π + 2 * π)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)).symm
    refine Set.Ioc_disjoint_Ioc_of_le ?_
    have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    nlinarith
  have hhasSum1 := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj1
    (by rwa [hunion1])
  rw [hunion1] at hhasSum1
  have hterm1_nonneg : ∀ k : ℕ, 0 ≤ ∫ s in Ioc ((2 * k : ℝ) * π) ((2 * k : ℝ) * π + 2 * π),
      g s * Real.sin s := by
    intro k
    rw [hpair_eq ((2 * k : ℝ) * π) (by positivity)]
    refine setIntegral_nonneg measurableSet_Ioc (fun u hu => ?_)
    have hsin : Real.sin ((2 * k : ℝ) * π + u) = Real.sin u := by
      rw [add_comm, show (2 * k : ℝ) * π = (k : ℕ) * (2 * π) by ring]
      exact Real.sin_add_nat_mul_two_pi u k
    rw [hsin]
    have hsn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2
    have hdiff : 0 ≤ g ((2 * k : ℝ) * π + u) - g ((2 * k : ℝ) * π + π + u) := by
      have h1 : (2 * k : ℝ) * π + u ∈ Ioi (0 : ℝ) := by
        simp only [mem_Ioi]; linarith [hu.1, mul_nonneg (show (0 : ℝ) ≤ 2 * k by positivity) hpi.le]
      have h2 : (2 * k : ℝ) * π + π + u ∈ Ioi (0 : ℝ) := by
        simp only [mem_Ioi]; linarith [h1.out]
      exact sub_nonneg.mpr (hanti h1 h2 (by linarith))
    exact mul_nonneg hdiff hsn
  have hlb : (∫ u in Ioc (0 : ℝ) π, (g u - g (u + π)) * Real.sin u) ≤
      ∫ s in Ioi (0 : ℝ), g s * Real.sin s := by
    rw [← hhasSum1.tsum_eq]
    have h0 := hhasSum1.summable.le_tsum (0 : ℕ) (fun k _ => hterm1_nonneg k)
    have h0eq : ∫ s in Ioc ((2 * (0 : ℕ) : ℝ) * π) ((2 * (0 : ℕ) : ℝ) * π + 2 * π),
        g s * Real.sin s = ∫ u in Ioc (0 : ℝ) π, (g u - g (u + π)) * Real.sin u := by
      rw [hpair_eq ((2 * (0 : ℕ) : ℝ) * π) (by positivity)]
      refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
      simp [add_comm]
    linarith
  have hsplit_pi : Ioi (0 : ℝ) = Ioc 0 π ∪ Ioi π := (Set.Ioc_union_Ioi_eq_Ioi hpi.le).symm
  have hdisj_pi : Disjoint (Ioc (0 : ℝ) π) (Ioi π) := Set.Ioc_disjoint_Ioi_same
  have hInt_split : ∫ s in Ioi (0 : ℝ), g s * Real.sin s =
      (∫ s in Ioc (0 : ℝ) π, g s * Real.sin s) + ∫ s in Ioi π, g s * Real.sin s := by
    rw [hsplit_pi, setIntegral_union hdisj_pi measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hpi.le))]
  have hunion2 : (⋃ k : ℕ, Ioc ((2 * k + 1 : ℝ) * π) ((2 * k + 1 : ℝ) * π + 2 * π)) = Ioi π := by
    ext s
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨k, h1, _⟩; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    · intro hs
      let t := s - π
      have ht : 0 < t := by linarith
      have ht_mem : t ∈ ⋃ k : ℕ, Ioc ((2 * k : ℝ) * π) ((2 * k : ℝ) * π + 2 * π) := by
        rw [hunion1]; exact ht
      simp only [mem_iUnion, mem_Ioc] at ht_mem
      rcases ht_mem with ⟨k, hk1, hk2⟩
      exact ⟨k, by linarith, by linarith⟩
  have hdisj2 : Pairwise (Function.onFun Disjoint fun k : ℕ =>
      Ioc ((2 * k + 1 : ℝ) * π) ((2 * k + 1 : ℝ) * π + 2 * π)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)).symm
    refine Set.Ioc_disjoint_Ioc_of_le ?_
    have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    nlinarith
  have hhasSum2 := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj2
    (by rw [hunion2]; exact hint.mono_set (Set.Ioi_subset_Ioi hpi.le))
  rw [hunion2] at hhasSum2
  have hterm2_nonpos : ∀ k : ℕ,
      ∫ s in Ioc ((2 * k + 1 : ℝ) * π) ((2 * k + 1 : ℝ) * π + 2 * π), g s * Real.sin s ≤ 0 := by
    intro k
    rw [hpair_eq ((2 * k + 1 : ℝ) * π) (by positivity)]
    refine setIntegral_nonpos measurableSet_Ioc (fun u hu => ?_)
    have hsin : Real.sin ((2 * k + 1 : ℝ) * π + u) = -Real.sin u := by
      rw [show (2 * k + 1 : ℝ) * π + u = (u + π) + (k : ℕ) * (2 * π) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
    rw [hsin]
    have hsn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2
    have hdiff : 0 ≤ g ((2 * k + 1 : ℝ) * π + u) - g ((2 * k + 1 : ℝ) * π + π + u) := by
      have h1 : (2 * k + 1 : ℝ) * π + u ∈ Ioi (0 : ℝ) := by
        simp only [mem_Ioi]; nlinarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) by positivity]
      have h2 : (2 * k + 1 : ℝ) * π + π + u ∈ Ioi (0 : ℝ) := by
        simp only [mem_Ioi]; linarith [h1.out]
      exact sub_nonneg.mpr (hanti h1 h2 (by linarith))
    nlinarith
  have htail_nonpos : ∫ s in Ioi π, g s * Real.sin s ≤ 0 := by
    rw [← hhasSum2.tsum_eq]
    exact tsum_nonpos hterm2_nonpos
  exact ⟨hlb, by linarith⟩

/-- For `2 < x < 5 / 2`, there exist `α₀ > 0` and `C > 0` such that for all `0 < α ≤ α₀`,
`-C * α ≤ ∫_0^∞ exp(-α s^x) cos s ds < 0`. -/
private lemma integral_exp_mul_cos_neg_and_bound {x : ℝ} (hx2 : 2 < x) (hx5 : x < 5 / 2) :
    ∃ (α₀ C : ℝ), 0 < α₀ ∧ 0 < C ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
      -C * α ≤ (∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ x) * Real.cos s) ∧
      (∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ x) * Real.cos s) < 0 := by
  have hx0 : 0 < x := by linarith
  have hpi : (0 : ℝ) < π := Real.pi_pos
  set δ : ℝ := (3 * π / 4) ^ (x - 3) - (7 * π / 4) ^ (x - 3)
  have hδ_pos : 0 < δ := by
    apply sub_pos.mpr
    exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
  set c₁ : ℝ := Real.exp (-(2 * π) ^ x) * (δ * (1 / 2) * (π / 2))
  have hc₁_pos : 0 < c₁ := by positivity
  set C₁ : ℝ := π ^ (x - 2) / (x - 2)
  have hC₁_pos : 0 < C₁ := by positivity
  set b2 : ℝ := 3 * (x - 1) * (2 * x - 3) * (2 * x - 4)
  set b3 : ℝ := -3 * (x - 1) * (2 * x - 3) - 6 * (x - 1) * (3 * x - 4)
  set b4 : ℝ := 6 * (x - 1) + (4 * x - 4)
  set M : ℝ :=
    |b2| * ((1 / x) * Real.Gamma ((2 * x - 4) / x)) +
    |b3| * x * ((1 / x) * Real.Gamma ((3 * x - 4) / x)) +
    |b4| * x ^ 2 * ((1 / x) * Real.Gamma ((4 * x - 4) / x)) +
    x ^ 3 * ((1 / x) * Real.Gamma ((5 * x - 4) / x))
  have hM_nonneg : 0 ≤ M := by
    have hg2 : 0 < Real.Gamma ((2 * x - 4) / x) := Real.Gamma_pos_of_pos (div_pos (by linarith) hx0)
    have hg3 : 0 < Real.Gamma ((3 * x - 4) / x) := Real.Gamma_pos_of_pos (div_pos (by linarith) hx0)
    have hg4 : 0 < Real.Gamma ((4 * x - 4) / x) := Real.Gamma_pos_of_pos (div_pos (by linarith) hx0)
    have hg5 : 0 < Real.Gamma ((5 * x - 4) / x) := Real.Gamma_pos_of_pos (div_pos (by linarith) hx0)
    positivity
  set A₀ : ℝ := x * (x - 1) * (x - 2) * c₁
  have hA₀_pos : 0 < A₀ := by
    have : 0 < x * (x - 1) * (x - 2) := by
      have : 0 < x - 1 := by linarith
      have : 0 < x - 2 := by linarith
      positivity
    positivity
  set B₀ : ℝ := x ^ 2 * M + 1
  have hB₀_pos : 0 < B₀ := by positivity
  have h4x : 0 < 4 - x := by linarith
  set α₀ : ℝ := min 1 ((A₀ / (2 * B₀)) ^ (x / (4 - x)))
  have hα₀_pos : 0 < α₀ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  set C : ℝ := x * (x - 1) * (x - 2) * C₁ + B₀
  have hC_pos : 0 < C := by
    have : 0 < x * (x - 1) * (x - 2) := by
      have : 0 < x - 1 := by linarith
      have : 0 < x - 2 := by linarith
      positivity
    positivity
  refine ⟨α₀, C, hα₀_pos, hC_pos, fun α hα hαle => ?_⟩
  have hα1 : α ≤ 1 := hαle.trans (min_le_left _ _)
  let g₁ : ℝ → ℝ := fun s => s ^ (x - 3) * Real.exp (-α * s ^ x)
  have hg₁_anti : AntitoneOn g₁ (Ioi 0) := by
    intro a ha b hb hab
    simp only [g₁]
    have h1 : b ^ (x - 3) ≤ a ^ (x - 3) :=
      Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
    have h2 : Real.exp (-α * b ^ x) ≤ Real.exp (-α * a ^ x) := by
      apply Real.exp_le_exp.mpr
      have := Real.rpow_le_rpow ha.out.le hab hx0.le
      nlinarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg ha.out.le _)
  have hg₁_int : IntegrableOn (fun s => g₁ s * Real.sin s) (Ioi 0) :=
    integrableOn_rpow_mul_exp_mul_trig hx0 hα (by linarith) Real.continuous_sin Real.abs_sin_le_one
  have ⟨hI1_lb, hI1_ub⟩ := alternating_sin_bounds hg₁_anti hg₁_int
  have hc₁_le : c₁ ≤ ∫ u in Ioc (0 : ℝ) π, (g₁ u - g₁ (u + π)) * Real.sin u := by
    have hint_diff : IntegrableOn (fun u => (g₁ u - g₁ (u + π)) * Real.sin u) (Ioc 0 π) := by
      have h1 : IntegrableOn (fun u => g₁ u * Real.sin u) (Ioc 0 π) :=
        hg₁_int.mono_set Set.Ioc_subset_Ioi_self
      have h2_int : IntervalIntegrable (fun s => g₁ s * Real.sin s) volume π (2 * π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
          (hg₁_int.mono_set (fun s hs => lt_trans hpi hs.1))
      have h2_shift : IntervalIntegrable (fun u => g₁ (u + π) * Real.sin (u + π)) volume 0 π := by
        simpa [show 2 * π - π = π by ring] using h2_int.comp_add_right π
      have h2_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp h2_shift
      have h2 : IntegrableOn (fun u => g₁ (u + π) * Real.sin u) (Ioc 0 π) :=
        IntegrableOn.congr_fun h2_on.neg (fun u _ => by
          simp only [Pi.neg_apply]; rw [Real.sin_add_pi]; ring) measurableSet_Ioc
      exact IntegrableOn.congr_fun (h1.sub h2) (fun u _ => by
        simp only [Pi.sub_apply]; ring) measurableSet_Ioc
    have hsub : Ioc (π / 4) (3 * π / 4) ⊆ Ioc 0 π := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hge_sub : ∫ u in Ioc (π / 4) (3 * π / 4), (g₁ u - g₁ (u + π)) * Real.sin u ≤
        ∫ u in Ioc 0 π, (g₁ u - g₁ (u + π)) * Real.sin u := by
      refine setIntegral_mono_set hint_diff ?_ (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hdiff : 0 ≤ g₁ u - g₁ (u + π) :=
        sub_nonneg.mpr (hg₁_anti hu.1 (by simp; linarith [hu.1]) (by linarith))
      exact mul_nonneg hdiff (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2)
    have hconst_le : ∫ _ in Ioc (π / 4) (3 * π / 4), Real.exp (-(2 * π) ^ x) * (δ * (1 / 2)) ≤
        ∫ u in Ioc (π / 4) (3 * π / 4), (g₁ u - g₁ (u + π)) * Real.sin u := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_diff.mono_set hsub)
        measurableSet_Ioc (fun u hu => ?_)
      have hu0 : 0 < u := by linarith [hu.1]
      have hsin : (1 / 2 : ℝ) ≤ Real.sin u := by
        have hsin1 : Real.sin (π / 4) ≤ Real.sin u := by
          by_cases hmid : u ≤ π / 2
          · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hmid⟩ hu.1.le
          · push Not at hmid
            rw [show Real.sin u = Real.sin (π - u) by rw [Real.sin_pi_sub]]
            exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
              ⟨by linarith [hu.2], by linarith⟩ (by linarith [hu.2])
        have hval : (1 / 2 : ℝ) ≤ Real.sin (π / 4) := by
          rw [Real.sin_pi_div_four]
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith
        linarith
      have hexp_ge : Real.exp (-(2 * π) ^ x) ≤ Real.exp (-α * (u + π) ^ x) := by
        apply Real.exp_le_exp.mpr
        have hup : (u + π) ^ x ≤ (2 * π) ^ x :=
          Real.rpow_le_rpow (by linarith) (by linarith [hu.2]) hx0.le
        have : α * (u + π) ^ x ≤ 1 * (2 * π) ^ x :=
          mul_le_mul hα1 hup (Real.rpow_nonneg (by linarith) x) (by norm_num)
        linarith
      have hexp_mon : Real.exp (-α * (u + π) ^ x) ≤ Real.exp (-α * u ^ x) := by
        apply Real.exp_le_exp.mpr
        have := Real.rpow_le_rpow hu0.le (by linarith : u ≤ u + π) hx0.le
        nlinarith
      have hg_diff : (u ^ (x - 3) - (u + π) ^ (x - 3)) * Real.exp (-α * (u + π) ^ x) ≤
          g₁ u - g₁ (u + π) := by
        simp only [g₁]
        have hu_pos : 0 < u ^ (x - 3) := Real.rpow_pos_of_pos hu0 _
        nlinarith
      have hpow_diff : δ ≤ u ^ (x - 3) - (u + π) ^ (x - 3) := by
        have hderiv_f : ∀ t ∈ Icc u (3 * π / 4),
            HasDerivAt (fun s : ℝ => s ^ (x - 3) - (s + π) ^ (x - 3))
              ((x - 3) * t ^ (x - 3 - 1) - (x - 3) * (t + π) ^ (x - 3 - 1)) t := by
          intro t ht
          have ht0 : 0 < t := by linarith [ht.1]
          have h1 : HasDerivAt (fun s : ℝ => s ^ (x - 3)) ((x - 3) * t ^ (x - 3 - 1)) t :=
            Real.hasDerivAt_rpow_const (p := x - 3) (Or.inl ht0.ne')
          have h2 : HasDerivAt (fun s : ℝ => (s + π) ^ (x - 3))
              ((x - 3) * (t + π) ^ (x - 3 - 1)) t := by
            have hcomp := (Real.hasDerivAt_rpow_const (p := x - 3) (x := t + π)
              (Or.inl (by linarith))).comp t ((hasDerivAt_id t).add_const π)
            simpa only [Function.comp_def, id_eq, mul_one] using hcomp
          exact h1.sub h2
        have hf_anti : AntitoneOn (fun s : ℝ => s ^ (x - 3) - (s + π) ^ (x - 3)) (Icc u (3 * π / 4)) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          · exact fun t ht => (hderiv_f t ht).continuousAt.continuousWithinAt
          · exact fun t ht => (hderiv_f t (interior_subset ht)).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Icc u (3 * π / 4) := interior_subset ht
            rw [(hderiv_f t ht').deriv]
            have ht0 : 0 < t := by linarith [ht'.1]
            have hpow_gt : (t + π) ^ (x - 3 - 1) ≤ t ^ (x - 3 - 1) :=
              Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
            nlinarith
        have hle := hf_anti (left_mem_Icc.mpr hu.2) (right_mem_Icc.mpr hu.2) hu.2
        simpa [δ, show 3 * π / 4 + π = 7 * π / 4 by ring] using hle
      have h1 : Real.exp (-(2 * π) ^ x) * δ ≤ g₁ u - g₁ (u + π) := by
        calc Real.exp (-(2 * π) ^ x) * δ
            ≤ Real.exp (-α * (u + π) ^ x) * (u ^ (x - 3) - (u + π) ^ (x - 3)) :=
              mul_le_mul hexp_ge hpow_diff hδ_pos.le (Real.exp_pos _).le
          _ = (u ^ (x - 3) - (u + π) ^ (x - 3)) * Real.exp (-α * (u + π) ^ x) := mul_comm _ _
          _ ≤ g₁ u - g₁ (u + π) := hg_diff
      have h1_nn : 0 ≤ g₁ u - g₁ (u + π) :=
        le_trans (mul_nonneg (Real.exp_pos _).le hδ_pos.le) h1
      calc Real.exp (-(2 * π) ^ x) * (δ * (1 / 2))
          = (Real.exp (-(2 * π) ^ x) * δ) * (1 / 2) := by ring
        _ ≤ (g₁ u - g₁ (u + π)) * Real.sin u :=
            mul_le_mul h1 hsin (by norm_num) h1_nn
    have hmeas : ∫ _ in Ioc (π / 4) (3 * π / 4), Real.exp (-(2 * π) ^ x) * (δ * (1 / 2)) = c₁ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
      ring
    linarith
  have hC₁_ge : ∫ u in Ioc (0 : ℝ) π, g₁ u * Real.sin u ≤ C₁ := by
    have hrpow_int : IntegrableOn (fun u : ℝ => u ^ (x - 3)) (Ioc 0 π) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hle : ∫ u in Ioc (0 : ℝ) π, g₁ u * Real.sin u ≤ ∫ u in Ioc (0 : ℝ) π, u ^ (x - 3) := by
      refine setIntegral_mono_on (hg₁_int.mono_set Set.Ioc_subset_Ioi_self) hrpow_int
        measurableSet_Ioc (fun u hu => ?_)
      simp only [g₁]
      have hexp1 : Real.exp (-α * u ^ x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ u ^ x := Real.rpow_nonneg hu.1.le x
        nlinarith
      have hsin1 : Real.sin u ≤ 1 := Real.sin_le_one u
      have hu_nn : 0 ≤ u ^ (x - 3) := Real.rpow_nonneg hu.1.le _
      have he_nn : 0 ≤ Real.exp (-α * u ^ x) := (Real.exp_pos _).le
      calc u ^ (x - 3) * Real.exp (-α * u ^ x) * Real.sin u
          ≤ u ^ (x - 3) * Real.exp (-α * u ^ x) * 1 := mul_le_mul_of_nonneg_left hsin1 (mul_nonneg hu_nn he_nn)
        _ = u ^ (x - 3) * Real.exp (-α * u ^ x) := mul_one _
        _ ≤ u ^ (x - 3) * 1 := mul_le_mul_of_nonneg_left hexp1 hu_nn
        _ = u ^ (x - 3) := mul_one _
    have heval : ∫ u in Ioc (0 : ℝ) π, u ^ (x - 3) = C₁ := by
      rw [← intervalIntegral.integral_of_le hpi.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < x - 3))]
      rw [show x - 3 + 1 = x - 2 by ring, Real.zero_rpow (by linarith), sub_zero]
    linarith
  have htail_bound := tail_integral_bound (b2 := b2) (b3 := b3) (b4 := b4) hx2 hα
  have hpow_small : B₀ * α ^ (4 / x) ≤ (A₀ / 2) * α := by
    have hα_sub : α ≤ (A₀ / (2 * B₀)) ^ (x / (4 - x)) := hαle.trans (min_le_right _ _)
    have hexp_pos : 0 < (4 - x) / x := div_pos h4x hx0
    have hpow1 : α ^ ((4 - x) / x) ≤ A₀ / (2 * B₀) := by
      calc α ^ ((4 - x) / x)
          ≤ ((A₀ / (2 * B₀)) ^ (x / (4 - x))) ^ ((4 - x) / x) :=
            Real.rpow_le_rpow hα.le hα_sub hexp_pos.le
        _ = (A₀ / (2 * B₀)) ^ ((x / (4 - x)) * ((4 - x) / x)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = A₀ / (2 * B₀) := by
            rw [show (x / (4 - x)) * ((4 - x) / x) = 1 by field_simp, Real.rpow_one]
    have h4eq : α ^ (4 / x) = α * α ^ ((4 - x) / x) := by
      calc α ^ (4 / x) = α ^ (1 + (4 - x) / x) := by congr 1; field_simp; ring
        _ = α ^ (1 : ℝ) * α ^ ((4 - x) / x) := Real.rpow_add hα 1 _
        _ = α * α ^ ((4 - x) / x) := by rw [Real.rpow_one]
    rw [h4eq]
    have h1 : B₀ * α ^ ((4 - x) / x) ≤ A₀ / 2 := by
      calc B₀ * α ^ ((4 - x) / x)
          ≤ B₀ * (A₀ / (2 * B₀)) := mul_le_mul_of_nonneg_left hpow1 hB₀_pos.le
        _ = A₀ / 2 := by field_simp
    calc B₀ * (α * α ^ ((4 - x) / x))
        = (B₀ * α ^ ((4 - x) / x)) * α := by ring
      _ ≤ (A₀ / 2) * α := mul_le_mul_of_nonneg_right h1 hα.le
  have hpow_le_α : α ^ (4 / x) ≤ α := by
    have h1 : 1 ≤ 4 / x := by rw [le_div_iff₀ hx0]; linarith
    calc α ^ (4 / x) ≤ α ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hα hα1 h1
      _ = α := Real.rpow_one α
  have hrep := integral_exp_mul_cos_eq hx2 hα
  have htail_abs := abs_le.mp htail_bound
  have hI1_lo : c₁ ≤ ∫ s in Ioi (0 : ℝ), g₁ s * Real.sin s := hc₁_le.trans hI1_lb
  have hI1_hi : ∫ s in Ioi (0 : ℝ), g₁ s * Real.sin s ≤ C₁ := hI1_ub.trans hC₁_ge
  have htail_lt : x ^ 2 * M * α ^ (4 / x) ≤ B₀ * α ^ (4 / x) := by
    have hleM : x ^ 2 * M ≤ B₀ := by dsimp only [B₀]; linarith
    exact mul_le_mul_of_nonneg_right hleM (Real.rpow_nonneg hα.le _)
  have hcoeff_pos : 0 < α * x * (x - 1) * (x - 2) := by
    have : 0 < x - 1 := by linarith
    have : 0 < x - 2 := by linarith
    positivity
  set Tval : ℝ := α ^ 2 * x ^ 2 * ∫ s in Ioi (0 : ℝ),
    (b2 * s ^ (2 * x - 5) + b3 * (α * x) * s ^ (3 * x - 5) +
     b4 * (α * x) ^ 2 * s ^ (4 * x - 5) - (α * x) ^ 3 * s ^ (5 * x - 5)) *
      Real.exp (-α * s ^ x) * Real.sin s
  have hrep' : ∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ x) * Real.cos s =
      -(α * x * (x - 1) * (x - 2)) * (∫ s in Ioi (0 : ℝ), g₁ s * Real.sin s) - Tval := hrep
  have hT_ub : Tval ≤ B₀ * α ^ (4 / x) := le_trans htail_abs.2 htail_lt
  have hT_lb : -(B₀ * α ^ (4 / x)) ≤ Tval := le_trans (neg_le_neg htail_lt) htail_abs.1
  constructor
  · have h1 : (α * x * (x - 1) * (x - 2)) * (∫ s in Ioi (0 : ℝ), g₁ s * Real.sin s) ≤
        (α * x * (x - 1) * (x - 2)) * C₁ :=
      mul_le_mul_of_nonneg_left hI1_hi hcoeff_pos.le
    have h2 : Tval ≤ B₀ * α := hT_ub.trans (mul_le_mul_of_nonneg_left hpow_le_α hB₀_pos.le)
    have hCeq : C * α = (α * x * (x - 1) * (x - 2)) * C₁ + B₀ * α := by
      change (x * (x - 1) * (x - 2) * C₁ + B₀) * α = _; ring
    linarith
  · have h1 : A₀ * α ≤ (α * x * (x - 1) * (x - 2)) * (∫ s in Ioi (0 : ℝ), g₁ s * Real.sin s) := by
      have hAeq : A₀ * α = (α * x * (x - 1) * (x - 2)) * c₁ := by
        change (x * (x - 1) * (x - 2) * c₁) * α = _; ring
      rw [hAeq]
      exact mul_le_mul_of_nonneg_left hI1_lo hcoeff_pos.le
    have h2 : -Tval ≤ (A₀ / 2) * α := le_trans (neg_le.mp hT_lb) hpow_small
    have hposA : 0 < (A₀ / 2) * α := mul_pos (half_pos hA₀_pos) hα
    calc ∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ x) * Real.cos s
        = -(α * x * (x - 1) * (x - 2)) * (∫ s in Ioi (0 : ℝ), g₁ s * Real.sin s) + (-Tval) := by
          rw [hrep']; ring
      _ ≤ -(A₀ * α) + (A₀ / 2) * α := by
          refine add_le_add ?_ h2
          rw [neg_mul]; exact neg_le_neg h1
      _ = -((A₀ / 2) * α) := by ring
      _ < 0 := neg_lt_zero.mpr hposA

/-- Compute the Fourier transform of `u ↦ exp (-y * |u| ^ x)` as `2 * ∫_0^∞ exp(-y u^x) cos(2π w u) du`. -/
private lemma fourier_exp_neg_mul_abs_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℝ) :
    𝓕 (fun u : ℝ => (Real.exp (-y * |u| ^ x) : ℂ)) w =
      ((2 * ∫ u in Ioi (0 : ℝ), Real.exp (-y * u ^ x) * Real.cos (2 * π * w * u) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint_pos : IntegrableOn (fun u : ℝ => Real.exp (-y * u ^ x)) (Ioi 0) := by
    simpa [Real.rpow_zero] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := x) (s := 0) (b := y) (by norm_num) hx hy
  have hint_real : Integrable (fun u : ℝ => Real.exp (-y * |u| ^ x)) := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-y * |u| ^ x)) (Ioi 0) :=
      IntegrableOn.congr_fun hint_pos (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
    have h2 : IntegrableOn (fun u : ℝ => Real.exp (-y * |u| ^ x)) (Iic 0) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let m : MeasurableEmbedding fun u : ℝ => -u := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
      exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h1
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h2.union h1
  have hint_c : Integrable (fun u : ℝ =>
      Complex.exp (↑(-2 * π * u * w) * Complex.I) * (Real.exp (-y * |u| ^ x) : ℂ)) := by
    refine hint_real.mono' ?_ ?_
    · have hc : Continuous (fun u : ℝ =>
          Complex.exp (↑(-2 * π * u * w) * Complex.I) * (Real.exp (-y * |u| ^ x) : ℂ)) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp ((Real.continuous_rpow_const hx.le).comp continuous_abs |>.const_mul (-y))))
      exact hc.aestronglyMeasurable
    · filter_upwards with u
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  have hre : (∫ u : ℝ, Complex.exp (↑(-2 * π * u * w) * Complex.I) • (Real.exp (-y * |u| ^ x) : ℂ)).re =
      2 * ∫ u in Ioi (0 : ℝ), Real.exp (-y * u ^ x) * Real.cos (2 * π * w * u) := by
    have hsmul : (fun u : ℝ => Complex.exp (↑(-2 * π * u * w) * Complex.I) • (Real.exp (-y * |u| ^ x) : ℂ)) =
        fun u : ℝ => Complex.exp (↑(-2 * π * u * w) * Complex.I) * (Real.exp (-y * |u| ^ x) : ℂ) := rfl
    rw [hsmul, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    have hfun : (fun u : ℝ => Complex.reCLM (Complex.exp (↑(-2 * π * u * w) * Complex.I) *
        (Real.exp (-y * |u| ^ x) : ℂ))) =
        fun u : ℝ => Real.exp (-y * |u| ^ x) * Real.cos (2 * π * w * |u|) := by
      ext u
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu, show -2 * π * u * w = -(2 * π * w * u) by ring, Real.cos_neg, mul_comm]
      · rw [abs_of_neg hu, show 2 * π * w * -u = -2 * π * u * w by ring, mul_comm]
    rw [hfun]
    exact integral_comp_abs (f := fun u : ℝ => Real.exp (-y * u ^ x) * Real.cos (2 * π * w * u))
  have him : (∫ u : ℝ, Complex.exp (↑(-2 * π * u * w) * Complex.I) • (Real.exp (-y * |u| ^ x) : ℂ)).im = 0 := by
    have hsmul : (fun u : ℝ => Complex.exp (↑(-2 * π * u * w) * Complex.I) • (Real.exp (-y * |u| ^ x) : ℂ)) =
        fun u : ℝ => Complex.exp (↑(-2 * π * u * w) * Complex.I) * (Real.exp (-y * |u| ^ x) : ℂ) := rfl
    rw [hsmul, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_c]
    have hfun : (fun u : ℝ => Complex.imCLM (Complex.exp (↑(-2 * π * u * w) * Complex.I) *
        (Real.exp (-y * |u| ^ x) : ℂ))) =
        fun u : ℝ => -Real.exp (-y * |u| ^ x) * Real.sin (2 * π * w * u) := by
      ext u
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, Complex.exp_ofReal_mul_I_im]
      rw [show -2 * π * u * w = -(2 * π * w * u) by ring, Real.sin_neg]
      ring
    rw [hfun]
    have hneg : ∫ u : ℝ, -Real.exp (-y * |u| ^ x) * Real.sin (2 * π * w * u) =
        -(∫ u : ℝ, -Real.exp (-y * |u| ^ x) * Real.sin (2 * π * w * u)) := by
      rw [← integral_neg]
      conv_lhs => rw [← integral_neg_eq_self (fun u : ℝ => -Real.exp (-y * |u| ^ x) * Real.sin (2 * π * w * u))]
      congr 1; ext u
      rw [abs_neg, show 2 * π * w * -u = -(2 * π * w * u) by ring, Real.sin_neg]; ring
    linarith
  exact Complex.ext (by simpa using hre) (by simpa using him)

private lemma case_small_x {x : ℝ} (hx2 : 2 < x) (hx5 : x < 5 / 2) :
    ∃ y : ℝ, 0 < y ∧ B x y + 1 / 2 < A x y := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  obtain ⟨α₀, C, hα₀, hC, hI⟩ := integral_exp_mul_cos_neg_and_bound hx2 hx5
  let y : ℝ := min (α₀ * (2 * π) ^ x) 1
  have hy : 0 < y := lt_min (mul_pos hα₀ (Real.rpow_pos_of_pos (by positivity) x)) one_pos
  refine ⟨y, hy, ?_⟩
  let f : ℝ → ℂ := fun u => (Real.exp (-y * |u| ^ x) : ℂ)
  have hFf_nz : ∀ n : ℤ, n ≠ 0 →
      (𝓕 f n).im = 0 ∧
      -(2 * C * y / (2 * π) ^ (x + 1)) * (|(n : ℝ)|) ^ (-(x + 1)) ≤ (𝓕 f n).re ∧
      (𝓕 f n).re < 0 := by
    intro n hn
    have hna : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hna1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    let ω : ℝ := 2 * π * |(n : ℝ)|
    have hω : 0 < ω := by positivity
    have hF := fourier_exp_neg_mul_abs_rpow hx0 hy (n : ℝ)
    have hcos_eq : ∫ u in Ioi (0 : ℝ), Real.exp (-y * u ^ x) * Real.cos (2 * π * (n : ℝ) * u) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-y * u ^ x) * Real.cos (ω * u) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      rcases le_or_gt (0 : ℝ) (n : ℝ) with hnn | hnn
      · simp [ω, abs_of_nonneg hnn]
      · have harg : ω * u = -(2 * π * (n : ℝ) * u) := by
          simp only [ω, abs_of_neg hnn]; ring
        rw [harg, Real.cos_neg]
    let α : ℝ := y / ω ^ x
    have hα_pos : 0 < α := div_pos hy (Real.rpow_pos_of_pos hω x)
    have hα_le : α ≤ α₀ := by
      have h1 : (2 * π) ^ x ≤ ω ^ x := by
        refine Real.rpow_le_rpow (by positivity) ?_ hx0.le
        have : 2 * π * 1 ≤ 2 * π * |(n : ℝ)| := mul_le_mul_of_nonneg_left hna1 (by positivity)
        simpa [ω] using this
      have hy_le : y ≤ α₀ * (2 * π) ^ x := min_le_left _ _
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hω x)]
      calc y ≤ α₀ * (2 * π) ^ x := hy_le
        _ ≤ α₀ * ω ^ x := mul_le_mul_of_nonneg_left h1 hα₀.le
    have hscale : ∫ u in Ioi (0 : ℝ), Real.exp (-y * u ^ x) * Real.cos (ω * u) =
        ω⁻¹ * ∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ x) * Real.cos s := by
      have h := integral_comp_mul_left_Ioi
        (fun s : ℝ => Real.exp (-α * s ^ x) * Real.cos s) 0 hω
      rw [mul_zero, smul_eq_mul] at h
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      congr 2
      rw [Real.mul_rpow hω.le hu.out.le]
      simp only [α]
      field_simp [(Real.rpow_pos_of_pos hω x).ne']
    have ⟨hI_lb, hI_neg⟩ := hI α hα_pos hα_le
    refine ⟨?_, ?_, ?_⟩
    · rw [hF, Complex.ofReal_im]
    · rw [hF, Complex.ofReal_re, hcos_eq, hscale]
      have hmul : 2 * (ω⁻¹ * (-C * α)) ≤ 2 * (ω⁻¹ * ∫ s in Ioi (0 : ℝ), Real.exp (-α * s ^ x) * Real.cos s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_lb (inv_nonneg.mpr hω.le)) (by norm_num)
      have heq_rhs : 2 * (ω⁻¹ * (-C * α)) =
          -(2 * C * y / (2 * π) ^ (x + 1)) * |(n : ℝ)| ^ (-(x + 1)) := by
        simp only [α, ω]
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) hna.le,
            Real.rpow_add (by positivity : (0 : ℝ) < 2 * π), Real.rpow_one,
            Real.rpow_neg hna.le, Real.rpow_add hna, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * π) x).ne',
          (Real.rpow_pos_of_pos hna x).ne', hna.ne', Real.pi_pos.ne']
      linarith
    · rw [hF, Complex.ofReal_re, hcos_eq, hscale]
      exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (inv_pos.mpr hω) hI_neg)
  have hFf_sum : Summable fun n : ℤ => 𝓕 f n := by
    have hp : Summable fun n : ℤ => |(n : ℝ)| ^ (-(x + 1)) :=
      Real.summable_abs_int_rpow (by linarith : 1 < x + 1)
    refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => (2 * C * y / (2 * π) ^ (x + 1)) * |(n : ℝ)| ^ (-(x + 1)))
      (hp.mul_left _) ?_
    have hmem : ({0}ᶜ : Set ℤ) ∈ cofinite := Filter.mem_cofinite.mpr (by simp)
    filter_upwards [hmem] with n hn
    have hnz : n ≠ 0 := hn
    obtain ⟨him, hre_lb, hre_neg⟩ := hFf_nz n hnz
    have hnorm : ‖𝓕 f n‖ = -(𝓕 f n).re := by
      have : 𝓕 f n = ((𝓕 f n).re : ℂ) := Complex.ext rfl (by simpa using him)
      conv_lhs => rw [this]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre_neg]
    rw [hnorm]
    linarith
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp
        ((Real.continuous_rpow_const hx0.le).comp continuous_abs |>.const_mul (-y)))
  have hf_decay : f =O[cocompact ℝ] fun u : ℝ => |u| ^ (-(2 : ℝ)) := by
    have htop : (fun u : ℝ => Real.exp (-y * u ^ x)) =O[atTop] fun u : ℝ => u ^ (-(2 : ℝ)) := by
      have h0 : Tendsto (fun u : ℝ => u ^ (2 : ℝ) * Real.exp (-y * u ^ x)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_atTop hx1 hy 2
      rw [IsBigO]
      refine ⟨1, ?_⟩
      rw [IsBigOWith]
      filter_upwards [h0.eventually (Metric.ball_mem_nhds 0 one_pos), eventually_gt_atTop (0 : ℝ)] with u hu hu0
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)] at hu
      rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
        Real.rpow_neg hu0.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hu0 2)]
      linarith
    rw [cocompact_eq_atBot_atTop, isBigO_sup]
    constructor
    · rw [isBigO_iff] at htop ⊢
      obtain ⟨K, hK⟩ := htop
      refine ⟨K, ?_⟩
      filter_upwards [(tendsto_neg_atBot_atTop.eventually hK), eventually_lt_atBot (0 : ℝ)] with u hu hu0
      have hpos : 0 < -u := neg_pos.mpr hu0
      simpa only [f, Complex.norm_real, abs_of_neg hu0, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] using hu
    · rw [isBigO_iff] at htop ⊢
      obtain ⟨K, hK⟩ := htop
      refine ⟨K, ?_⟩
      filter_upwards [hK, eventually_gt_atTop (0 : ℝ)] with u hu hu0
      simpa only [f, Complex.norm_real, abs_of_pos hu0, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] using hu
  have hP0 := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont one_lt_two hf_decay hFf_sum 0
  have hPhalf := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont one_lt_two hf_decay hFf_sum (1 / 2)
  -- Split ℤ into nonnegative (`Ici 0`) and negative (`(Ici 0)ᶜ`) integers via Equiv
  let ePos : ℕ ≃ (Set.Ici (0 : ℤ)) :=
    { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
      invFun := fun z => z.1.toNat
      left_inv := fun n => Int.toNat_natCast n
      right_inv := fun z => Subtype.ext (Int.toNat_of_nonneg z.2) }
  let eNeg : ℕ ≃ ((Set.Ici (0 : ℤ))ᶜ : Set ℤ) :=
    { toFun := fun n => ⟨-((n : ℤ) + 1), by simp only [Set.mem_compl_iff, Set.mem_Ici]; omega⟩
      invFun := fun z => (-z.1 - 1).toNat
      left_inv := fun n => by dsimp only; omega
      right_inv := fun z => by
        apply Subtype.ext
        have hz : ¬ 0 ≤ z.1 := z.2
        dsimp only; omega }
  have hsum_f0_r : Summable fun n : ℤ => Real.exp (-y * |(n : ℝ)| ^ x) := by
    have hsumB := exp_neg_mul_rpow_summable_nat hx1.le hy 1 (by norm_num)
    have hpos : Summable fun z : Set.Ici (0 : ℤ) => Real.exp (-y * |(z.1 : ℝ)| ^ x) := by
      rw [← ePos.summable_iff]
      refine (summable_nat_add_iff 1).mp ?_
      refine hsumB.congr (fun n => ?_)
      simp only [Function.comp_def, ePos, Equiv.coe_fn_mk]
      congr 2; push_cast; rw [abs_of_pos (by positivity)]
    have hneg : Summable fun z : ((Set.Ici (0 : ℤ))ᶜ : Set ℤ) => Real.exp (-y * |(z.1 : ℝ)| ^ x) := by
      rw [← eNeg.summable_iff]
      refine hsumB.congr (fun n => ?_)
      simp only [Function.comp_def, eNeg, Equiv.coe_fn_mk, Int.cast_neg, Int.cast_add,
        Int.cast_natCast, Int.cast_one, abs_neg]
      congr 2; rw [abs_of_pos (by positivity)]
    exact (summable_subtype_and_compl (s := Set.Ici (0 : ℤ))).mp ⟨hpos, hneg⟩
  have hsum_fhalf_r : Summable fun n : ℤ => Real.exp (-y * |(1 / 2 : ℝ) + (n : ℝ)| ^ x) := by
    have hsumA := exp_neg_mul_rpow_summable_nat hx1.le hy (1 / 2) (by norm_num)
    have hpos : Summable fun z : Set.Ici (0 : ℤ) => Real.exp (-y * |(1 / 2 : ℝ) + (z.1 : ℝ)| ^ x) := by
      rw [← ePos.summable_iff]
      refine hsumA.congr (fun n => ?_)
      simp only [Function.comp_def, ePos, Equiv.coe_fn_mk, Int.cast_natCast]
      congr 3; rw [abs_of_pos (by positivity)]; ring
    have hneg : Summable fun z : ((Set.Ici (0 : ℤ))ᶜ : Set ℤ) => Real.exp (-y * |(1 / 2 : ℝ) + (z.1 : ℝ)| ^ x) := by
      rw [← eNeg.summable_iff]
      refine hsumA.congr (fun n => ?_)
      simp only [Function.comp_def, eNeg, Equiv.coe_fn_mk, Int.cast_neg, Int.cast_add,
        Int.cast_natCast, Int.cast_one]
      congr 3
      rw [show (1 / 2 : ℝ) + -((n : ℝ) + 1) = -((n : ℝ) + 1 / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
    exact (summable_subtype_and_compl (s := Set.Ici (0 : ℤ))).mp ⟨hpos, hneg⟩
  have hsum_f0 : Summable fun n : ℤ => f (0 + n) := by
    have := Complex.ofRealCLM.summable hsum_f0_r
    exact this.congr (fun n => by simp only [f, Complex.ofRealCLM_apply, zero_add])
  have hsum_fhalf : Summable fun n : ℤ => f (1 / 2 + n) := by
    have := Complex.ofRealCLM.summable hsum_fhalf_r
    exact this.congr (fun n => by simp only [f, Complex.ofRealCLM_apply])
  have hLHS0 : (∑' n : ℤ, f (0 + n)).re = 1 + 2 * B x y := by
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_f0]
    have hre_f : (fun n : ℤ => Complex.reCLM (f (0 + n))) = fun n : ℤ => Real.exp (-y * |(n : ℝ)| ^ x) := by
      ext n; simp only [f, Complex.reCLM_apply, Complex.ofReal_re, zero_add]
    rw [hre_f]
    have hsplit : ∑' n : ℤ, Real.exp (-y * |(n : ℝ)| ^ x) =
        (∑' z : Set.Ici (0 : ℤ), Real.exp (-y * |(z.1 : ℝ)| ^ x)) +
        ∑' z : ((Set.Ici (0 : ℤ))ᶜ : Set ℤ), Real.exp (-y * |(z.1 : ℝ)| ^ x) :=
      ((hsum_f0_r.subtype (Set.Ici (0 : ℤ))).tsum_add_tsum_compl (hsum_f0_r.subtype _)).symm
    rw [hsplit, ← ePos.tsum_eq, ← eNeg.tsum_eq]
    have hpos_sum : (∑' n : ℕ, Real.exp (-y * |((ePos n).1 : ℝ)| ^ x)) = 1 + B x y := by
      have hsub : Summable fun n : ℕ => Real.exp (-y * |(n : ℝ)| ^ x) :=
        ((hsum_f0_r.subtype (Set.Ici (0 : ℤ))).comp_injective ePos.injective).congr
          (fun n => by simp only [Function.comp_def, ePos, Equiv.coe_fn_mk, Int.cast_natCast])
      have h1 : (∑' n : ℕ, Real.exp (-y * |((ePos n).1 : ℝ)| ^ x)) =
          ∑' n : ℕ, Real.exp (-y * |(n : ℝ)| ^ x) :=
        tsum_congr (fun n => by simp only [ePos, Equiv.coe_fn_mk, Int.cast_natCast])
      rw [h1, hsub.tsum_eq_zero_add]
      simp only [Nat.cast_zero, abs_zero, Real.zero_rpow hx0.ne', mul_zero, Real.exp_zero]
      congr 1
      refine tsum_congr (fun n => ?_)
      simp only [Nat.cast_add, Nat.cast_one]
      congr 2; rw [abs_of_pos (by positivity)]
    have hneg_sum : (∑' n : ℕ, Real.exp (-y * |((eNeg n).1 : ℝ)| ^ x)) = B x y := by
      unfold B
      refine tsum_congr (fun n => ?_)
      simp only [eNeg, Equiv.coe_fn_mk, Int.cast_neg, Int.cast_add, Int.cast_natCast,
        Int.cast_one, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    rw [hpos_sum, hneg_sum]; ring
  have hLHShalf : (∑' n : ℤ, f (1 / 2 + n)).re = 2 * A x y := by
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_fhalf]
    have hre_f : (fun n : ℤ => Complex.reCLM (f (1 / 2 + n))) =
        fun n : ℤ => Real.exp (-y * |(1 / 2 : ℝ) + (n : ℝ)| ^ x) := by
      ext n; simp only [f, Complex.reCLM_apply, Complex.ofReal_re]
    rw [hre_f]
    have hsplit : ∑' n : ℤ, Real.exp (-y * |(1 / 2 : ℝ) + (n : ℝ)| ^ x) =
        (∑' z : Set.Ici (0 : ℤ), Real.exp (-y * |(1 / 2 : ℝ) + (z.1 : ℝ)| ^ x)) +
        ∑' z : ((Set.Ici (0 : ℤ))ᶜ : Set ℤ), Real.exp (-y * |(1 / 2 : ℝ) + (z.1 : ℝ)| ^ x) :=
      ((hsum_fhalf_r.subtype (Set.Ici (0 : ℤ))).tsum_add_tsum_compl (hsum_fhalf_r.subtype _)).symm
    rw [hsplit, ← ePos.tsum_eq, ← eNeg.tsum_eq]
    have hpos_sum : (∑' n : ℕ, Real.exp (-y * |(1 / 2 : ℝ) + ((ePos n).1 : ℝ)| ^ x)) = A x y := by
      unfold A
      refine tsum_congr (fun n => ?_)
      simp only [ePos, Equiv.coe_fn_mk, Int.cast_natCast]
      congr 3; rw [abs_of_pos (by positivity)]; ring
    have hneg_sum : (∑' n : ℕ, Real.exp (-y * |(1 / 2 : ℝ) + ((eNeg n).1 : ℝ)| ^ x)) = A x y := by
      unfold A
      refine tsum_congr (fun n => ?_)
      simp only [eNeg, Equiv.coe_fn_mk, Int.cast_neg, Int.cast_add, Int.cast_natCast,
        Int.cast_one]
      congr 3
      rw [show (1 / 2 : ℝ) + -((n : ℝ) + 1) = -((n : ℝ) + 1 / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
    rw [hpos_sum, hneg_sum]; ring
  have hfourier_half : ∀ n : ℤ,
      (fourier n ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) = if Even n then 1 else -1 := by
    intro n
    rw [fourier_coe_apply]
    have harg : (2 * ↑π * Complex.I * ↑n * ↑(1 / 2 : ℝ) / ↑(1 : ℝ) : ℂ) = ↑n * (↑π * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    by_cases he : Even n
    · simp only [he, ↓reduceIte]
      exact he.neg_one_zpow
    · simp only [he, ↓reduceIte]
      exact (Int.not_even_iff_odd.mp he).neg_one_zpow
  have hfourier_zero : ∀ n : ℤ, (fourier n ((0 : ℝ) : UnitAddCircle) : ℂ) = 1 := by
    intro n
    rw [fourier_coe_apply]
    simp
  have hsum_R0 : Summable fun n : ℤ => 𝓕 f n * (fourier n ((0 : ℝ) : UnitAddCircle) : ℂ) := by
    simpa [hfourier_zero] using hFf_sum
  have hsum_Rhalf : Summable fun n : ℤ => 𝓕 f n * (fourier n ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) := by
    refine Summable.of_norm_bounded (g := fun n => ‖𝓕 f n‖) hFf_sum.norm (fun n => ?_)
    rw [norm_mul, hfourier_half n]
    split_ifs <;> simp
  have hdiff_c : (∑' n : ℤ, f (1 / 2 + n)) - (∑' n : ℤ, f (0 + n)) =
      ∑' n : ℤ, (𝓕 f n * ((fourier n ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) - 1)) := by
    rw [hPhalf, hP0, ← hsum_Rhalf.tsum_sub hsum_R0]
    refine tsum_congr (fun n => ?_)
    rw [hfourier_zero]; ring
  have hsum_diff : Summable fun n : ℤ => 𝓕 f n * ((fourier n ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) - 1) := by
    have := hsum_Rhalf.sub hsum_R0
    refine this.congr (fun n => ?_)
    rw [hfourier_zero]; ring
  have hdiff_re : 2 * A x y - (1 + 2 * B x y) =
      ∑' n : ℤ, (𝓕 f n * ((fourier n ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) - 1)).re := by
    have h1 := congr_arg Complex.re hdiff_c
    rw [Complex.sub_re, hLHShalf, hLHS0, ← Complex.reCLM_apply,
      Complex.reCLM.map_tsum hsum_diff] at h1
    simpa [Complex.reCLM_apply] using h1
  have hterm_val : ∀ n : ℤ,
      (𝓕 f n * ((fourier n ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) - 1)).re =
      if Even n then 0 else -2 * (𝓕 f n).re := by
    intro n
    rw [hfourier_half n]
    by_cases he : Even n
    · simp [he]
    · simp only [he, ↓reduceIte]
      have : (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hterm_nonneg : ∀ n : ℤ,
      0 ≤ (𝓕 f n * ((fourier n ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) - 1)).re := by
    intro n
    rw [hterm_val n]
    by_cases he : Even n
    · simp [he]
    · simp only [he, ↓reduceIte]
      have hnz : n ≠ 0 := by intro h0; subst h0; exact he ⟨0, rfl⟩
      have hneg := (hFf_nz n hnz).2.2
      linarith
  have hsum_re : Summable fun n : ℤ =>
      (𝓕 f n * ((fourier n ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) - 1)).re :=
    Complex.reCLM.summable hsum_diff
  have h1_le := hsum_re.le_tsum (1 : ℤ) (fun n _ => hterm_nonneg n)
  have h1_pos : 0 < (𝓕 f (1 : ℤ) * ((fourier (1 : ℤ) ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) - 1)).re := by
    rw [hterm_val 1]
    have hnot : ¬ Even (1 : ℤ) := by decide
    simp only [hnot, ↓reduceIte]
    have hneg := (hFf_nz 1 one_ne_zero).2.2
    linarith
  linarith

end Helpers

end OMA.S_mo_487221

theorem OMA.solution : type_of% @OMA.S_mo_487221.main := by
  intro x hx
  by_cases h : (5 : ℝ) / 2 ≤ x
  · exact ⟨2, by norm_num, OMA.S_mo_487221.case_large_x h⟩
  · push Not at h
    exact OMA.S_mo_487221.case_small_x hx h
