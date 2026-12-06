import OMAStatements.S_arxiv_1907_11633

/-!
# Proof of arxiv-1907.11633

Proves the pointwise conjugate Poisson kernel identity from Hong--Liu--Ma Lemma 3.4:
rewriting `{y | |x| > ε * y}` as `Set.Iio (|x| / ε)` reduces the integral over `Set.Ioi 0`
to `∫ y in (0 : ℝ)..(|x| / ε), (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)`, which is evaluated by the
Fundamental Theorem of Calculus with antiderivative `y ↦ -(1 / x) / (1 + y ^ 2)`.
-/

namespace OMA.P_arxiv_1907_11633

open MeasureTheory Set

end OMA.P_arxiv_1907_11633

open OMA.S_arxiv_1907_11633 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  set b : ℝ := |x| / ε
  have hb_nonneg : 0 ≤ b := div_nonneg (abs_nonneg x) hε.le
  have hset : {y : ℝ | |x| > ε * y} = Iio b := by
    ext y
    exact (lt_div_iff₀' hε).symm
  have hind : (∫ y in Ioi (0 : ℝ),
      ({y : ℝ | |x| > ε * y}).indicator
        (fun y => (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) y) =
      ∫ y in (0 : ℝ)..b, (1 / x) * (2 * y / (1 + y ^ 2) ^ 2) := by
    rw [hset, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    have hvol : (volume.restrict (Ioo (0 : ℝ) b)) = volume.restrict (Ioc 0 b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [hvol, ← intervalIntegral.integral_of_le hb_nonneg]
  let F : ℝ → ℝ := fun y => -(1 / x) * (1 + y ^ 2)⁻¹
  have hF_deriv : ∀ y ∈ uIcc (0 : ℝ) b,
      HasDerivAt F ((1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) y := by
    intro y _
    have hpow : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * y) y :=
      ((hasDerivAt_pow 2 y).const_add 1).congr_deriv (by ring)
    have hden_ne : 1 + y ^ 2 ≠ 0 := by positivity
    have hinv : HasDerivAt (fun t : ℝ => (1 + t ^ 2)⁻¹) (-(2 * y) / (1 + y ^ 2) ^ 2) y :=
      hpow.inv hden_ne
    exact (hinv.const_mul (-(1 / x))).congr_deriv (by ring)
  have hcont : Continuous (fun y : ℝ => (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) := by
    refine continuous_const.mul ((continuous_const.mul continuous_id).div ?_ ?_)
    · exact (continuous_const.add (continuous_id.pow 2)).pow 2
    · intro y; positivity
  have hint : IntervalIntegrable (fun y : ℝ => (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) volume 0 b :=
    hcont.intervalIntegrable 0 b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  rw [hind, hftc]
  dsimp [F]
  have hb_eq : b ^ 2 = x ^ 2 / ε ^ 2 := by
    dsimp [b]
    rw [div_pow, sq_abs]
  have hden1 : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + b ^ 2 ≠ 0 := by positivity
  rw [hb_eq] at hden2 ⊢
  field_simp [hε.ne', hx, hden1, hden2]
  ring
