import OMAStatements.S_mo_302846
open OMA.S_mo_302846
open MeasureTheory
open scoped ENNReal
namespace OMAAux_S_mo_302846
open MeasureTheory
open scoped ENNReal
theorem main_aux :
    (∀ (u v : ℝ → ℝ), u =ᵐ[volume] v → functional u = functional v) ∧
    (∀ (u : ℝ → ℝ) (z : ℝ), functional (fun x => u (x - z)) = functional u) ∧
    ¬ ∃ f : ℝ × ℝ → ℝ≥0∞, Measurable f ∧
      ∀ u : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) u → HasCompactSupport u →
        functional u = ∫⁻ x, f (u x, deriv u x)  := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    unfold functional
    rw [integral_congr_ae (h.mono fun x hx => by simp [hx] : (fun x => |u x|) =ᵐ[volume] fun x => |v x|)]
  · intro u z
    unfold functional
    rw [integral_sub_right_eq_self (fun x => |u x|) z]
  · rintro ⟨f, hf, h⟩
    let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    set u1 : ℝ → ℝ := fun x => φ x with hu1
    set u2 : ℝ → ℝ := fun x => φ (x - 10) with hu2
    have hc1 : ContDiff ℝ (↑(⊤ : ℕ∞)) u1 := φ.contDiff
    have hc2 : ContDiff ℝ (↑(⊤ : ℕ∞)) u2 := φ.contDiff.comp (contDiff_id.sub contDiff_const)
    have hs1 : HasCompactSupport u1 := φ.hasCompactSupport
    have hs2 : HasCompactSupport u2 := by
      have := φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (10 : ℝ))
      exact this
    have z1 : ∀ y : ℝ, 2 < y → u1 y = 0 := by
      intro y hy
      refine φ.zero_of_le_dist ?_
      show (2 : ℝ) ≤ dist y 0
      rw [Real.dist_eq, sub_zero]
      exact le_trans hy.le (le_abs_self y)
    have z2 : ∀ y : ℝ, y < 8 → u2 y = 0 := by
      intro y hy
      refine φ.zero_of_le_dist ?_
      show (2 : ℝ) ≤ dist (y - 10) 0
      rw [Real.dist_eq, sub_zero]
      exact le_trans (by linarith) (neg_le_abs _)
    have h00 : f (0, 0) = 0 := by
      have h0 := h (fun _ => 0) contDiff_const HasCompactSupport.zero
      unfold functional at h0
      simp only [abs_zero, integral_zero, deriv_const', lintegral_const] at h0
      rw [Real.volume_univ] at h0
      have h0' : f (0, 0) * ⊤ = 0 := by
        rw [← h0]; simp
      rcases mul_eq_zero.mp h0' with h' | h'
      · exact h'
      · exact absurd h' ENNReal.top_ne_zero
    have hpt : ∀ x, f ((u1 + u2) x, deriv (u1 + u2) x)
        = f (u1 x, deriv u1 x) + f (u2 x, deriv u2 x) := by
      intro x
      rcases lt_or_ge x 5 with hx | hx
      · have e2 : u2 =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (show x < 8 by linarith)] with y hy
          exact z2 y hy
        have e : (u1 + u2) =ᶠ[nhds x] u1 := by
          filter_upwards [e2] with y hy
          simp [hy]
        have a1 : u2 x = 0 := e2.self_of_nhds
        have a2 : deriv u2 x = 0 := by rw [e2.deriv_eq]; simp
        rw [e.self_of_nhds, e.deriv_eq, a1, a2, h00, add_zero]
      · have e1 : u1 =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds (show 2 < x by linarith)] with y hy
          exact z1 y hy
        have e : (u1 + u2) =ᶠ[nhds x] u2 := by
          filter_upwards [e1] with y hy
          simp [hy]
        have a1 : u1 x = 0 := e1.self_of_nhds
        have a2 : deriv u1 x = 0 := by rw [e1.deriv_eq]; simp
        rw [e.self_of_nhds, e.deriv_eq, a1, a2, h00, zero_add]
    have H := h (u1 + u2) (hc1.add hc2) (hs1.add hs2)
    have H1 := h u1 hc1 hs1
    have H2 := h u2 hc2 hs2
    have hm : Measurable fun x => f (u1 x, deriv u1 x) :=
      hf.comp (hc1.continuous.measurable.prodMk (measurable_deriv u1))
    rw [lintegral_congr hpt, lintegral_add_left hm, ← H1, ← H2] at H
    have n1 : ∀ x, 0 ≤ u1 x := fun x => φ.nonneg
    have n2 : ∀ x, 0 ≤ u2 x := fun x => φ.nonneg
    have i1 : Integrable u1 volume := hc1.continuous.integrable_of_hasCompactSupport hs1
    have i2 : Integrable u2 volume := hc2.continuous.integrable_of_hasCompactSupport hs2
    have I1 : (∫ x, |u1 x|) = ∫ x, u1 x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => abs_of_nonneg (n1 x))
    have I2 : (∫ x, |u2 x|) = ∫ x, u1 x := by
      have : (∫ x, |u2 x|) = ∫ x, u2 x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => abs_of_nonneg (n2 x))
      rw [this]
      exact integral_sub_right_eq_self u1 (10 : ℝ)
    have I12 : (∫ x, |(u1 + u2) x|) = 2 * ∫ x, u1 x := by
      have : (∫ x, |(u1 + u2) x|) = ∫ x, (u1 x + u2 x) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          abs_of_nonneg (add_nonneg (n1 x) (n2 x)))
      rw [this, integral_add i1 i2]
      have : (∫ x, u2 x) = ∫ x, u1 x := integral_sub_right_eq_self u1 (10 : ℝ)
      rw [this, two_mul]
    have Ipos : 0 < ∫ x, u1 x := φ.integral_pos
    unfold functional at H
    rw [I1, I2, I12, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)] at H
    nlinarith
end OMAAux_S_mo_302846

theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by exact @OMAAux_S_mo_302846.main_aux
