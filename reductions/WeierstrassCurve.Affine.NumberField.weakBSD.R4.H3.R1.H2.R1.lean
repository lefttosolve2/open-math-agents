import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1

/-!
# Dyadic upper ratio estimate from central holomorphy (rank ≤ 1) and order lower bound (rank ≥ 2)

Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2.R1 of step
WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2.

Removes the dyadic sampling `z n = 1 + 2⁻¹^n`, the frequent-versus-eventual distinction, and the
identically-zero-germ (`meromorphicOrderAt L 1 = ⊤`) edge case using the analytic bridge from
@theopavlove (note #703219), splitting the remaining finite-order inequality `rank - 1 ≤ m` into:
* `H1`: holomorphy at `s = 1` (`0 ≤ m`) for curves of Mordell-Weil rank at most 1.
* `H2`: central order lower bound `rank - 1 ≤ m` for curves of Mordell-Weil rank at least 2.
-/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1

open Filter WeierstrassCurve
open scoped Topology

/-- Holomorphy at `s = 1` (no pole) for elliptic curves of Mordell-Weil rank at most 1. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point ≤ 1 →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) → (0 : ℤ) ≤ m

/-- Central order lower bound `rank - 1 ≤ ord_{s=1} L` for curves of Mordell-Weil rank at least 2. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      (Module.finrank ℤ E.Point : ℤ) - 1 ≤ m

/-- At a finite central order `m` with `r - 1 ≤ m`, the dyadic upper estimate holds eventually. -/
lemma dyadic_eventual_upper_of_order {L : ℂ → ℂ} {m : ℤ}
    (hL : MeromorphicAt L 1) (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) (r : ℕ)
    (h : (r : ℤ) - 1 ≤ m) :
    let z := fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n
    ∀ᶠ n in atTop, (2 : ℝ) ^ r * (‖L (z (n + 1))‖ / ‖L (z n)‖) ≤ 3 := by
  have hm' : (r : ℤ) - m ≤ 1 := by omega
  have hc : (2 : ℝ) ^ ((r : ℤ) - m) < 3 :=
    ((zpow_le_zpow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mpr hm').trans_lt (by norm_num)
  exact ((OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1.ratio_limit hL hm r).eventually_lt
    tendsto_const_nhds hc).mono fun _ hn => hn.«le»

/-- At order `⊤` (locally zero germ), the dyadic upper estimate holds eventually automatically. -/
lemma dyadic_eventual_upper_of_top {L : ℂ → ℂ}
    (htop : meromorphicOrderAt L 1 = ⊤) (r : ℕ) :
    let z := fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n
    ∀ᶠ n in atTop, (2 : ℝ) ^ r * (‖L (z (n + 1))‖ / ‖L (z n)‖) ≤ 3 := by
  intro z
  have hz := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1.sample_limit.eventually
    (meromorphicOrderAt_eq_top_iff.«mp» htop)
  filter_upwards [hz] with n hn
  change L (z n) = 0 at hn
  rw [hn, norm_zero, div_zero, mul_zero]
  norm_num

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1.H2 := by
  intro h₁ h₂ K _ _ _ E _ L hL
  by_cases htop : meromorphicOrderAt L 1 = ⊤
  · exact Filter.Eventually.frequently (dyadic_eventual_upper_of_top htop (Module.finrank ℤ E.Point))
  · obtain ⟨m, hm⟩ := WithTop.«ne_top_iff_exists».mp htop
    have hord : (Module.finrank ℤ E.Point : ℤ) - 1 ≤ m := by
      by_cases hr : Module.finrank ℤ E.Point ≤ 1
      · have hm0 : (0 : ℤ) ≤ m := h₁ K E L hL hr m hm.symm
        omega
      · have hr2 : 2 ≤ Module.finrank ℤ E.Point := by omega
        exact h₂ K E L hL hr2 m hm.symm
    exact Filter.Eventually.frequently
      (dyadic_eventual_upper_of_order (hL.1 1) hm.symm (Module.finrank ℤ E.Point) hord)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1
