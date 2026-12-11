import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R1

-- Credit: @zainhash

/-!
# Meromorphic continuation and pole exclusion for the completed Hasse–Weil L-function

Potential automorphy and Brauer induction motivate separating the meromorphic
functional equation from pole exclusion. For the latter it suffices to bound
the values on a subsequence of horizontal samples approaching each point of
the closed band `1 ≤ Re s ≤ 3/2`. A meromorphic pole diverges along every
punctured sequence, and reflection handles the left side of the center.
-/

namespace OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R1_H2_R1

open Filter Set
open scoped Topology

private theorem tendsto_horizontal_samples (s : ℂ) :
    Tendsto (fun n : ℕ => s + ((n : ℂ) + 1)⁻¹) atTop (𝓝[≠] s) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
  · simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hinv
  · change s + ((n : ℂ) + 1)⁻¹ ≠ s
    exact add_ne_left.mpr (inv_ne_zero (Nat.cast_add_one_ne_zero n))

/-- A bounded subsequence on the chosen approach excludes any meromorphic pole. -/
theorem analyticAt_of_frequently_bounded {Λ : ℂ → ℂ} {s : ℂ}
    (hnf : MeromorphicNFAt Λ s)
    (hb : ∃ B : ℝ, ∃ᶠ n : ℕ in atTop, ‖Λ (s + ((n : ℂ) + 1)⁻¹)‖ ≤ B) :
    AnalyticAt ℂ Λ s := by
  rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt, ← not_lt]
  intro hpole
  obtain ⟨B, hB⟩ := hb
  have hdiv := (tendsto_cobounded_of_meromorphicOrderAt_neg hpole).comp
    (tendsto_horizontal_samples s)
  rw [← tendsto_norm_atTop_iff_cobounded] at hdiv
  obtain ⟨n, hn, hn'⟩ := (hB.and_eventually (hdiv.eventually_gt_atTop B)).exists
  exact (not_lt_of_ge hn) hn'

/-- A meromorphic completed L-function in normal form with its global functional
equation, holomorphic in the half-plane of absolute convergence. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ (c : ℝ) (w : ℂ) (Λ : ℂ → ℂ),
      0 < c ∧ w ^ 2 = 1 ∧ MeromorphicNFOn Λ univ ∧
      AnalyticOnNhd ℂ Λ {s : ℂ | (3 / 2 : ℝ) < s.re} ∧
      (∀ s : ℂ, Λ (2 - s) = w * Λ s) ∧
      ∀ s : ℂ, 2 < s.re →
        Λ s = (c : ℂ) ^ (-s) * Complex.Gamma s ^ Module.finrank ℚ K * E.LSeries s

/-- Sampled pole exclusion for any meromorphic continuation of the completed
Dirichlet series, on the half of the critical band to the right of the center. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
    (c : ℝ) (Λ : ℂ → ℂ), 0 < c → Meromorphic Λ →
    (∀ s : ℂ, 2 < s.re →
      Λ s = (c : ℂ) ^ (-s) * Complex.Gamma s ^ Module.finrank ℚ K * E.LSeries s) →
    ∀ s : ℂ, 1 ≤ s.re → s.re ≤ (3 / 2 : ℝ) →
      ∃ B : ℝ, ∃ᶠ n : ℕ in atTop, ‖Λ (s + ((n : ℂ) + 1)⁻¹)‖ ≤ B

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ E _
  obtain ⟨c, w, Λ, hc, hw, hnf, hright, hfe, hmatch⟩ := h1 K E
  have hmer : Meromorphic Λ := fun s => (hnf (mem_univ s)).meromorphicAt
  have hmiddle := h2 K E c Λ hc hmer hmatch
  have hright' (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ Λ s := by
    by_cases h : (3 / 2 : ℝ) < s.re
    · exact hright s h
    · exact analyticAt_of_frequently_bounded (hnf (mem_univ s)) (hmiddle s hs (le_of_not_gt h))
  have hwhole : ∀ s : ℂ, AnalyticAt ℂ Λ s := by
    intro s
    by_cases hs : 1 ≤ s.re
    · exact hright' s hs
    · have hs' : 1 ≤ (2 - s).re := by
        rw [Complex.sub_re, Complex.re_ofNat]
        linarith
      have hcomp : AnalyticAt ℂ (fun z : ℂ => Λ (2 - z)) s :=
        (hright' _ hs').comp (analyticAt_const.sub analyticAt_id)
      have hidentified : (fun z : ℂ => w * Λ (2 - z)) = Λ := by
        funext z
        rw [hfe, ← mul_assoc, ← pow_two, hw, one_mul]
      rw [← hidentified]
      exact analyticAt_const.mul hcomp
  exact ⟨c, w, Λ, hc, hw, fun s _ => (hwhole s).differentiableAt.differentiableWithinAt,
    fun s _ _ => hfe s, hmatch⟩

end OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R1_H2_R1
