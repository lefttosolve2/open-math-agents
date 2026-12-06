import OMAStatements.S_mse_903936
import Mathlib.Tactic

/-!
# Proof for MSE 903936 (Start-time slack convexity and maximum-slack task)

We prove `OMA.S_mse_903936.main`:
1. Convex combinations of feasible schedules `lo` and `hi` stay feasible, realizing every
   start time in `[lo v, hi v]`.
2. Direct evaluation on the 11-task schedule shows task `3` has unique maximum slack `28`.
-/

/-- Proves `OMA.S_mse_903936.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, by decide⟩
  intro V precedence duration deadline v lo hi hlo hhi hbound delay
  constructor
  · rintro ⟨s, hs, hsv⟩
    have hb := hbound s hs
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hd0, hdhi⟩
    by_cases hgap : hi v - lo v = 0
    · refine ⟨lo, hlo, ?_⟩
      linarith
    · have hgap_pos : 0 < hi v - lo v :=
        lt_of_le_of_ne (sub_nonneg.mpr (hbound hi hhi).1) (Ne.symm hgap)
      set θ : ℝ := delay / (hi v - lo v)
      have hθ0 : 0 ≤ θ := div_nonneg hd0 hgap_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hgap_pos).mpr hdhi
      have h1θ : 0 ≤ 1 - θ := by linarith
      refine ⟨fun u => (1 - θ) * lo u + θ * hi u, ⟨fun u => ⟨?_, ?_⟩, fun u w huw => ?_⟩, ?_⟩
      · exact add_nonneg (mul_nonneg h1θ (hlo.1 u).1) (mul_nonneg hθ0 (hhi.1 u).1)
      · have h1 := (hlo.1 u).2
        have h2 := (hhi.1 u).2
        nlinarith
      · have h1 := hlo.2 u w huw
        have h2 := hhi.2 u w huw
        nlinarith
      · dsimp only
        have hmul : θ * (hi v - lo v) = delay := div_mul_cancel₀ delay hgap
        linarith
