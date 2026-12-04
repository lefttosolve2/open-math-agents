import OMAStatements.S_arxiv_2304_10344
import Mathlib

/-!
On `(0, 1)` the transformed boundary is
`log((p/(1-p))^e / b(p)) = e · log(p/(1-p)) - log b(p)` with `e = σ²/(2α) > 0`.
The odds `p/(1-p)` are strictly increasing and positive, so the first term is strictly
increasing; `b` is positive and antitone, so `-log b` is monotone. Hence the sum is strictly
increasing. Right-continuity of `b` (and positivity) gives right-continuity of `log b`, and the
first term is continuous, so the sum is right-continuous.
-/

open OMA.S_arxiv_2304_10344

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_10344.main := by
  intro σ α hσ hα b hb_pos hb_mono hb_right
  set e := σ ^ 2 / (2 * α) with he
  have he0 : 0 < e := by positivity
  -- Closed form on the open unit interval.
  have hform : ∀ p ∈ probabilities,
      transformedBoundary σ α b p = e * Real.log (p / (1 - p)) - Real.log (b p) := by
    intro p hp
    obtain ⟨h0, h1⟩ := hp
    have hodd : 0 < p / (1 - p) := div_pos h0 (by linarith)
    simp only [transformedBoundary]
    rw [Real.log_div (Real.rpow_pos_of_pos hodd e).ne' (hb_pos p ⟨h0, h1⟩).ne',
      Real.log_rpow hodd]
  -- The odds are strictly increasing on `(0, 1)`.
  have hodds : StrictMonoOn (fun p : ℝ => p / (1 - p)) probabilities := by
    intro x hx y hy hxy
    obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy
    simp only
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rw [hform x hx, hform y hy]
    have hlog : Real.log (x / (1 - x)) < Real.log (y / (1 - y)) :=
      Real.log_lt_log (div_pos hx.1 (by linarith [hx.2])) (hodds hx hy hxy)
    have hb : Real.log (b y) ≤ Real.log (b x) :=
      Real.log_le_log (hb_pos y hy) (hb_mono hx hy hxy.le)
    nlinarith
  · intro p hp
    -- Use the closed form near `p` (within the set it agrees).
    have hcont : ContinuousWithinAt
        (fun q => e * Real.log (q / (1 - q)) - Real.log (b q)) (probabilities ∩ Set.Ici p) p := by
      have hp1 : (1 - p) ≠ 0 := by linarith [hp.2]
      have hodd : p / (1 - p) ≠ 0 := div_ne_zero hp.1.ne' hp1
      apply ContinuousWithinAt.sub
      · apply ContinuousAt.continuousWithinAt
        apply ContinuousAt.mul continuousAt_const
        exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id) hp1).log hodd
      · exact (hb_right p hp).log (hb_pos p hp).ne'
    refine hcont.congr (fun q hq => hform q hq.1) (hform p hp)
