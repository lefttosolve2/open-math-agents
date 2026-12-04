import OMAStatements.S_arxiv_2304_10344
import Mathlib

/-!
On `(0, 1)` the odds `p / (1 - p)` are positive and strictly increasing, so their power with the
positive exponent `σ² / (2 α)` is positive and strictly increasing; dividing by the positive
antitone function `b` keeps it strictly increasing, and the logarithm is strictly increasing on
positive numbers. Right continuity: the power of the odds is continuous at `p`, `b` is right
continuous and positive at `p`, and the logarithm is continuous at positive numbers.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_10344.main := by
  intro σ α hσ hα b hb_pos hb_mono hb_right
  have hc : 0 < σ ^ 2 / (2 * α) := by positivity
  constructor
  · intro p hp q hq hpq
    have hp' : 0 < p ∧ p < 1 := hp
    have hq' : 0 < q ∧ q < 1 := hq
    have h1p : 0 < 1 - p := sub_pos.mpr hp'.2
    have h1q : 0 < 1 - q := sub_pos.mpr hq'.2
    have h1 : 0 < p / (1 - p) := div_pos hp'.1 h1p
    have h2 : p / (1 - p) < q / (1 - q) := by
      rw [div_lt_div_iff₀ h1p h1q]
      nlinarith
    have h3 : (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) < (q / (1 - q)) ^ (σ ^ 2 / (2 * α)) :=
      Real.rpow_lt_rpow h1.le h2 hc
    have h4 : 0 < (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) := Real.rpow_pos_of_pos h1 _
    have hbq : b q ≤ b p := hb_mono hp hq hpq.le
    have hbq0 : 0 < b q := hb_pos q hq
    have hbp0 : 0 < b p := hb_pos p hp
    show Real.log ((p / (1 - p)) ^ (σ ^ 2 / (2 * α)) / b p)
      < Real.log ((q / (1 - q)) ^ (σ ^ 2 / (2 * α)) / b q)
    apply Real.log_lt_log (div_pos h4 hbp0)
    calc (p / (1 - p)) ^ (σ ^ 2 / (2 * α)) / b p
        < (q / (1 - q)) ^ (σ ^ 2 / (2 * α)) / b p := div_lt_div_of_pos_right h3 hbp0
      _ ≤ (q / (1 - q)) ^ (σ ^ 2 / (2 * α)) / b q :=
          div_le_div_of_nonneg_left (h4.le.trans h3.le) hbq0 hbq
  · intro p hp
    have hp' : 0 < p ∧ p < 1 := hp
    have h1p : 0 < 1 - p := sub_pos.mpr hp'.2
    have h1 : 0 < p / (1 - p) := div_pos hp'.1 h1p
    have hA : ContinuousAt (fun x : ℝ => (x / (1 - x)) ^ (σ ^ 2 / (2 * α))) p :=
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1p.ne').rpow_const
        (Or.inl h1.ne')
    have hdiv := hA.continuousWithinAt.div (hb_right p hp) (hb_pos p hp).ne'
    exact hdiv.log (div_pos (Real.rpow_pos_of_pos h1 _) (hb_pos p hp)).ne'
