import OMAStatements.S_arxiv_2511_14757
import Mathlib

-- Proof against a statement another account has sent (pull request 149610); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_14757.main)`.

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14757.main := by
  intro d η s hη hs x y p
  have h1s : 0 < 1 - s := by linarith
  set c := 2 * η * (1 - s) with hc_def
  have hc : 0 < c := by positivity
  set K := (2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2) with hK_def
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hg : (fun z => Real.log (p z)) =
      fun z => Real.log K + (-(1 / c)) * ‖z - y‖ ^ 2 := by
    funext z
    simp only [p]
    rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hg]
  have h1 := ((hasFDerivAt_id x).sub_const y).norm_sq
  have h2 := (h1.const_mul (-(1 / c))).const_add (Real.log K)
  set v : EuclideanSpace ℝ (Fin d) := (-(1 / c) * 2) • (x - y) with hv
  have hG : HasGradientAt (fun z => Real.log K + (-(1 / c)) * ‖z - y‖ ^ 2) v x := by
    have e : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) v =
        (-(1 / c)) • (2 • (innerSL ℝ (x - y)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) := by
      ext w
      simp [hv, real_inner_smul_left]
      ring
    rw [hasGradientAt_iff_hasFDerivAt, e]
    exact h2
  rw [hG.gradient, hv, smul_smul, show y - x = -(x - y) by abel, smul_neg, ← neg_smul]
  congr 1
  rw [hc_def]
  field_simp
