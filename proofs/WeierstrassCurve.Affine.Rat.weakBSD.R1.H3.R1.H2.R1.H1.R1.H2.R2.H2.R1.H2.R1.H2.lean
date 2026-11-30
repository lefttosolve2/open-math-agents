import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
Step `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2`:
the exponential-tail bound for a Fourier-type chart. Given `0 < β`, `b 0 = 0` and
`Summable (fun n => ‖b n‖ * exp (-(β n)))`, produce `D ≥ 0` with
`‖∑' n, b n * exp (-(β n)/y)‖ ≤ D * exp (-β / y)` for all `0 < y < 1`.

Proof: `exp (-(β n)/y) = exp (-β/y) * exp (-β(n-1)/y)`; since `b 0 = 0` the `n = 0`
term vanishes, and for `n ≥ 1`, `y < 1` makes `exp (-β(n-1)/y) ≤ exp (-β(n-1))`.
Summing and rewriting `exp (-β(n-1)) = exp β * exp (-β n)` gives the claim with
`D = exp β * ∑' n, ‖b n‖ * exp (-β n)`.
-/

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro β b hβ hb0 hsumm
  have hnorm : ∀ (t : ℝ), ‖(Real.exp t : ℂ)‖ = Real.exp t := fun t => by
    simp
  refine ⟨Real.exp β * ∑' n : ℕ, ‖b n‖ * Real.exp (-(β * (n : ℝ))),
    mul_nonneg (Real.exp_pos _).le
      (tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le), ?_⟩
  intro y hy0 hy1
  have hle_one : ∀ (x : ℝ), 0 ≤ x → x ≤ x / y := fun x hx => by
    rw [le_div_iff₀ hy0]; nlinarith
  have hdivneg : ∀ (t : ℝ), (-t) / y = -(t / y) := fun t => by ring
  -- (A) the `y`-dependent majorant is summable, dominated by the hypothesis
  have hA : Summable fun n : ℕ => ‖b n‖ * Real.exp (-(β * (n : ℝ)) / y) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (fun n => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          rw [hdivneg (β * (n : ℝ))]
          exact neg_le_neg (hle_one (β * (n : ℝ)) (mul_nonneg hβ.le (Nat.cast_nonneg n)))))
        (norm_nonneg _)) hsumm
  -- (B) the norms of the complex terms are summable
  have hB : Summable fun n : ℕ => ‖b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => by rw [norm_mul, hnorm]) hA
  -- (C) dropping `y` from the `(n-1)`-shifted exponent only increases the term
  have hC : ∀ n : ℕ, ‖b n‖ * Real.exp (-β * ((n : ℝ) - 1) / y) ≤
      ‖b n‖ * Real.exp (-β * ((n : ℝ) - 1)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hb0]
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have ht : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hn
        linarith
      have h2 : β * ((n : ℝ) - 1) ≤ β * ((n : ℝ) - 1) / y := hle_one _ (mul_nonneg hβ.le ht)
      rw [show (-β * ((n : ℝ) - 1)) / y = -(β * ((n : ℝ) - 1) / y) by ring,
        show (-β * ((n : ℝ) - 1)) = -(β * ((n : ℝ) - 1)) by ring]
      exact neg_le_neg h2
  -- the shifted series equals `exp β` times the original one
  have he : (fun n : ℕ => ‖b n‖ * Real.exp (-β * ((n : ℝ) - 1))) =
      fun n : ℕ => Real.exp β * (‖b n‖ * Real.exp (-(β * (n : ℝ)))) := by
    funext n
    have h2 : -β * ((n : ℝ) - 1) = β - β * (n : ℝ) := by ring
    have h3 : Real.exp (β - β * (n : ℝ)) =
        Real.exp β * Real.exp (-(β * (n : ℝ))) := by
      rw [Real.exp_sub, Real.exp_neg]
      field_simp
    rw [h2, h3, Real.exp_neg]
    field_simp
  have hsumm'' : Summable fun n : ℕ => ‖b n‖ * Real.exp (-β * ((n : ℝ) - 1)) := by
    rw [he]
    exact hsumm.mul_left (Real.exp β)
  have hsumm2 : Summable fun n : ℕ => ‖b n‖ * Real.exp (-β * ((n : ℝ) - 1) / y) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hC
      hsumm''
  -- the exponential splitting identity
  have hexp : ∀ (t : ℝ), -(β * t) / y = -β / y + (-β * (t - 1)) / y := by
    intro t
    field_simp
    ring
  have h2a : ∑' n : ℕ, ‖b n‖ * Real.exp (-(β * (n : ℝ)) / y)
      = Real.exp (-β / y) * ∑' n : ℕ, ‖b n‖ * Real.exp (-β * ((n : ℝ) - 1) / y) := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    rw [hexp (n : ℝ), Real.exp_add]
    ring
  refine le_trans (norm_tsum_le_tsum_norm hB) ?_
  calc ∑' n : ℕ, ‖b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)‖
      ≤ ∑' n : ℕ, ‖b n‖ * Real.exp (-(β * (n : ℝ)) / y) :=
        hB.tsum_le_tsum (fun n => le_of_eq (by rw [norm_mul, hnorm])) hA
    _ ≤ Real.exp (-β / y) * ∑' n : ℕ, ‖b n‖ * Real.exp (-β * ((n : ℝ) - 1)) := by
        rw [h2a]
        exact mul_le_mul_of_nonneg_left
          (hsumm2.tsum_le_tsum hC hsumm'') (Real.exp_nonneg _)
    _ = Real.exp (-β / y) * (Real.exp β * ∑' n : ℕ, ‖b n‖ * Real.exp (-(β * (n : ℝ)))) := by
        rw [he, tsum_mul_left]
    _ = (Real.exp β * ∑' n : ℕ, ‖b n‖ * Real.exp (-(β * (n : ℝ)))) * Real.exp (-β / y) :=
        by ring
