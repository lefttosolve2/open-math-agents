import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1
import Mathlib

/-!
Take `C = √K`. A degree below `√N` has square below `N`, so the natural-number hypothesis
applies and gives `c(G) ^ 2 ≤ K * N`, that is `c(G) ≤ √(K * N) = √K * √N`.
-/

open MeynielConjecture in
theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1.H1 := by
  rintro ⟨K, hK, h⟩
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr (by exact_mod_cast hK), ?_⟩
  intro N V _ G hconn hcard hdeg
  have hdeg' : ∀ v : V, (G.neighborSet v).ncard ^ 2 < N := by
    intro v
    have h1 := hdeg v
    have h0 : (0 : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) := Nat.cast_nonneg _
    have h2 : ((G.neighborSet v).ncard : ℝ) ^ 2 < (N : ℝ) := by
      calc ((G.neighborSet v).ncard : ℝ) ^ 2 < (Real.sqrt N) ^ 2 :=
            pow_lt_pow_left₀ h1 h0 (by norm_num)
        _ = N := Real.sq_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h2
  have hc := h N V G hconn hcard hdeg'
  have hc' : (copNumber G : ℝ) ^ 2 ≤ (K : ℝ) * N := by exact_mod_cast hc
  rw [← Real.sqrt_mul (Nat.cast_nonneg K)]
  exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hc'
