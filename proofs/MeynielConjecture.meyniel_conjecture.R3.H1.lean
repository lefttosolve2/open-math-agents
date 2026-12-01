import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3
import Mathlib

/-!
# Proof of `MeynielConjecture.meyniel_conjecture.R3.H1`

Bridge: from `c(G)^2 ≤ C |V|`, take square roots: `c(G) ≤ √C √|V| ≤ (√C + 1) √|V|`.
-/

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R3.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C + 1, by positivity, fun V _ G hG => ?_⟩
  have h := hC V G hG
  have hR : ((MeynielConjecture.copNumber G : ℝ))^2 ≤ (C:ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast h
  have h1 : (MeynielConjecture.copNumber G : ℝ) ≤ Real.sqrt C * Real.sqrt (Fintype.card V) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    calc (MeynielConjecture.copNumber G : ℝ)
        = Real.sqrt (((MeynielConjecture.copNumber G : ℝ))^2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hR
  have h2 : 0 ≤ Real.sqrt (Fintype.card V) := Real.sqrt_nonneg _
  nlinarith
