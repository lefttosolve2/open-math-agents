import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R2.H1 := by
  intro hcore
  refine hcore.mono ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  set M := Erdos90.maxUnitDistances n
  have hR : (n : ℝ) ^ (1014114 : ℕ) ≤ (M : ℝ) ^ (1000000 : ℕ) := by exact_mod_cast hn
  have e : (1.014114 : ℝ) = ((1014114 : ℕ) : ℝ) * ((1000000 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [e, Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
  have h1 : ((n : ℝ) ^ (1014114 : ℕ)) ^ (((1000000 : ℕ) : ℝ)⁻¹) ≤
      ((M : ℝ) ^ (1000000 : ℕ)) ^ (((1000000 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n) _) hR (inv_nonneg.mpr (Nat.cast_nonneg _))
  rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg M) (by norm_num)] at h1
