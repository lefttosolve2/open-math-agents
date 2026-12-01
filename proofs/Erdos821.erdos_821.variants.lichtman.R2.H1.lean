import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R2.H1 := by
  unfold OMA.R_Erdos821_erdos_821_variants_lichtman_R2.H1
  rintro ⟨a, b, hb, hab, hinf⟩
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have habR : (71568 : ℝ) * b < 100000 * a := by exact_mod_cast hab
  refine ⟨(a : ℝ) / b, ?_, hinf.mono ?_⟩
  · rw [gt_iff_lt, lt_div_iff₀ hb0]
    linarith
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have h1 : (n : ℝ) ^ a < (Erdos821.g n : ℝ) ^ b := by exact_mod_cast hn
    have e : (n : ℝ) ^ ((a : ℝ) / b) = ((n : ℝ) ^ a) ^ ((b : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hn0, Real.rpow_natCast]
    rw [e]
    calc ((n : ℝ) ^ a) ^ ((b : ℝ)⁻¹) < ((Erdos821.g n : ℝ) ^ b) ^ ((b : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (pow_nonneg hn0 _) h1 (inv_pos.mpr hb0)
      _ = (Erdos821.g n : ℝ) := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)
