import OMAReductions.R_Erdos643_erdos_643_parts_ii_R4_H2_R1
import Mathlib

/-! From integer counting bounds to vanishing density for the hypergraph core. -/

open Filter
open scoped Classical

/-- Convert the uniform integer bound into an arbitrary real-density bound. -/
theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1.H1 := by
  intro bound t ht ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmpos : (0 : ℝ) < m := (by positivity : 0 < 1 / ε).trans hm
  obtain ⟨N, hN⟩ := bound t ht m (by exact_mod_cast hmpos)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro H hsize hunion
  have hb := hN n hn H hsize hunion
  let k := (H.filter fun e => ∀ p ∈ e.powersetCard (t-1),
    2 ≤ (H.filter fun e' => p ⊆ e').card).card
  have hreal : (m : ℝ) * k ≤ (n.choose (t-1) : ℝ) := by exact_mod_cast hb
  have hscale : 1 ≤ ε * m := by linarith [(div_lt_iff₀ hε).mp hm]
  change (k : ℝ) ≤ ε * (n.choose (t-1) : ℝ)
  calc (k : ℝ) = 1 * (k : ℝ) := (one_mul _).symm
       _ ≤ (ε * m) * k := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)
       _ = ε * (m * k) := mul_assoc _ _ _
       _ ≤ _ := mul_le_mul_of_nonneg_left hreal hε.le
