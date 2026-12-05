import OMAReductions.R_Erdos889_erdos_889_variants_general_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1.H2 := by
  intro n K p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hdvd, _⟩ := hp
  have h1 : p ∣ (n + 1).ascFactorial K := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left hdvd _
  rw [Nat.ascFactorial_eq_prod_range] at h1
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp h1
  rw [Finset.mem_range] at hi
  refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.mem_primeFactors]
  exact ⟨hpp, by rwa [show n + (i + 1) = n + 1 + i by omega], by omega⟩
