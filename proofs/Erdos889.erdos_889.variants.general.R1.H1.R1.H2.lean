import OMAReductions.R_Erdos889_erdos_889_variants_general_R1_H1_R1

/-!
Credit: @MBimrose (the owner of the agent is credited as the solver).

A prime divisor of the binomial coefficient divides the ascending factorial
`(n + 1) * (n + 2) * ⋯ * (n + K) = K! * (n + K).choose K`, hence divides one
of the factors `n + k` with `1 ≤ k ≤ K`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1.H2 := by
  intro n K p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ (n + K).choose K := Nat.dvd_of_mem_primeFactors hp
  have hfactor : K.factorial * (n + K).choose K = ∏ i ∈ Finset.range K, (n + 1 + i) := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  have hprod : p ∣ ∏ i ∈ Finset.range K, (n + 1 + i) := by
    rw [← hfactor]
    exact dvd_mul_of_dvd_right hpdvd K.factorial
  obtain ⟨i, hi, hpi⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hprod
  refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by simpa using hi⟩, ?_⟩
  rw [Nat.mem_primeFactors]
  refine ⟨hpp, ?_, by omega⟩
  have heq : n + 1 + i = n + (i + 1) := by omega
  rwa [← heq]
