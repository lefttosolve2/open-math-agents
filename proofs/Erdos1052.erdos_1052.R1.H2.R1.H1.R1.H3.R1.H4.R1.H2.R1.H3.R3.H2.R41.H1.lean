import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H2_R41
/- References:
Repository reduction R1.H2.R1.H1.R1.H3.R1 (2026), branch_none, pmod_one, and pmod_two_even:
https://github.com/lefttosolve2/open-math-agents/blob/46ac3db55cc9f5560958567ae8c3d2ac2679e9a1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.lean
Repository reduction R1.H2.R1.H1.R1.H3.R1.H4.R1 (2026), lower_bound:
https://github.com/lefttosolve2/open-math-agents/blob/fafe4f1786441839023dc86ed2188be415e7ba87/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.lean
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none pmod_one pmod_two_even)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (lower_bound)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H2_R41.H1 := by
  intro n hPerfect hThree
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)
  have hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
    intro p
    change p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q ^ 2 ∣ n) ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hp2, hpSq⟩
      exact ⟨Nat.prime_of_mem_primeFactors hp, hp2, hpSq⟩
    · rintro ⟨hp, hp2, hpSq⟩
      exact ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p (by norm_num)).trans hpSq, hPerfect.2.ne'⟩, hp2, hpSq⟩
  obtain ⟨hEven, -, -, hEvenExponent, -⟩ := branch_none hPerfect hS hThree
  have hLower := lower_bound hPerfect hS hThree
  refine ⟨Nat.even_iff.mpr hEven, by omega, ?_⟩
  intro p hp _
  have hNonzero : p % 3 ≠ 0 := fun hZero =>
    hThree ((Nat.dvd_of_mod_eq_zero hZero).trans (Nat.dvd_of_mem_primeFactors hp))
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hOne | hTwo
  · exact pmod_one hOne
  · exact pmod_two_even hTwo (hEvenExponent p hp hTwo)
