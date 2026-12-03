import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1
import Mathlib

-- Step EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R2.H2.R1.H1: hypothesis H1 of reduction EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R2.H2.R1

/-!
Bridge. Every prime in the listed range is at least `83`, so it is odd and not divisible by
`3`, hence `p % 6` is `1` or `5`. The hypothesis then gives `k` such that no `n` in
`[p ^ k, p ^ (k + 1))` has `p` dividing the numerator of `H_n`, which is exactly the claim for
the members of `harmonicNumDivisibleSet p`.
-/

open EswarathasanLevineConjecture in
theorem OMA.solution :
    OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1.H1 := by
  unfold OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1.H1
  intro h p hp hcase
  have hp83 : 83 ≤ p := by omega
  have h2 : p % 2 = 1 := by
    by_contra hc
    rcases hp.eq_one_or_self_of_dvd 2 (by omega) with e | e <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (by omega) with e | e <;> omega
  obtain ⟨k, -, hk⟩ := h p hp (by omega) hcase
  refine ⟨k, fun n hn hrange => ?_⟩
  exact hk n (Finset.mem_Ico.mpr hrange) hn.2
