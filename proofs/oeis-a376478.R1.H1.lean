import OMAReductions.R_oeis_a376478_R1
import Mathlib

-- READY step oeis-a376478.R1.H1 | PR 116341 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a376478

theorem H1 : OMA.R_oeis_a376478_R1.H1 := by
  intro k hk he hs
  by_contra hne
  obtain ⟨m, rfl⟩ := he
  have hm : 2 ≤ m := by omega
  have hsub : ({1, m, m + m} : Finset ℕ) ⊆ (m + m).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨⟨2, by ring⟩, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have h3 : ∑ d ∈ ({1, m, m + m} : Finset ℕ), d = 1 + (m + (m + m)) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hle : ∑ d ∈ ({1, m, m + m} : Finset ℕ), d ≤ ∑ d ∈ (m + m).divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [ArithmeticFunction.sigma_one_apply] at hs
  have h2 : (m + m) / 2 = m := by omega
  omega

end LB5a376478

theorem OMA.solution : OMA.R_oeis_a376478_R1.H1 := LB5a376478.H1
