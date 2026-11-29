import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Kummer: every base-`p` carry of `n + n` is counted by `v_p` of the central binomial. -/

open Finset Nat

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n hp
  have : Fact p.Prime := ⟨hp⟩
  rw [factorization_def _ hp, centralBinom_eq_two_mul_choose, two_mul]
  have hb : log p (n + n) < log p (n + n) + 1 := lt_succ_self _
  rw [padicValNat_choose' hb]
  have hset :
      (Icc 1 (log p (n + n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
        ({i ∈ Ico 1 (log p (n + n) + 1) | p ^ i ≤ n % p ^ i + n % p ^ i} : Finset ℕ) := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hcarry⟩
      exact ⟨⟨hlo, Nat.lt_succ_of_le hhi⟩, by simpa [two_mul] using hcarry⟩
    · rintro ⟨⟨hlo, hhi⟩, hcarry⟩
      exact ⟨⟨hlo, Nat.le_of_lt_succ hhi⟩, by simpa [two_mul] using hcarry⟩
  simp [hset]
