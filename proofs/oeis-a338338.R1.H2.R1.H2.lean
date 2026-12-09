import OMAReductions.R_oeis_a338338_R1_H2_R1

open OMA.R_oeis_a338338_R1_H2_R1

/-- Matching prime supports have the same constraints on every prime run. -/
theorem OMA.solution : OMA.R_oeis_a338338_R1_H2_R1.H2 := by
  intro a valid greedy n m hn hm lt same
  by_contra! missed
  have equiv (p : ℕ) (hp : p.Prime) : p ∣ m ↔ p ∣ a n := by
    constructor
    · intro div
      have mem := Nat.mem_primeFactors.mpr ⟨hp,div,hm.ne'⟩
      rw [same] at mem
      exact (Nat.mem_primeFactors.mp mem).2.1
    · intro div
      have mem := Nat.mem_primeFactors.mpr ⟨hp,div,(valid.1 n hn).ne'⟩
      rw [← same] at mem
      exact (Nat.mem_primeFactors.mp mem).2.1
  apply lt.not_ge
  exact greedy n hn m hm missed
    (fun p hp h hd short => (equiv p hp).mpr (must_follow valid hp h hd short))
    (fun p hp h h₁ h₂ h₃ dm => must_stop valid hp h h₁ h₂ h₃ ((equiv p hp).mp dm))
