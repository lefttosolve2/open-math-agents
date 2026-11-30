import OMAReductions.R_oeis_a204844_R1

/-- First step of the A204844 reduction: 999331 belongs to S. Concretely,
999331 is prime, all six cyclic rotations of its decimal digits are prime, and
swapping the leading two digits gives 999313 = 7 * 142759, so 999331 is a
cyclic but not an absolute prime. -/

theorem OMA.solution : OMA.R_oeis_a204844_R1.H1 := by
  show 999331 ∈ OMA.S_oeis_a204844.S
  have hd : Nat.digits 10 999331 = [1, 3, 3, 9, 9, 9] := by decide
  have hl : (Nat.digits 10 999331).length = 6 := by decide
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i hi
    rw [hl] at hi
    match i, hi with
    | 0, _ => show Nat.Prime 999331; norm_num
    | 1, _ => show Nat.Prime 199933; norm_num
    | 2, _ => show Nat.Prime 319993; norm_num
    | 3, _ => show Nat.Prime 331999; norm_num
    | 4, _ => show Nat.Prime 933199; norm_num
    | 5, _ => show Nat.Prime 993319; norm_num
    | n+6, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 6 n))
  · intro habs
    unfold OMA.S_oeis_a204844.IsAbsolutePrime at habs
    rw [hd] at habs
    have hp := habs [3, 1, 3, 9, 9, 9] (List.Perm.swap 1 3 [3, 9, 9, 9])
    rcases (Nat.dvd_prime hp).mp
      (⟨142759, rfl⟩ : 7 ∣ Nat.ofDigits 10 [3, 1, 3, 9, 9, 9]) with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
