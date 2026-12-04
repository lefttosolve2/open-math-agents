import OMAReductions.R_oeis_a220091_R1

-- Entry i is the smallest eligible q for 8070 + 2 * i.
private def qWitnesses : List ℕ :=
  [17, 3, 5, 7, 397, 593, 23, 3, 5, 7, 3, 3,
   5, 3, 5, 7, 313, 3, 5, 7, 17, 23, 3, 5,
   7, 3, 5, 7, 3, 5, 7, 373, 17, 47, 397, 17,
   103, 907, 23, 47, 3, 5, 7, 103, 47, 107, 103, 3,
   5, 7, 3, 5, 3, 5, 7, 313, 3, 5, 7, 17,
   23, 103, 3, 5, 7, 107, 23, 103, 137, 17, 283, 3,
   5, 7, 47, 103, 3, 3, 5, 7, 107, 23, 3, 3,
   5, 3, 5, 7, 3, 5, 7, 373, 17, 23, 577, 17,
   313, 103, 3, 5, 7]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem qWitnesses_correct {i : ℕ} (hi : i < 101) :
    let n := 8070 + 2 * i
    let q := qWitnesses.getD i 0
    let p := n - q
    p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q := by
  interval_cases i <;> dsimp [qWitnesses, List.getD]
  all_goals norm_num

theorem OMA.solution : OMA.R_oeis_a220091_R1.H1 := by
  intro n hn h
  rcases h with ⟨heven, hlo⟩ | ⟨_, hlo⟩
  · have hmod := Nat.even_iff.mp heven
    let i := (n - 8070) / 2
    have hib : i < 101 := by
      dsimp [i]
      omega
    have hi : n = 8070 + 2 * i := by
      dsimp [i]
      omega
    obtain ⟨hp, hq, hlt, hleft, hright, hsum⟩ := qWitnesses_correct hib
    exact ⟨_, _, hp, hq, hlt, hleft, hright, by
      simpa only [hmod, zero_mul, add_zero] using hi.trans hsum⟩
  · omega
