import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2

/-!
Every rational in the open unit interval with denominator at most three is a totient ratio.
-/

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q hpos hlt hden
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr (Rat.cast_pos.mp hpos)
  have hnum_lt : q.num < (q.den : ℤ) :=
    Rat.num_lt_denom_iff.mpr (by exact_mod_cast hlt)
  have hcases : (q.num = 1 ∧ q.den = 2) ∨
      (q.num = 1 ∧ q.den = 3) ∨ (q.num = 2 ∧ q.den = 3) := by omega
  rw [Rat.cast_def]
  rcases hcases with ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩
  · exact ⟨2, by decide, by norm_num [hn, hd, Nat.totient_two]⟩
  · have htotient : Nat.totient 6 = 2 := by decide +kernel
    exact ⟨6, by decide, by norm_num [hn, hd, htotient]⟩
  · have htotient : Nat.totient 3 = 2 := by decide +kernel
    exact ⟨3, by decide, by norm_num [hn, hd, htotient]⟩
