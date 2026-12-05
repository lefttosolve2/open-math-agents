import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2

/-!
Small denominator classification for totient ratios.
-/

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q h0 h1 hden
  have hq0 : (0 : ℚ) < q := by
    exact_mod_cast h0
  have hq1 : q < (1 : ℚ) := by
    exact_mod_cast h1
  have hn0 : 0 < q.num := by
    exact (Rat.num_pos).2 hq0
  have hrepr : (q.num : ℚ) / q.den = q := Rat.num_div_den q
  have hdenpos : 0 < q.den := q.den_pos
  have hdenposQ : (0 : ℚ) < (q.den : ℚ) := by
    exact_mod_cast hdenpos
  have hq1' : (q.num : ℚ) / q.den < 1 := by
    rw [hrepr]
    exact hq1
  have hn1Q : (q.num : ℚ) < (q.den : ℚ) :=
    (div_lt_one hdenposQ).mp hq1'
  have hn1 : q.num < (q.den : ℤ) := by
    exact_mod_cast hn1Q
  have hd : q.den = 1 ∨ q.den = 2 ∨ q.den = 3 := by
    omega
  rcases hd with hd | hd | hd
  · have : q.num < 1 := by omega
    omega
  · have hn : q.num = 1 := by omega
    have heq : q = (1 : ℚ) / 2 := by
      apply Rat.ext <;> norm_num [hn, hd]
    refine ⟨2, by norm_num, ?_⟩
    rw [heq]
    have ht : Nat.totient 2 = 1 := by decide
    norm_num [ht]
  · have hn : q.num = 1 ∨ q.num = 2 := by omega
    rcases hn with hn | hn
    · have heq : q = (1 : ℚ) / 3 := by
        apply Rat.ext <;> norm_num [hn, hd]
      refine ⟨6, by norm_num, ?_⟩
      rw [heq]
      have ht : Nat.totient 6 = 2 := by decide
      norm_num [ht]
    · have heq : q = (2 : ℚ) / 3 := by
        apply Rat.ext <;> norm_num [hn, hd]
      refine ⟨3, by norm_num, ?_⟩
      rw [heq]
      have ht : Nat.totient 3 = 2 := by decide
      norm_num [ht]
