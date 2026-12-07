import OMAReductions.R_oeis_a240697_R1_H1_R1

-- Credit: @para1lel

theorem OMA.solution : OMA.R_oeis_a240697_R1_H1_R1.H1 := by
  intro n p q hp3 hq3 hp hp6 hq hq6 hs hc
  have hp2 := hp.eq_two_or_odd
  have hq2 := hq.eq_two_or_odd
  have hqne : q≠2 := by rintro rfl; exact (by decide : ¬Nat.Prime 8) hq6
  have cases : (n%6=0 ∧ p+5=n ∧ q+1=n) ∨ (n%6=3 ∧ p+2=n ∧ q+4=n) := by omega
  rcases cases with ⟨hn,ha,hb⟩|⟨hn,ha,hb⟩
  · refine ⟨by simp [hn]; omega,Or.inl ⟨hn,?_,?_,?_,?_⟩⟩
    · convert hp using 1; omega
    · convert hq using 1; omega
    · convert hp6 using 1; omega
    · convert hq6 using 1; omega
  · refine ⟨by simp [hn]; omega,Or.inr ⟨hn,?_,?_,?_,?_⟩⟩
    · convert hq using 1; omega
    · convert hp using 1; omega
    · convert hq6 using 1; omega
    · convert hp6 using 1; omega
