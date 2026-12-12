import OMAReductions.R_oeis_a176547_R1_H2_R1

private lemma np {n : ℕ} {P : Prop} (d : ℕ) (h : n.Prime) (hd : d ∣ n := by decide) (h1 : 1 < d := by norm_num)
    (h2 : d < n := by decide) : P := by
  exfalso; rcases h.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a176547_R1_H2_R1.H2 := by
  intro p hp1000 hpPrime hpMod h
  have hp : p = 1 ∨ p = 37 ∨ p = 73 ∨ p = 109 ∨ p = 145 ∨ p = 181 ∨
      p = 217 ∨ p = 253 ∨ p = 289 ∨ p = 325 ∨ p = 361 ∨ p = 397 ∨
      p = 433 ∨ p = 469 ∨ p = 505 ∨ p = 541 ∨ p = 577 ∨ p = 613 ∨
      p = 649 ∨ p = 685 ∨ p = 721 ∨ p = 757 ∨ p = 793 ∨ p = 829 ∨
      p = 865 ∨ p = 901 ∨ p = 937 ∨ p = 973 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hpPrime
  exacts [np 223 h, np 439 h, np 745988807 h, np 43441 h, np 2383 h, np 22086765417396827057 h,
    np 4312790327 h, np 3463 h, np 44599476833089207 h, np 9815263 h, np 72953 h, np 28111 h]
