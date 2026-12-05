import OMAReductions.R_Erdos458_erdos_458_R2

theorem OMA.solution : OMA.R_Erdos458_erdos_458_R2.H1 := by
  have hP : (Prime : ℕ → Prop) = Nat.Prime :=
    funext fun p => propext Nat.prime_iff.symm
  have hpos : 0 < Erdos458.lcm_upto 2 := by
    apply Nat.pos_of_ne_zero
    intro h0
    unfold Erdos458.lcm_upto at h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨x, hx, hx0⟩ := h0
    rw [Finset.mem_Icc] at hx
    simp only [id] at hx0
    omega
  unfold OMA.R_Erdos458_erdos_458_R2.H1
  rw [hP]
  show Erdos458.lcm_upto (Nat.nth Nat.Prime 1 - 1) <
    Nat.nth Nat.Prime 0 * Erdos458.lcm_upto (Nat.nth Nat.Prime 0)
  rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  show Erdos458.lcm_upto 2 < 2 * Erdos458.lcm_upto 2
  omega
