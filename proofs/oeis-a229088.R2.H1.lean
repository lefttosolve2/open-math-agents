import OMAReductions.R_oeis_a229088_R2

private theorem even_residues (u v j : ℕ) (hj : 0 < j) (hs : u + v = j + (2*j)*j) :
    u % (2*j) = v % (2*j) ↔ 4 * Nat.gcd u (2*j) = 2*j := by
  let r := u % (2*j)
  let t := v % (2*j)
  have hr : r < 2*j := Nat.mod_lt _ (by omega)
  have ht : t < 2*j := Nat.mod_lt _ (by omega)
  have hm : (r+t) % (2*j) = j := by
    dsimp [r,t]
    rw [← Nat.add_mod, hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hsum : r+t = j ∨ r+t = 3*j := by
    by_cases h : r+t < 2*j
    · exact Or.inl (by rwa [Nat.mod_eq_of_lt h] at hm)
    · rw [Nat.mod_eq_sub_mod (by omega : 2*j ≤ r+t),
          Nat.mod_eq_of_lt (by omega)] at hm
      exact Or.inr (by omega)
  have hg : Nat.gcd u (2*j) = Nat.gcd r (2*j) := by
    calc
      _ = Nat.gcd (2*j) u := Nat.gcd_comm _ _
      _ = _ := Nat.gcd_rec _ _
  rw [hg]
  change r = t ↔ _
  constructor
  · intro he
    let d := j / 2
    have hjd : j = 2*d := by dsimp [d]; omega
    rw [show 2*j = 4*d by omega]
    rcases hsum with h | h
    · have hrd : r = d := by omega
      simp [hrd]
    · have hrd : r = 3*d := by omega
      rw [hrd, Nat.gcd_mul_right]
      norm_num
  · intro h
    let d := Nat.gcd r (2*j)
    have hd : 4*d = 2*j := h
    have hdpos : 0 < d := by omega
    obtain ⟨q,hq⟩ := Nat.gcd_dvd_left r (2*j)
    change r = d*q at hq
    have hqsmall : q < 4 := by
      by_contra! hbig
      have hmul := Nat.mul_le_mul_left d hbig
      omega
    have hdg : d = Nat.gcd (d*q) (d*4) := by
      rw [← hq, show d*4 = 2*j by omega]
    rw [Nat.gcd_mul_left] at hdg
    interval_cases q <;> norm_num at hdg hq <;> omega

theorem OMA.solution : OMA.R_oeis_a229088_R2.H1 := by
  intro k hk he
  obtain ⟨j,hj⟩ := he
  obtain rfl : k = 2*j := by omega
  have hsum := OMA.R_oeis_a229088_R2.total (k := 2*j) (by omega)
  rw [show (2*j)*(2*j+1) = (j+(2*j)*j)*2 by ring, Nat.mul_div_cancel _ (by decide)] at hsum
  rw [OMA.S_oeis_a229088.IsTerm, and_iff_right (by omega)]
  exact even_residues _ _ j (by omega) hsum
