import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H1_R1

open ArithmeticFunction

/-- On an odd nonsquare, complementary divisors cancel in pairs modulo two. -/
private theorem even_divisor_sum {b : ℕ} (ho : Odd b) (hs : ¬ IsSquare b) :
    Even (sigma 1 b) := by
  have hb : b ≠ 0 := by
    have := Nat.odd_iff.mp ho
    omega
  rw [sigma_one_apply, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => b / d) ?_ ?_ ?_ ?_
  · intro d hd
    have h := Nat.dvd_of_mem_divisors hd
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
    exact (ho.of_dvd_nat h).add_odd (ho.of_dvd_nat (Nat.div_dvd_of_dvd h))
  · intro d hd _ he
    apply hs
    exact ⟨d, (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)).symm.trans
      (congrArg (fun x => x * d) he)⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hb⟩
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hb

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R3_H1_R1.H1 := by
  intro b ho hsum
  by_contra hs
  exact (Nat.not_even_iff_odd.mpr hsum) (even_divisor_sum ho hs)
