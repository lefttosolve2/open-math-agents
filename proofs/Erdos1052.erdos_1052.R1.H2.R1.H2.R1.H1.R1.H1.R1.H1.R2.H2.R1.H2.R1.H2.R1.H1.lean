import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
theorem sq_dvd_seed {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ (p * m) + 1) :
    p ^ 2 ∣ 2 ^ (p * m) + 1 := by
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have not2 : ¬ p ∣ 2 ^ m := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have base : p ∣ 2 ^ m + 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
    push_cast at hd ⊢
    rw [mul_comm, pow_mul, ZMod.pow_card] at hd
    exact hd
  have lte := padicValNat.pow_add_pow (x := 2 ^ m) (y := 1) hodd (by simpa using base) not2 hodd
  rw [one_pow, ← pow_mul, mul_comm m p] at lte
  have v1 : 1 ≤ padicValNat p (2 ^ m + 1) := one_le_padicValNat_of_dvd (by positivity) base
  have vp : padicValNat p p = 1 := padicValNat_self
  have two : 2 ≤ padicValNat p (2 ^ (p * m) + 1) := by omega
  exact (pow_dvd_pow p two).trans pow_padicValNat_dvd
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hn hp hp2 h1 hd ha
  have n0 : n ≠ 0 := hn.2.ne'
  have pos : 0 < padicValNat 2 n := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  obtain ⟨m, hm⟩ := ha
  have sq : p ^ 2 ∣ n := by
    have := sq_dvd_seed hp hp2 (hm ▸ hd)
    rw [← hm] at this
    exact this.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.seed_dvd hn pos)
  have := (hp.pow_dvd_iff_le_factorization n0).mp sq
  omega
