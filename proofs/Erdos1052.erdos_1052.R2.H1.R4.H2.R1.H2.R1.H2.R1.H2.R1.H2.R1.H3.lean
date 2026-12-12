import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @NathanNT
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro q p a hq h2 _ha
  let _ : Fact q.Prime := ⟨hq⟩
  let k := a.factorization q
  let x := p ^ (a / q ^ k)
  have he : x ^ (q ^ k) = p ^ a := by
    unfold x
    rw [← pow_mul, Nat.div_mul_cancel (Nat.ordProj_dvd a q)]
  change (1 + p ^ a).factorization q ≤ (1 + x).factorization q + k
  rw [← he]
  by_cases hd : q ∣ 1 + x ^ (q ^ k)
  · -- Frobenius fixes x in the prime field, so the shorter power also contributes.
    have hx : q ∣ 1 + x := by
      rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
      simpa only [Nat.cast_add, Nat.cast_pow, ZMod.pow_card_pow] using hd
    have ho := hq.odd_of_ne_two h2
    have h := padicValNat.pow_add_pow ho hx hq.not_dvd_one (ho.pow (n := k))
    rw [one_pow, ← Nat.factorization_def _ hq, ← Nat.factorization_def _ hq,
      ← Nat.factorization_def _ hq, hq.factorization_pow, Finsupp.single_eq_same] at h
    exact h.le
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _
