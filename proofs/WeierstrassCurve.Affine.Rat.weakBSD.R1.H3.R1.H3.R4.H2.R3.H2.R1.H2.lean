import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1

-- Credit: @eltociear
-- Let 2^a be the 2-part of |A| and m = |A| / 2^a (odd). Write x = 2^a • y; then m • x = |A| • y = 0, and since m = 2t+1 and 2 • x = 0, m • x = x, so x = 0.

namespace EltQ_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1

theorem t1 : ∀ (A : Type) [AddCommGroup A] [Finite A], ∀ x : A, (2 : ℕ) • x = 0 →
    (∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x) → x = 0 := by
  intro A _ _ x h2 hdiv
  set n := Nat.card A with hn
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  obtain ⟨y, hy⟩ := hdiv (n.factorization 2)
  have hodd : Odd (n / 2 ^ n.factorization 2) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn0)
  have hm : (n / 2 ^ n.factorization 2) • x = 0 := by
    rw [← hy, ← mul_nsmul', Nat.div_mul_cancel (Nat.ordProj_dvd n 2)]
    exact card_nsmul_eq_zero'
  obtain ⟨t, ht⟩ := hodd
  rw [ht, add_nsmul, one_nsmul, mul_comm, mul_nsmul, smul_comm 2 t x, h2, smul_zero, zero_add] at hm
  exact hm

end EltQ_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1.H2 := EltQ_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1.t1
