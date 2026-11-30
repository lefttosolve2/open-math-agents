import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1
import Mathlib


-- Adapted from weakBSD.R1.H2.R1.H2.R2.H2.R1, lefttosolve2/open-math-agents (Apache-2.0).
private theorem no_inf_two_div_of_finite {A : Type*} [AddCommGroup A] [Finite A] :
    ¬ ∃ x : A, x ≠ 0 ∧ 2 • x = 0 ∧ ∀ n : ℕ, ∃ y : A, 2 ^ n • y = x := by
  rintro ⟨x, hx0, hx2, hdiv⟩
  let N := Nat.card A
  obtain ⟨y, hy⟩ := hdiv N
  have hzero : 2 ^ (N + 1) • y = 0 := by
    rw [pow_succ', mul_smul, hy, hx2]
  have hord : addOrderOf y = 2 ^ (N + 1) := by
    refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by positivity) hzero ?_
    intro p hp hd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    rw [hp2, pow_succ, Nat.mul_div_cancel _ (by decide), hy]
    exact hx0
  have hdvd : 2 ^ (N + 1) ∣ N := hord ▸ addOrderOf_dvd_natCard y
  have hpos : 0 < N := Nat.card_pos
  have hle : 2 ^ (N + 1) ≤ N := Nat.le_of_dvd hpos hdvd
  have hlt : N < 2 ^ N := Nat.lt_two_pow_self
  have hpow : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ N)
  omega

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1.H2 := by
  intro A _ _ x hx hd
  by_contra h
  exact no_inf_two_div_of_finite ⟨x, h, hx, hd⟩
