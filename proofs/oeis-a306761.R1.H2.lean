import OMAReductions.R_oeis_a306761_R1
import Mathlib

private lemma a306761_step {k p : ℕ}
    (h : (Nat.digits 10 (k / p)).sum = (Nat.digits 10 k).sum) : k / p ≡ k [MOD 9] := by
  have h1 := Nat.modEq_nine_digits_sum (k / p)
  have h2 := Nat.modEq_nine_digits_sum k
  rw [h] at h1
  exact h1.trans h2.symm

theorem OMA.solution : OMA.R_oeis_a306761_R1.H2 := by
  intro n k hk hev
  obtain ⟨_, hS⟩ := hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact dvd_zero _
  have h2mem : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hev.two_dvd, hpos.ne'⟩
  have e2 := a306761_step (hS 2 h2mem)
  obtain ⟨m, rfl⟩ := hev.two_dvd
  rw [Nat.mul_div_cancel_left m (by norm_num)] at e2
  have hm9 : 9 ∣ m := by
    have := (Nat.modEq_iff_dvd' (by omega)).mp e2
    omega
  have h3mem : 3 ∈ (2 * m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by omega, hpos.ne'⟩
  have e3 := a306761_step (hS 3 h3mem)
  obtain ⟨j, hj⟩ : 3 ∣ 2 * m := by omega
  rw [hj, Nat.mul_div_cancel_left j (by norm_num)] at e3
  have : 9 ∣ j := by
    have := (Nat.modEq_iff_dvd' (by omega)).mp e3
    omega
  rw [hj]
  omega
