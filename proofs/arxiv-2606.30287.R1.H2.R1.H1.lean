import OMAReductions.R_arxiv_2606_30287_R1_H2_R1

/-!
# Arithmetic separation for a threshold event

Credit: @tyagishubham177

If no singleton succeeds, the probability numerator is divisible by
the square of the reduced bias numerator. Equality would force that
numerator to divide a power of its coprime denominator.
-/

open Finset

private lemma separatedNumerator (a b r N : ℕ)
    (ha : 1 < a) (cop : a.Coprime b) (dvd : a ^ 2 ∣ N)
    (weak : a * b ^ r ≤ N) : a * b ^ r + a ≤ N := by
  have ha0 : 0 < a := by omega
  rw [pow_two] at dvd
  have first : a ∣ N := dvd_trans (dvd_mul_right a a) dvd
  obtain ⟨q, hq⟩ := first
  rw [hq] at dvd weak ⊢
  have hq' : a ∣ q := Nat.dvd_of_mul_dvd_mul_left ha0 dvd
  have lower : b ^ r ≤ q := (Nat.mul_le_mul_left_iff ha0).mp weak
  have ne : b ^ r ≠ q := by
    intro e
    rw [← e] at hq'
    have h := (cop.pow_right r).eq_one_of_dvd hq'
    omega
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left a (by omega)

theorem OMA.solution : OMA.R_arxiv_2606_30287_R1_H2_R1.H1 := by
  intro a b m F ha cop size weak
  refine separatedNumerator a b (m - 1) _ ha cop ?_ weak
  refine Finset.dvd_sum ?_
  intro S hS
  exact dvd_mul_of_dvd_left (pow_dvd_pow a (size S hS)) _
