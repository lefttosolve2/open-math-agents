import OMAReductions.R_arxiv_2604_14639_R1_H3_R3_H2_R1_H2_R1

/-!
# A tie forces divisibility by the entire weight power

Credit: @tyagishubham177
Related: https://isitsolved.com/journal/2611.00225/a-tie-congruence-and-all-exponent-peak-certificates-for

The old numerator is one modulo the weight. Cancel it from
the cross-product identity before reducing the denominator
difference. The new numerator term contains the full power.
-/

open Finset OMA.S_arxiv_2604_14639

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1_H2_R1.H1 := by
  intro m l a k tie
  let F := fun (n i : ℕ) => (n.choose i * a^i)^l
  let S := fun (n r : ℕ) => ∑ i ∈ range (r+1), F n i
  have realRatio (r : ℕ) : x m l a r = (S m r : ℝ) / (S r r : ℝ) := by
    dsimp only [x, S, F]
    push_cast
    <;> rfl
  have splitZero (n r : ℕ) :
      S n r = (∑ i ∈ range r, F n (i+1)) + 1 := by
    unfold S
    rw [sum_range_succ']
    simp [F]
  have nz (r : ℕ) : (S r r : ℝ) ≠ 0 := by
    have pos : 0 < S r r := by rw [splitZero]; omega
    exact_mod_cast pos.ne'
  rw [realRatio k, realRatio (k+1)] at tie
  have cross : S m k * S (k+1) (k+1) = S m (k+1) * S k k := by
    exact_mod_cast (div_eq_div_iff (nz k) (nz (k+1))).mp tie
  have cop : Nat.Coprime (a^l) (S m k) := by
    rw [splitZero, add_comm]
    have div : a^l ∣ ∑ i ∈ range k, F m (i+1) := by
      apply dvd_sum
      intro i _
      dsimp only [F]
      rw [pow_succ a, ← mul_assoc, mul_pow]
      exact dvd_mul_left _ _
    rw [Nat.coprime_add_iff_left div]
    simp
  have extra : F m (k+1) = (m.choose (k+1))^l * (a^l)^(k+1) := by
    dsimp only [F]
    rw [mul_pow, ← pow_mul, Nat.mul_comm (k+1) l, pow_mul]
  have step : S m (k+1) = S m k + F m (k+1) := sum_range_succ _ _
  rw [step, add_mul, extra] at cross
  change (a^l)^(k+1) ∣ S (k+1) (k+1) - S k k
  apply (cop.pow_left (k+1)).dvd_of_dvd_mul_left
  rw [Nat.mul_sub, cross, Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
