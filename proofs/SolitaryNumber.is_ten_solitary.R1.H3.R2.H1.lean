import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R2
import Mathlib

set_option maxRecDepth 100000 in
lemma solitary_sum675 : ∑ i ∈ Nat.divisors 675, i = 1240 := by decide
set_option maxRecDepth 100000 in
lemma solitary_sum1125 : ∑ i ∈ Nat.divisors 1125, i = 2028 := by decide
set_option maxRecDepth 100000 in
lemma solitary_sum2925 : ∑ i ∈ Nat.divisors 2925, i = 5642 := by decide

/-- If `225 * k ∣ 225 * n` with large abundancy of `225 * k`, the bound fails. -/
lemma solitary_bound {n k s : ℕ} (hn : 0 < n) (hk : k ∣ n)
    (hs : ∑ i ∈ Nat.divisors (225 * k), i = s) (hlt : (9 : ℚ) / 5 < s / (225 * k : ℕ))
    (h : Nat.abundancyIndex (225 * n) ≤ (9 : ℚ) / 5) : False := by
  have hle := Nat.abundancyIndex_le_of_dvd (m := 225 * k) (n := 225 * n) (by positivity)
    (Nat.mul_dvd_mul_left 225 hk)
  rw [Nat.abundancyIndex, hs] at hle
  push_cast at hlt hle
  linarith

theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R2.H1 := by
  intro n hn h
  have h195 : (195 : ℕ) = 3 * 5 * 13 := by norm_num
  rw [h195, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3
    exact solitary_bound hn h3 (by simpa using solitary_sum675) (by norm_num) h
  · rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    intro h5
    exact solitary_bound hn h5 (by simpa using solitary_sum1125) (by norm_num) h
  · rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
    intro h13
    exact solitary_bound hn h13 (by simpa using solitary_sum2925) (by norm_num) h
