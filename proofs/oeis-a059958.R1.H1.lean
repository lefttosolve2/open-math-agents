import OMAReductions.R_oeis_a059958_R1

-- Step oeis-a059958.R1.H1: hypothesis H1 of reduction oeis-a059958.R1
-- Credit: @Stewasev
-- H1 := for 1 ≤ n ≤ 7, a n = base n - 1: both infima are computed exactly
-- (a = 1, 2, 5, 14, 65, 209, 714 and base = 2, 3, 6, 15, 66, 210, 715) by kernel checks.

namespace OMA.Sol_oeis_a059958_R1_H1

open OMA.S_oeis_a059958

theorem sInf_eq_of {S : Set ℕ} {v : ℕ} (hv : v ∈ S) (hlt : ∀ m < v, m ∉ S) : sInf S = v :=
  le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ fun m hm => not_lt.1 fun h => hlt m h hm)

theorem a_eq (n v : ℕ) (h1 : 1 ≤ v ∧ n ≤ (v * (v + 1)).primeFactors.card)
    (h2 : ∀ m < v, ¬ (1 ≤ m ∧ n ≤ (m * (m + 1)).primeFactors.card)) : a n = v :=
  sInf_eq_of h1 h2

theorem base_eq (n v : ℕ) (h1 : 2 ≤ v ∧ v.primeFactors.card + (v - 1).primeFactors.card = n)
    (h2 : ∀ b < v, ¬ (2 ≤ b ∧ b.primeFactors.card + (b - 1).primeFactors.card = n)) :
    base n = v :=
  sInf_eq_of h1 h2

end OMA.Sol_oeis_a059958_R1_H1

open OMA.Sol_oeis_a059958_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  unfold OMA.R_oeis_a059958_R1.H1
  intro n h0 h7
  interval_cases n
  · rw [a_eq 1 1 (by decide +kernel) (by decide +kernel),
      base_eq 1 2 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 2 2 (by decide +kernel) (by decide +kernel),
      base_eq 2 3 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 3 5 (by decide +kernel) (by decide +kernel),
      base_eq 3 6 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 4 14 (by decide +kernel) (by decide +kernel),
      base_eq 4 15 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 5 65 (by decide +kernel) (by decide +kernel),
      base_eq 5 66 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 6 209 (by decide +kernel) (by decide +kernel),
      base_eq 6 210 (by decide +kernel) (by decide +kernel)]
  · rw [a_eq 7 714 (by decide +kernel) (by decide +kernel),
      base_eq 7 715 (by decide +kernel) (by decide +kernel)]
