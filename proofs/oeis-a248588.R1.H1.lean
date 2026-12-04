import OMAReductions.R_oeis_a248588_R1
import Mathlib

open ArithmeticFunction

/-- Sum of the divisors of `m` among `1..k`, by structural recursion. -/
def sdA (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | (k + 1) => sdA m k + (if (k + 1) ∣ m then (k + 1) else 0)

theorem sdA_eq (m k : ℕ) :
    sdA m k = ∑ d ∈ Finset.range (k + 1), if d ∣ m then d else 0 := by
  induction k with
  | zero => simp [sdA]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem sigma_eq_sdA (m : ℕ) (hm : 0 < m) : sigma 1 m = sdA m m := by
  rw [sdA_eq, sigma_one_apply, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h, _⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h), h⟩
  · rintro ⟨_, h⟩
    exact ⟨h, by omega⟩

theorem witA (n m : ℕ) (hm : 0 < m) (h : m + n ∣ sdA m m) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 m :=
  ⟨m, hm, by rw [sigma_eq_sdA m hm]; exact h⟩

theorem OMA.solution : OMA.R_oeis_a248588_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · exact witA 1 2 (by decide) (by decide +kernel)
  · exact witA 2 12 (by decide) (by decide +kernel)
  · exact witA 3 4 (by decide) (by decide +kernel)
  · exact witA 4 9 (by decide) (by decide +kernel)
  · exact witA 5 40 (by decide) (by decide +kernel)
  · exact witA 6 6 (by decide) (by decide +kernel)
  · exact witA 7 8 (by decide) (by decide +kernel)
  · exact witA 8 10 (by decide) (by decide +kernel)
  · exact witA 9 15 (by decide) (by decide +kernel)
  · exact witA 10 14 (by decide) (by decide +kernel)
  · exact witA 11 21 (by decide) (by decide +kernel)
  · exact witA 12 112 (by decide) (by decide +kernel)
  · exact witA 13 27 (by decide) (by decide +kernel)
  · exact witA 14 22 (by decide) (by decide +kernel)
  · exact witA 15 16 (by decide) (by decide +kernel)
  · exact witA 16 12 (by decide) (by decide +kernel)
  · exact witA 17 39 (by decide) (by decide +kernel)
  · exact witA 18 289 (by decide) (by decide +kernel)
  · exact witA 19 65 (by decide) (by decide +kernel)
  · exact witA 20 34 (by decide) (by decide +kernel)
  · exact witA 21 18 (by decide) (by decide +kernel)
  · exact witA 22 20 (by decide) (by decide +kernel)
  · exact witA 23 57 (by decide) (by decide +kernel)
  · exact witA 24 60 (by decide) (by decide +kernel)
  · exact witA 25 95 (by decide) (by decide +kernel)
  · exact witA 26 46 (by decide) (by decide +kernel)
  · exact witA 27 69 (by decide) (by decide +kernel)
  · exact witA 28 28 (by decide) (by decide +kernel)
  · exact witA 29 115 (by decide) (by decide +kernel)
  · exact witA 30 96 (by decide) (by decide +kernel)
  · exact witA 31 32 (by decide) (by decide +kernel)
  · exact witA 32 58 (by decide) (by decide +kernel)
  · exact witA 33 45 (by decide) (by decide +kernel)
  · exact witA 34 62 (by decide) (by decide +kernel)
  · exact witA 35 93 (by decide) (by decide +kernel)
  · exact witA 36 24 (by decide) (by decide +kernel)
  · exact witA 37 155 (by decide) (by decide +kernel)
  · exact witA 38 340 (by decide) (by decide +kernel)
  · exact witA 39 217 (by decide) (by decide +kernel)
  · exact witA 40 44 (by decide) (by decide +kernel)
  · exact witA 41 63 (by decide) (by decide +kernel)
  · exact witA 42 30 (by decide) (by decide +kernel)
  · exact witA 43 50 (by decide) (by decide +kernel)
  · exact witA 44 82 (by decide) (by decide +kernel)
  · exact witA 45 123 (by decide) (by decide +kernel)
  · exact witA 46 52 (by decide) (by decide +kernel)
  · exact witA 47 129 (by decide) (by decide +kernel)
  · exact witA 48 204 (by decide) (by decide +kernel)
  · exact witA 49 75 (by decide) (by decide +kernel)
  · exact witA 50 40 (by decide) (by decide +kernel)
  · exact witA 51 141 (by decide) (by decide +kernel)
  · exact witA 52 228 (by decide) (by decide +kernel)
  · exact witA 53 235 (by decide) (by decide +kernel)
  · exact witA 54 42 (by decide) (by decide +kernel)
  · exact witA 55 36 (by decide) (by decide +kernel)
  · exact witA 56 106 (by decide) (by decide +kernel)
  · exact witA 57 99 (by decide) (by decide +kernel)
  · exact witA 58 68 (by decide) (by decide +kernel)
  · exact witA 59 265 (by decide) (by decide +kernel)
  · exact witA 60 120 (by decide) (by decide +kernel)
  · exact witA 61 320 (by decide) (by decide +kernel)
  · exact witA 62 118 (by decide) (by decide +kernel)
  · exact witA 63 64 (by decide) (by decide +kernel)
  · exact witA 64 56 (by decide) (by decide +kernel)
  · exact witA 65 117 (by decide) (by decide +kernel)
  · exact witA 66 54 (by decide) (by decide +kernel)
  · exact witA 67 305 (by decide) (by decide +kernel)
  · exact witA 68 940 (by decide) (by decide +kernel)
  · exact witA 69 427 (by decide) (by decide +kernel)
  · exact witA 70 134 (by decide) (by decide +kernel)
  · exact witA 71 201 (by decide) (by decide +kernel)
  · exact witA 72 168 (by decide) (by decide +kernel)
  · exact witA 73 98 (by decide) (by decide +kernel)
  · exact witA 74 70 (by decide) (by decide +kernel)
  · exact witA 75 213 (by decide) (by decide +kernel)
  · exact witA 76 48 (by decide) (by decide +kernel)
  · exact witA 77 219 (by decide) (by decide +kernel)
  · exact witA 78 66 (by decide) (by decide +kernel)
  · exact witA 79 365 (by decide) (by decide +kernel)
  · exact witA 80 280 (by decide) (by decide +kernel)
  · exact witA 81 147 (by decide) (by decide +kernel)
  · exact witA 82 158 (by decide) (by decide +kernel)
  · exact witA 83 237 (by decide) (by decide +kernel)
  · exact witA 84 216 (by decide) (by decide +kernel)
  · exact witA 85 395 (by decide) (by decide +kernel)
  · exact witA 86 166 (by decide) (by decide +kernel)
  · exact witA 87 105 (by decide) (by decide +kernel)
  · exact witA 88 444 (by decide) (by decide +kernel)
  · exact witA 89 171 (by decide) (by decide +kernel)
  · exact witA 90 78 (by decide) (by decide +kernel)
  · exact witA 91 581 (by decide) (by decide +kernel)
  · exact witA 92 88 (by decide) (by decide +kernel)
  · exact witA 93 180 (by decide) (by decide +kernel)
  · exact witA 94 116 (by decide) (by decide +kernel)
  · exact witA 95 445 (by decide) (by decide +kernel)
  · exact witA 96 264 (by decide) (by decide +kernel)
  · exact witA 97 245 (by decide) (by decide +kernel)
  · exact witA 98 910 (by decide) (by decide +kernel)
  · exact witA 99 954 (by decide) (by decide +kernel)
  · exact witA 100 124 (by decide) (by decide +kernel)
