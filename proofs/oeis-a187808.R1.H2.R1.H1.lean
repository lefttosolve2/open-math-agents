import OMAReductions.R_oeis_a187808_R1_H2_R1

-- Step oeis-a187808.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a187808.R1.H2.R1
-- Credit: @richardhazinski-create
-- Proof: finite check. For even n = 6 + 2*i (i < 198) the table gives k; a Boolean trial-division
-- test (sound for p < 360000, proved via Nat.prime_def_le_sqrt) certifies the four primes, by kernel decide.

namespace OMA.A187808H1

/-- Trial division primality test, valid below 360000 = 600^2. -/
def pb (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 360000) &&
    (List.range 600).all (fun m => decide (m < 2) || decide (p < m * m) || (p % m != 0))

theorem pb_sound (p : ℕ) (h : pb p = true) : p.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have h600 : m < 600 := by nlinarith
  rcases hall m h600 with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-- Witness k for n = 6 + 2*i. -/
def tbl : List ℕ := [4, 5, 4, 7, 4, 8, 7, 10, 5, 13, 8, 10, 13, 13, 4, 4, 10, 4, 5, 4, 38, 5, 10, 7, 13, 8, 7, 8, 5, 22, 22, 8, 17, 10, 17, 4, 5, 4, 13, 38, 13, 8, 17, 8, 17, 7, 35, 8, 7, 22, 13, 8, 22, 13, 4, 17, 8, 38, 7, 13, 8, 25, 8, 10, 52, 17, 8, 22, 53, 28, 8, 5, 25, 38, 7, 8, 20, 5, 13, 13, 4, 8, 8, 35, 38, 17, 8, 13, 5, 4, 4, 20, 5, 13, 7, 8, 8, 17, 25, 38, 38, 10, 10, 13, 17, 8, 25, 8, 8, 4, 38, 28, 5, 38, 4, 13, 22, 25, 35, 113, 22, 17, 25, 8, 43, 13, 52, 17, 35, 52, 38, 22, 22, 8, 8, 28, 7, 13, 17, 13, 4, 38, 4, 52, 7, 8, 53, 4, 17, 8, 13, 8, 20, 8, 13, 13, 7, 8, 25, 22, 7, 13, 20, 38, 22, 98, 28, 17, 17, 52, 32, 13, 5, 10, 13, 4, 32, 17, 20, 17, 17, 13, 20, 38, 8, 43, 38, 118, 17, 52, 17, 7, 20, 20, 38, 38, 52, 5]

/-- The check for index i. -/
def good (n k : ℕ) : Bool :=
  decide (0 < k) && decide (k < n) && (k % 3 != 0) && pb (2 * k - 3) && pb (2 * k + 3) &&
    pb (n * (n - k) - 1) && pb (n * (n + k) - 1)

theorem all_good : ∀ i, i < 198 → good (6 + 2 * i) (tbl.getD i 1) = true := by
  decide +kernel

end OMA.A187808H1

open OMA.A187808H1 in
theorem OMA.solution : OMA.R_oeis_a187808_R1_H2_R1.H1 := by
  intro n h1 h2 h3
  have hi : (n - 6) / 2 < 198 := by omega
  have hn : n = 6 + 2 * ((n - 6) / 2) := by omega
  have hg := all_good _ hi
  rw [← hn] at hg
  set k := tbl.getD ((n - 6) / 2) 1
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hk3⟩, p1⟩, p2⟩, p3⟩, p4⟩ := hg
  exact ⟨k, hk0, hkn, hk3, pb_sound _ p1, pb_sound _ p2, pb_sound _ p3, pb_sound _ p4⟩
