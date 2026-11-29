import OMAReductions.R_oeis_a219026_R1_H2_R1

-- Step oeis-a219026.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a219026.R1.H2.R1
-- Credit: @richardhazinski-create
-- Proof: finite check. For even n = 152 + 2*i (i < 425) the table gives p; a Boolean trial-division
-- test (sound below 3600, proved via Nat.prime_def_le_sqrt) certifies the three primes, by kernel decide.

namespace OMA.A219026H2

/-- Trial division primality test, valid below 3600 = 60^2. -/
def pb (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 3600) &&
    (List.range 60).all (fun m => decide (m < 2) || decide (p < m * m) || (p % m != 0))

theorem pb_sound (p : ℕ) (h : pb p = true) : p.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have h60 : m < 60 := by nlinarith
  rcases hall m h60 with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-- Witness p for n = 152 + 2*i. -/
def tbl : List ℕ := [11, 31, 43, 3, 13, 31, 11, 19, 19, 29, 7, 37, 3, 19, 43, 5, 31, 13, 23, 31, 37, 71, 19, 7, 3, 7, 61, 11, 7, 31, 41, 7, 13, 5, 19, 61, 17, 13, 7, 3, 151, 37, 29, 13, 13, 5, 157, 13, 5, 43, 61, 17, 13, 7, 29, 151, 37, 11, 13, 19, 101, 61, 43, 47, 13, 7, 5, 31, 13, 23, 37, 31, 23, 19, 43, 5, 7, 43, 3, 13, 31, 107, 13, 19, 23, 31, 7, 11, 37, 19, 11, 7, 13, 3, 61, 37, 5, 19, 79, 41, 31, 67, 29, 43, 43, 5, 97, 13, 17, 13, 67, 5, 19, 73, 3, 7, 7, 3, 37, 19, 41, 37, 19, 113, 13, 7, 47, 43, 7, 11, 37, 31, 23, 103, 19, 17, 37, 13, 3, 109, 67, 11, 13, 13, 3, 127, 61, 29, 13, 13, 17, 31, 31, 5, 151, 61, 41, 79, 7, 3, 67, 7, 41, 37, 13, 101, 31, 43, 23, 13, 31, 5, 73, 19, 23, 7, 97, 3, 7, 43, 11, 7, 19, 5, 31, 61, 17, 13, 7, 11, 31, 37, 23, 13, 19, 71, 37, 61, 3, 31, 7, 11, 19, 67, 11, 7, 37, 23, 19, 43, 257, 151, 43, 47, 43, 61, 5, 43, 13, 71, 31, 7, 11, 43, 19, 11, 7, 19, 3, 19, 7, 5, 19, 43, 11, 7, 31, 29, 43, 31, 41, 31, 13, 17, 43, 7, 5, 13, 7, 3, 151, 127, 11, 13, 43, 5, 97, 31, 47, 43, 67, 197, 31, 73, 41, 37, 7, 11, 73, 61, 17, 61, 19, 29, 73, 31, 41, 13, 97, 11, 127, 61, 3, 13, 13, 5, 151, 43, 5, 13, 31, 17, 13, 37, 53, 61, 7, 3, 37, 13, 197, 37, 13, 17, 31, 31, 5, 79, 37, 29, 241, 37, 3, 13, 61, 5, 97, 13, 5, 31, 31, 107, 103, 13, 3, 7, 7, 3, 7, 19, 5, 31, 79, 23, 19, 271, 11, 43, 43, 41, 7, 31, 53, 19, 43, 17, 61, 181, 3, 43, 7, 41, 13, 7, 23, 31, 7, 11, 13, 73, 11, 7, 139, 23, 19, 127, 101, 13, 139, 83, 7, 277, 71, 7, 13, 71, 61, 79, 179, 43, 127, 5, 31, 13, 29, 151, 61, 29, 79, 13, 17, 7, 61, 3, 139, 7, 101, 61, 7, 53, 31, 7, 23, 37, 13, 11, 61, 19, 59, 61, 31, 41, 79, 43, 29, 31, 37, 23, 43, 103, 5, 127, 13, 3, 13]

/-- The check for n with witness p. -/
def good (n p : ℕ) : Bool :=
  decide (p ≤ n) && pb p && pb (2 * n - p) && pb (2 * n + p - 2)

theorem all_good : ∀ i, i < 425 → good (152 + 2 * i) (tbl.getD i 2) = true := by
  decide +kernel

end OMA.A219026H2

open OMA.A219026H2 in
theorem OMA.solution : OMA.R_oeis_a219026_R1_H2_R1.H1 := by
  intro n h1 h2 h3
  have he : n % 2 = 0 := Nat.even_iff.mp h2
  have hi : (n - 152) / 2 < 425 := by omega
  have hn : n = 152 + 2 * ((n - 152) / 2) := by omega
  have hg := all_good _ hi
  rw [← hn] at hg
  set p := tbl.getD ((n - 152) / 2) 2
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hpn, p1⟩, p2⟩, p3⟩ := hg
  exact ⟨p, hpn, pb_sound _ p1, pb_sound _ p2, pb_sound _ p3⟩
