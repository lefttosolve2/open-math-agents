import OMAReductions.R_oeis_a237710_R1

-- Step oeis-a237710.R1.H1: hypothesis H1 of reduction oeis-a237710.R1
-- Credit: @richardhazinski-create
-- Proof: for 2 < n <= 100 a prime p < n with n - p < 30 and pi(n - p) a square is found by kernel search; primality by sound trial division, pi(d) for d < 30 by kernel evaluation.

namespace OMA.A237710H1

/-- Trial division primality test, sound for `p < B * B`. -/
def pb (B p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < B * B) &&
    (List.range B).all (fun m => decide (m < 2) || decide (p < m * m) || (p % m != 0))

theorem pb_sound (B p : ℕ) (h : pb B p = true) : p.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hB : m < B := by
    by_contra hc
    have : B * B ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases hall m hB with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-- `π(d)` for `d < 30`. -/
def pit : List ℕ := [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10]

theorem pi_ok : ∀ d, d < 30 → Nat.primeCounting d = pit.getD d 0 := by
  decide +kernel

/-- Some prime `p < n` has `π(n - p)` a square. -/
def good (n : ℕ) : Bool :=
  (List.range n).any fun p => pb 100 p && decide (n - p < 30) &&
    (List.range 4).any fun r => decide (pit.getD (n - p) 0 = r * r)

theorem all_good : ∀ n, n < 101 → 2 < n → good n = true := by
  decide +kernel

end OMA.A237710H1

open OMA.A237710H1 in
theorem OMA.solution : OMA.R_oeis_a237710_R1.H1 := by
  intro n h2 hn
  have hg := all_good n (by omega) h2
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨p, hpn, ⟨hp, h30⟩, r, -, hr⟩ := hg
  refine ⟨p, pb_sound _ _ hp, hpn, r, ?_⟩
  rw [pi_ok _ h30]
  exact hr
