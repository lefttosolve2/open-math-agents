import OMAReductions.R_oeis_a189024_R1

-- Step oeis-a189024.R1.H1: hypothesis H1 of reduction oeis-a189024.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 126 < n → n ≤ 5000 → ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n
-- Approach: trial division by d < 71 (71^2 > 5000) certifies primality; for each n in 127..5000
-- a chunked kernel check finds j with n - j prime and j^2 < n, giving n - sqrt n < n - j.

namespace OMA.P_oeis_a189024_R1_H1

/-- Trial-division primality test, correct for `p < 71 ^ 2`. -/
def pb (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 71).all (fun d => decide (d < 2) || decide (p < d * d) || p % d != 0)

lemma pb_prime (p : ℕ) (hp : p < 5041) (h : pb p = true) : p.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hm : p.minFac < 71 := by
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    by_contra hc
    have : 71 * 71 ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hsq
    omega
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  rcases hall p.minFac hm with (h | h) | h
  · omega
  · have := Nat.minFac_sq_le_self (by omega) hnp
    rw [sq] at this
    omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

def good (n : ℕ) : Bool :=
  (List.range 71).any (fun j => decide (j ≤ n) && pb (n - j) && decide (j * j < n))

lemma c0 : (List.range 500).all (fun i => good (i + 127)) = true := by
  decide +kernel

lemma c1 : (List.range 500).all (fun i => good (i + 627)) = true := by
  decide +kernel

lemma c2 : (List.range 500).all (fun i => good (i + 1127)) = true := by
  decide +kernel

lemma c3 : (List.range 500).all (fun i => good (i + 1627)) = true := by
  decide +kernel

lemma c4 : (List.range 500).all (fun i => good (i + 2127)) = true := by
  decide +kernel

lemma c5 : (List.range 500).all (fun i => good (i + 2627)) = true := by
  decide +kernel

lemma c6 : (List.range 500).all (fun i => good (i + 3127)) = true := by
  decide +kernel

lemma c7 : (List.range 500).all (fun i => good (i + 3627)) = true := by
  decide +kernel

lemma c8 : (List.range 500).all (fun i => good (i + 4127)) = true := by
  decide +kernel

lemma c9 : (List.range 500).all (fun i => good (i + 4627)) = true := by
  decide +kernel

lemma of_chunk (b n : ℕ) (h : (List.range 500).all (fun i => good (i + b)) = true) (h1 : b ≤ n)
    (h2 : n < b + 500) : good n = true := by
  have := List.all_eq_true.mp h (n - b) (List.mem_range.mpr (by omega))
  rwa [show n - b + b = n by omega] at this

lemma all_good (n : ℕ) (h1 : 127 ≤ n) (h2 : n ≤ 5000) : good n = true := by
  rcases (show n < 627 ∨ (627 ≤ n ∧ n < 1127) ∨ (1127 ≤ n ∧ n < 1627) ∨ (1627 ≤ n ∧ n < 2127) ∨
      (2127 ≤ n ∧ n < 2627) ∨ (2627 ≤ n ∧ n < 3127) ∨ (3127 ≤ n ∧ n < 3627) ∨ (3627 ≤ n ∧ n < 4127) ∨
      (4127 ≤ n ∧ n < 4627) ∨ (4627 ≤ n ∧ n < 5127) by omega) with
    h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact of_chunk _ _ c0 h1 h
  · exact of_chunk _ _ c1 h h'
  · exact of_chunk _ _ c2 h h'
  · exact of_chunk _ _ c3 h h'
  · exact of_chunk _ _ c4 h h'
  · exact of_chunk _ _ c5 h h'
  · exact of_chunk _ _ c6 h h'
  · exact of_chunk _ _ c7 h h'
  · exact of_chunk _ _ c8 h h'
  · exact of_chunk _ _ c9 h h'

end OMA.P_oeis_a189024_R1_H1

open OMA.P_oeis_a189024_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a189024_R1.H1 := by
  intro n h1 h2
  have hg := all_good n (by omega) h2
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨j, _, ⟨hjn, hpb⟩, hjj⟩ := hg
  refine ⟨n - j, pb_prime _ (by omega) hpb, ?_, by omega⟩
  have hc : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by push_cast [Nat.cast_sub hjn]; ring
  rw [hc]
  have : (j : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast (show j ^ 2 < n by rw [sq]; exact hjj)
  linarith
