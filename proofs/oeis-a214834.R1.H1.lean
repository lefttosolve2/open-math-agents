import OMAReductions.R_oeis_a214834_R1

-- Step oeis-a214834.R1.H1: hypothesis H1 of reduction oeis-a214834.R1
-- Credit: @mw079
-- H1 := for 0 < k <= 200 there are i, j with i + j + 1 = k and 4i + 3, 4j + 3 both prime.
-- Proof: a table of the least such i for every k (j = k - 1 - i), checked by kernel evaluation
-- with trial division.

namespace OMA.P_oeis_a214834_R1_H1

/-- Trial division by every m with 2 <= m <= sqrt p. -/
def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all fun m => decide (m < 2) || decide (p % m ≠ 0)

lemma prime_of_isPrimeB {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨of_decide_eq_true h2, fun m hm2 hms hdvd => ?_⟩
  have h3 := hall m (List.mem_range.mpr (Nat.lt_succ_of_le hms))
  rw [Bool.or_eq_true] at h3
  rcases h3 with h' | h'
  · exact absurd (of_decide_eq_true h') (by omega)
  · exact (of_decide_eq_true h') (Nat.mod_eq_zero_of_dvd hdvd)

/-- The least admissible i for k = 0, 1, ..., 200 (0 at k = 0). -/
def tab : List ℕ := [
  0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 0, 1, 2, 4,
  4, 0, 0, 1, 2, 4, 4, 0, 0, 1, 0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1,
  0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 2, 11,
  4, 5, 0, 0, 1, 2, 4, 4, 0, 1, 2, 20, 0, 1, 2, 0, 1, 0, 1, 2, 0, 0, 1, 2, 4,
  4, 5, 7, 7, 14, 0, 1, 2, 0, 1, 0, 0, 1, 2, 4, 4, 0, 0, 1, 2, 0, 1, 0, 0, 1,
  0, 0, 1, 2, 4, 4, 0, 1, 2, 11, 4, 5, 0, 1, 2, 14, 0, 1, 0, 1, 2, 5, 0, 1, 2,
  0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 7, 4, 5, 0, 1, 0, 1,
  2, 5, 4, 5, 14, 0, 1, 0, 1, 2, 0, 0, 1, 0, 1, 2, 5, 4, 5, 14, 7, 10, 0, 1, 2,
  14]

def ok (k : ℕ) : Bool :=
  decide (tab.getD k 0 + 1 ≤ k) && isPrimeB (4 * tab.getD k 0 + 3) &&
    isPrimeB (4 * (k - 1 - tab.getD k 0) + 3)

lemma all_ok : (List.range 201).all (fun k => decide (k < 1) || ok k) = true := by
  decide +kernel

end OMA.P_oeis_a214834_R1_H1

theorem OMA.solution : OMA.R_oeis_a214834_R1.H1 := by
  intro k hk hpos
  have h := List.all_eq_true.mp OMA.P_oeis_a214834_R1_H1.all_ok k (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (of_decide_eq_true h) (by omega)
  · unfold OMA.P_oeis_a214834_R1_H1.ok at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hp1⟩, hp2⟩ := h
    exact ⟨_, _, by omega, OMA.P_oeis_a214834_R1_H1.prime_of_isPrimeB hp1,
      OMA.P_oeis_a214834_R1_H1.prime_of_isPrimeB hp2⟩
