import OMAReductions.R_oeis_a154417_R1

-- Step oeis-a154417.R1.H1: hypothesis H1 of reduction oeis-a154417.R1
-- Credit: @mw079
-- H1 := for 5 <= n <= 300 there are an odd prime p and s, t > 0 with
--       p + fib s + fib (3 t) / 2 = n.
-- Proof: tables of p, s, t for every n, checked by kernel evaluation (trial division for p).

namespace OMA.P_oeis_a154417_R1_H1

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

/-- Fibonacci numbers by a plain loop (pair of consecutive values). -/
def fibPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => ((fibPair n).2, (fibPair n).1 + (fibPair n).2)

lemma fibPair_eq (n : ℕ) : fibPair n = (Nat.fib n, Nat.fib (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fibPair, ih]
    simp only [Prod.mk.injEq, true_and]
    rw [Nat.fib_add_two]

lemma fibPair_fst (n : ℕ) : (fibPair n).1 = Nat.fib n := by rw [fibPair_eq]

/-- The prime p for n = 0, 1, ..., 300 (0 where n < 5). -/
def tabP : List ℕ := [
  0, 0, 0, 0, 0, 3, 3, 5, 3, 7, 5, 7, 7, 11, 11, 13, 11, 13, 13, 17, 17, 19, 17, 5, 19,
  23, 23, 23, 23, 11, 23, 29, 29, 31, 29, 17, 31, 19, 31, 37, 37, 23, 37, 41, 41, 43, 41, 29, 43, 47,
  47, 47, 47, 47, 47, 53, 53, 53, 53, 41, 53, 59, 59, 61, 59, 47, 61, 61, 61, 67, 67, 53, 67, 71, 71,
  73, 71, 59, 73, 61, 7, 79, 79, 79, 79, 83, 83, 83, 83, 71, 17, 89, 89, 89, 89, 89, 23, 79, 79, 97,
  97, 83, 97, 101, 101, 103, 101, 89, 103, 107, 107, 109, 107, 109, 109, 113, 113, 113, 113, 101, 47, 103, 103, 103, 107,
  107, 53, 109, 109, 127, 127, 113, 127, 131, 131, 131, 131, 131, 131, 137, 137, 139, 137, 139, 139, 127, 73, 127, 139, 131,
  131, 149, 149, 151, 149, 137, 151, 139, 151, 157, 157, 157, 157, 157, 157, 163, 163, 149, 163, 167, 167, 167, 167, 167, 101,
  173, 173, 173, 173, 173, 107, 179, 179, 181, 179, 167, 181, 181, 181, 167, 181, 173, 173, 191, 191, 193, 191, 179, 193, 197,
  197, 199, 197, 199, 199, 199, 199, 193, 199, 191, 137, 193, 139, 211, 211, 197, 211, 199, 211, 199, 211, 199, 149, 149, 151,
  223, 223, 223, 223, 227, 227, 229, 227, 229, 229, 233, 233, 233, 233, 233, 167, 239, 239, 241, 239, 227, 241, 229, 241, 229,
  241, 233, 179, 251, 251, 251, 251, 239, 251, 257, 257, 257, 257, 257, 191, 263, 263, 263, 263, 251, 197, 269, 269, 271, 269,
  257, 271, 271, 271, 277, 277, 263, 277, 281, 281, 283, 281, 269, 283, 271, 283, 271, 283, 281, 277, 293, 293, 293, 293, 281,
  227]

/-- The index s for n = 0, 1, ..., 300 (0 where n < 5). -/
def tabS : List ℕ := [
  0, 0, 0, 0, 0, 1, 3, 1, 1, 1, 1, 4, 1, 1, 3, 1, 1, 4, 1, 1, 3, 1, 1, 1, 1,
  1, 3, 4, 1, 1, 4, 1, 3, 1, 1, 1, 1, 1, 4, 1, 3, 1, 1, 1, 3, 1, 1, 1, 1, 1,
  3, 4, 1, 3, 4, 1, 3, 4, 1, 1, 4, 1, 3, 1, 1, 1, 1, 3, 4, 1, 3, 1, 1, 1, 3,
  1, 1, 1, 1, 1, 1, 1, 3, 4, 1, 1, 3, 4, 1, 1, 1, 1, 3, 4, 1, 3, 1, 1, 3, 1,
  3, 1, 1, 1, 3, 1, 1, 1, 1, 1, 3, 1, 1, 4, 1, 1, 3, 4, 1, 1, 1, 1, 3, 4, 7,
  1, 1, 1, 3, 1, 3, 1, 1, 1, 3, 4, 1, 3, 4, 1, 3, 1, 1, 4, 1, 1, 1, 4, 6, 1,
  3, 1, 3, 1, 1, 1, 1, 1, 4, 1, 3, 4, 1, 3, 4, 1, 3, 1, 1, 1, 3, 4, 1, 3, 1,
  1, 3, 4, 1, 3, 1, 1, 3, 1, 1, 1, 1, 3, 4, 5, 6, 1, 3, 1, 3, 1, 1, 1, 1, 1,
  3, 1, 1, 4, 1, 3, 4, 7, 6, 1, 1, 1, 1, 1, 3, 1, 1, 1, 4, 4, 6, 5, 1, 3, 1,
  1, 3, 4, 1, 1, 3, 1, 1, 4, 1, 1, 3, 4, 1, 3, 1, 1, 3, 1, 1, 1, 1, 1, 4, 4,
  6, 1, 1, 1, 3, 4, 1, 1, 4, 1, 3, 4, 1, 3, 1, 1, 3, 4, 1, 1, 1, 1, 3, 1, 1,
  1, 1, 3, 4, 1, 3, 1, 1, 1, 3, 1, 1, 1, 1, 1, 4, 4, 6, 6, 7, 1, 3, 4, 1, 1,
  1]

/-- The index t for n = 0, 1, ..., 300 (0 where n < 5). -/
def tabT : List ℕ := [
  0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 3, 2,
  1, 1, 1, 2, 3, 2, 1, 1, 1, 2, 3, 2, 3, 2, 1, 1, 3, 2, 1, 1, 1, 2, 3, 2, 1,
  1, 1, 2, 2, 2, 1, 1, 1, 2, 3, 2, 1, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3, 2, 1, 1,
  1, 2, 3, 2, 3, 4, 1, 1, 1, 2, 1, 1, 1, 2, 3, 4, 1, 1, 1, 2, 2, 4, 3, 3, 1,
  1, 3, 2, 1, 1, 1, 2, 3, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 3, 4, 3, 3, 3, 2,
  3, 4, 3, 3, 1, 1, 3, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 3, 4, 3, 1, 3,
  3, 1, 1, 1, 2, 3, 2, 3, 2, 1, 1, 1, 2, 2, 2, 1, 1, 3, 2, 1, 1, 1, 2, 2, 4,
  1, 1, 1, 2, 2, 4, 1, 1, 1, 2, 3, 2, 2, 2, 3, 1, 3, 3, 1, 1, 1, 2, 3, 2, 1,
  1, 1, 2, 1, 2, 2, 2, 1, 1, 3, 4, 3, 4, 1, 1, 3, 2, 3, 2, 3, 1, 3, 4, 4, 4,
  1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 2, 4, 1, 1, 1, 2, 3, 2, 3, 2, 3,
  1, 3, 4, 1, 1, 1, 2, 3, 2, 1, 1, 1, 2, 2, 4, 1, 1, 1, 2, 3, 4, 1, 1, 1, 2,
  3, 2, 2, 2, 1, 1, 3, 2, 1, 1, 1, 2, 3, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 2, 3,
  4]

def ok (n : ℕ) : Bool :=
  isPrimeB (tabP.getD n 0) && decide (tabP.getD n 0 % 2 = 1) && decide (0 < tabS.getD n 0) &&
    decide (0 < tabT.getD n 0) &&
    decide (tabP.getD n 0 + (fibPair (tabS.getD n 0)).1 + (fibPair (3 * tabT.getD n 0)).1 / 2 = n)

lemma all_ok : (List.range 301).all (fun n => decide (n < 5) || ok n) = true := by
  decide +kernel

end OMA.P_oeis_a154417_R1_H1

theorem OMA.solution : OMA.R_oeis_a154417_R1.H1 := by
  intro n hn hlo
  have h := List.all_eq_true.mp OMA.P_oeis_a154417_R1_H1.all_ok n (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (of_decide_eq_true h) (by omega)
  · unfold OMA.P_oeis_a154417_R1_H1.ok at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp, hodd⟩, hs⟩, ht⟩, hsum⟩ := h
    rw [OMA.P_oeis_a154417_R1_H1.fibPair_fst, OMA.P_oeis_a154417_R1_H1.fibPair_fst] at hsum
    exact ⟨_, _, _, OMA.P_oeis_a154417_R1_H1.prime_of_isPrimeB hp, Nat.odd_iff.mpr hodd, hs, ht,
      hsum⟩
