import OMAReductions.R_oeis_a252477_R1

-- Step oeis-a252477.R1.H1: hypothesis H1 of reduction oeis-a252477.R1
-- Table of the first 51 primes (checked via Nat.count) and the integer gap test (g-1)^2 < 4p,
-- copied from the lemmas proved in reductions/oeis-a078444.R2.lean.

namespace OMAHelp_a252477

lemma tab : ∀ i < 51,
    Nat.Prime (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0) ∧ Nat.count Nat.Prime (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0) = i := by
  decide +kernel

/-- Consecutive gaps on the table: `p ≤ q` and `(q - p - 1)^2 < 4 p`. -/
lemma gaps : ∀ n < 50,
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD n 0 + 1 ≤ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD (n + 1) 0 ∧
    (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD (n + 1) 0 - ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD n 0 - 1) ^ 2 < 4 * ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD n 0 := by
  decide +kernel

lemma nth_eq (i : ℕ) (hi : i < 51) :
    Nat.nth Nat.Prime i = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0 := by
  obtain ⟨h1, h2⟩ := tab i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- `√q - √p < 1` from `p + 1 ≤ q` and `(q - p - 1)^2 < 4 p`. -/
lemma key (p q : ℕ) (hpq : p + 1 ≤ q) (h : (q - p - 1) ^ 2 < 4 * p) :
    Real.sqrt q - Real.sqrt p < 1 := by
  set d := q - p - 1 with hd
  have hq : (q : ℝ) = p + 1 + d := by
    have : q = p + 1 + d := by omega
    rw [this]; push_cast; ring
  have hdr : ((d : ℝ) / 2) ^ 2 < p := by
    have : ((d ^ 2 : ℕ) : ℝ) < ((4 * p : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  have hs : (d : ℝ) / 2 < Real.sqrt p :=
    (Real.lt_sqrt (by positivity)).mpr hdr
  have hsp := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hsp0 := Real.sqrt_nonneg (p : ℝ)
  have hlt : Real.sqrt q < Real.sqrt p + 1 := by
    rw [Real.sqrt_lt' (by positivity), hq]
    nlinarith
  linarith

end OMAHelp_a252477

open OMAHelp_a252477 in
theorem OMA.solution : OMA.R_oeis_a252477_R1.H1 := by
  intro n h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show Real.sqrt (Nat.nth Nat.Prime (m + 1 + 1 - 1) : ℕ) - Real.sqrt (Nat.nth Nat.Prime (m + 1 - 1) : ℕ) < 1
  simp only [Nat.add_sub_cancel]
  rw [nth_eq m (by omega), nth_eq (m + 1) (by omega)]
  obtain ⟨g1, g2⟩ := gaps m (by omega)
  exact key _ _ g1 g2
