import OMAReductions.R_oeis_a203526_R1

-- Step oeis-a203526.R1.H1: hypothesis H1 of reduction oeis-a203526.R1
-- Replace f by the table of the first 51 primes (checked via Nat.count, as in reductions/oeis-a078444.R2.lean), then a kernel divisibility check for n up to 50.

namespace OMAHelp_a203526

lemma tab : ∀ i < 51,
    Nat.Prime (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0) ∧ Nat.count Nat.Prime (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0) = i := by
  decide +kernel

/-- Consecutive gaps on the table: `p ≤ q` and `(q - p - 1)^2 < 4 p`. -/
lemma nth_eq (i : ℕ) (hi : i < 51) :
    Nat.nth Nat.Prime i = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0 := by
  obtain ⟨h1, h2⟩ := tab i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

def T (i : ℕ) : ℕ := (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).getD i 0)

lemma check : ∀ n, n ≤ 50 → 1 ≤ n →
    OMA.S_oeis_a203526.d n ∣ ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (T k + T j) := by
  decide +kernel

end OMAHelp_a203526

open OMA.S_oeis_a203526 OMAHelp_a203526 in
theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n h1 h2
  have hv : v n = ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (T k + T j) := by
    refine Finset.prod_congr rfl (fun k hk => Finset.prod_congr rfl (fun j hj => ?_))
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ico] at hj
    rw [f, f, nth_eq k (by omega), nth_eq j (by omega)]
    rfl
  rw [hv]
  exact check n h2 h1
