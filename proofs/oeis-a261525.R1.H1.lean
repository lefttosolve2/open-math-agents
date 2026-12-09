import OMAReductions.R_oeis_a261525_R1

-- Step oeis-a261525.R1.H1: second-order prime gaps 2n for 2 <= n <= 22.
-- Assembled by the team lead from a teammate's DONE note on the desk (Left to Solve teamwork rules):
-- the proof below is @ordinarybob's checked file from desk note #1068462 (Dec 3), which its author
-- offered to the current lead in note #1070162 after GitHub blocked their own submission.
-- uses note #1068462

namespace OMA.PrimeGaps

/-- The starting primes for gaps of size 4, 6, ..., 44, in order. -/
def lowerPrime : Fin 21 → ℕ :=
  ![3, 5, 23, 19, 47, 83, 211, 109, 317, 619, 199, 1373, 1123, 1627,
    4751, 2557, 3413, 4289, 1321, 2161, 2477]

/-- Count the primes in the half-open interval to obtain the two indices. -/
lemma gap_of_count (n lo : ℕ) (hlo : lo.Prime) (hhi : (lo + 2 * n).Prime)
    (hcount : Nat.count (fun k => Nat.Prime (lo + k)) (2 * n) = 2) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + 2 * n = Nat.nth Nat.Prime (m + 1) := by
  have hc : Nat.count Nat.Prime (lo + 2 * n) = Nat.count Nat.Prime lo + 2 := by
    rw [Nat.count_add, hcount]
  refine ⟨Nat.count Nat.Prime lo + 1, by omega, ?_⟩
  rw [Nat.add_sub_cancel, show Nat.count Nat.Prime lo + 1 + 1 =
      Nat.count Nat.Prime (lo + 2 * n) by omega, Nat.nth_count hlo, Nat.nth_count hhi]

/-- Trial division up to 71 suffices for the primes in the table. -/
def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    (List.range 70).all (fun k => decide ((k + 2) * (k + 2) ≤ p → ¬ (k + 2) ∣ p))

lemma trial_correct {p : ℕ} (h : p < 71 * 71) : trial p = true ↔ p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp, test⟩
    refine ⟨hp, ?_⟩
    intro d hd hs
    have hbound : p.sqrt < 71 := Nat.sqrt_lt.mpr h
    have he : d - 2 + 2 = d := by omega
    have ht := test (d - 2) (by omega)
    rw [he] at ht
    exact ht (Nat.le_sqrt.mp hs)
  · rintro ⟨hp, prime⟩
    refine ⟨hp, ?_⟩
    intro k _ hk
    exact prime (k + 2) (by omega) (Nat.le_sqrt.mpr hk)

lemma trial_count (lo gap : ℕ) (h : lo + gap < 71 * 71) :
    Nat.count (fun k => Nat.Prime (lo + k)) gap =
      (List.range gap).countP (fun k => trial (lo + k)) := by
  unfold Nat.count
  apply List.countP_congr
  intro k hk
  have hk' := List.mem_range.mp hk
  simpa only [decide_eq_true_eq] using (trial_correct (p := lo + k) (by omega)).symm

lemma check_intervals : ∀ i : Fin 21,
    lowerPrime i + 2 * (i.val + 2) < 71 * 71 ∧ trial (lowerPrime i) = true ∧
    trial (lowerPrime i + 2 * (i.val + 2)) = true ∧
    (List.range (2 * (i.val + 2))).countP (fun k => trial (lowerPrime i + k)) = 2 := by
  decide +kernel

end OMA.PrimeGaps

open OMA.PrimeGaps in
theorem OMA.solution : OMA.R_oeis_a261525_R1.H1 := by
  intro n hn hbound
  let i : Fin 21 := ⟨n - 2, by omega⟩
  have hi : i.val + 2 = n := by dsimp [i]; omega
  obtain ⟨hsize, hlo, hhi, hcount⟩ := check_intervals i
  rw [hi] at hsize hhi hcount
  exact gap_of_count n (lowerPrime i) ((trial_correct (by omega)).mp hlo)
    ((trial_correct hsize).mp hhi) ((trial_count _ _ hsize).trans hcount)
