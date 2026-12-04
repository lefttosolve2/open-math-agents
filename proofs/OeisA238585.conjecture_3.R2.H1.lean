import OMAReductions.R_OeisA238585_conjecture_3_R2

/-! A finite certificate for the witnesses in the tabulated range. -/

namespace OMA.R_OeisA238585_conjecture_3_R2.H1Proof

def trialPrime (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range' 2 (m.sqrt - 1)).all (fun d => m % d != 0)

theorem trialPrime_correct (m : ℕ) : trialPrime m = true ↔ m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hm, ht⟩
    exact ⟨hm, fun d hd hs => ht d ⟨hd, by omega⟩⟩
  · rintro ⟨hm, ht⟩
    exact ⟨hm, fun d hd => ht d hd.1 (by omega)⟩

-- Scanning an initial interval lists its primes in increasing order.
def primesBelow (bound : ℕ) : List ℕ :=
  (List.range bound).filter trialPrime

theorem length_primesBelow (bound : ℕ) :
    (primesBelow bound).length = Nat.count Nat.Prime bound := by
  rw [primesBelow, Nat.count, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro m _
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using trialPrime_correct m

theorem getD_primesBelow (bound i : ℕ) (hi : i < (primesBelow bound).length) :
    Nat.nth Nat.Prime i = (primesBelow bound).getD i 0 := by
  induction bound with
  | zero => simp [primesBelow] at hi
  | succ bound ih =>
    have hsplit : primesBelow (bound + 1) =
        primesBelow bound ++ [bound].filter trialPrime := by
      simp only [primesBelow, List.range_succ, List.filter_append]
    rw [hsplit] at hi ⊢
    by_cases h : i < (primesBelow bound).length
    · rw [List.getD_append _ _ _ _ h]
      exact ih h
    · have hle := Nat.le_of_not_gt h
      by_cases hb : trialPrime bound = true
      · rw [List.filter_cons_of_pos hb, List.filter_nil] at hi ⊢
        have hi' : i ≤ (primesBelow bound).length := by simpa using hi
        have heq := hi'.antisymm hle
        rw [List.getD_append_right _ _ _ _ hle, heq, Nat.sub_self]
        simpa [length_primesBelow] using Nat.nth_count ((trialPrime_correct bound).mp hb)
      · simp [hb, h] at hi

def primeTable : List ℕ := primesBelow 542

set_option maxRecDepth 8192 in
theorem length_primeTable : primeTable.length = 100 := by decide +kernel

theorem nth_eq_table (i : ℕ) (hi : i < 100) : Nat.nth Nat.Prime i = primeTable.getD i 0 := by
  rw [← length_primeTable] at hi
  exact getD_primesBelow 542 i hi

-- The entry at index n is the witness for n. The unused entries are zero.
def witnesses : List ℕ :=
  [0, 0, 0, 2, 2, 3, 2, 2, 5, 0, 3, 3, 2, 3, 5, 2, 5, 5, 5, 2,
   7, 2, 3, 11, 3, 2, 5, 2, 5, 3, 11, 5, 7, 2, 5, 13, 3, 5, 2, 2,
   5, 3, 13, 3, 2, 11, 7, 3, 13, 13, 3, 2, 5, 7, 11, 11, 13, 5, 13, 2,
   3, 11, 2, 2, 3, 2, 2, 5, 17, 2, 11, 11, 5, 5, 2, 11, 17, 3, 13, 3,
   5, 11, 3, 13, 11, 3, 23, 5, 23, 7, 2, 11, 11, 2, 7, 3, 2, 19, 11, 5,
   43]

def witnessValid (n : ℕ) : Bool :=
  let p := witnesses.getD n 0
  decide (p < n) && trialPrime p &&
    trialPrime (primeTable.getD (n - 1) 0 ^ 2 + (primeTable.getD (p - 1) 0 - 1) ^ 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witnesses_valid :
    ((List.range' 3 98).filter (· != 9)).all witnessValid = true := by decide +kernel

end OMA.R_OeisA238585_conjecture_3_R2.H1Proof

open OMA.R_OeisA238585_conjecture_3_R2.H1Proof in
theorem OMA.solution : OMA.R_OeisA238585_conjecture_3_R2.H1 := by
  intro n hn h100 hn9
  have hmem : n ∈ (List.range' 3 98).filter (· != 9) := by
    simp only [List.mem_filter, List.mem_range'_1, bne_iff_ne]
    exact ⟨⟨hn, by omega⟩, hn9⟩
  have hgood := List.all_eq_true.mp witnesses_valid n hmem
  simp only [witnessValid, Bool.and_eq_true, decide_eq_true_eq, trialPrime_correct] at hgood
  obtain ⟨⟨hlt, hp⟩, hprime⟩ := hgood
  refine ⟨witnesses.getD n 0, hlt, hp, ?_⟩
  rw [nth_eq_table _ (by omega), nth_eq_table _ (by omega)]
  exact hprime
