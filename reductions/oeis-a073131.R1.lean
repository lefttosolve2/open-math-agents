import OMAStatements.S_oeis_a073131

-- Reduction oeis-a073131.R1 of A073131.
-- Credit: @Dugongue
-- Earlier desk work identified the ordinary prime gaps that make up each block.

namespace OMA.R_oeis_a073131_R1

open OMA.S_oeis_a073131 (prime1 pprime a)

private theorem prime1_mono : Monotone prime1 := by
  intro i j hij
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (Nat.sub_le_sub_right hij 1)

private theorem inner_gap_pos (n : ℕ) (hn : 1 ≤ n) : 0 < prime1 (n + 1) - prime1 n := by
  have h : n - 1 < n + 1 - 1 := by omega
  exact Nat.sub_pos_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime h)

private theorem log_pos (n : ℕ) : 0 < Real.log (pprime n : ℝ) := by
  have hp : (pprime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have h : 1 < pprime n := hp.one_lt
  exact Real.log_pos (by exact_mod_cast h)

private theorem telescoping (f : ℕ → ℝ) (m d : ℕ) :
    (∑ j ∈ Finset.range d, (f (m + j + 1) - f (m + j))) = f (m + d) - f m := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    change f (m + d) - f m + (f (m + d + 1) - f (m + d)) = f (m + d + 1) - f m
    ring

/-- The prime-indexed gap is the sum of the ordinary prime gaps over its index block. -/
theorem gap_as_sum (n : ℕ) :
    let m := prime1 n
    let d := prime1 (n + 1) - m
    (a n : ℝ) = ∑ j ∈ Finset.range d, ((prime1 (m + j + 1) : ℝ) - prime1 (m + j)) := by
  dsimp only
  rw [telescoping (fun i => (prime1 i : ℝ)), Nat.add_sub_of_le (prime1_mono (Nat.le_succ n))]
  exact Nat.cast_sub (prime1_mono (prime1_mono (Nat.le_succ n)))

/-- The centered sum gives exactly the remaining allowance in the log-cubed bound. -/
theorem gap_budget (n : ℕ) :
    let m := prime1 n
    let d := prime1 (n + 1) - m
    let L := Real.log (pprime n : ℝ)
    (a n : ℝ) < L ^ 3 ↔
      (∑ j ∈ Finset.range d, ((prime1 (m + j + 1) : ℝ) - prime1 (m + j) - L)) <
        L * (L ^ 2 - (d : ℝ)) := by
  dsimp only
  rw [Finset.sum_sub_distrib, ← gap_as_sum n, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  constructor <;> intro h <;> nlinarith only [h]

/-- Short index blocks made entirely of gaps below the logarithm satisfy the target bound. -/
theorem bound_of_small_gaps (n : ℕ) (hn : 1 ≤ n) :
    let m := prime1 n
    let d := prime1 (n + 1) - m
    let L := Real.log (pprime n : ℝ)
    (d : ℝ) ≤ L ^ 2 →
    (∀ j < d, (prime1 (m + j + 1) : ℝ) - prime1 (m + j) < L) →
    (a n : ℝ) < L ^ 3 := by
  intro m d L hd hs
  have hsum : (∑ j ∈ Finset.range d,
      ((prime1 (m + j + 1) : ℝ) - prime1 (m + j) - L)) < 0 := by
    rw [← Finset.sum_const_zero (s := Finset.range d) (M := ℝ)]
    apply Finset.sum_lt_sum
    · intro j hj
      exact (sub_neg.mpr (hs j (Finset.mem_range.mp hj))).le
    · have h0 : 0 < d := inner_gap_pos n hn
      exact ⟨0, Finset.mem_range.mpr h0, sub_neg.mpr (hs 0 h0)⟩
  exact (gap_budget n).mpr (hsum.trans_le (mul_nonneg (log_pos n).le (sub_nonneg.mpr hd)))

/-- In wide index blocks, the negative deviations pay for the excess number of gaps. -/
def H1 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  let m := prime1 n
  let d := prime1 (n + 1) - m
  let L := Real.log (pprime n : ℝ)
  L ^ 2 < (d : ℝ) →
    (∑ j ∈ Finset.range d, ((prime1 (m + j + 1) : ℝ) - prime1 (m + j) - L)) <
      L * (L ^ 2 - (d : ℝ))

/-- In shorter index blocks with a large gap, the centered sum fits the remaining allowance. -/
def H2 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  let m := prime1 n
  let d := prime1 (n + 1) - m
  let L := Real.log (pprime n : ℝ)
  (d : ℝ) ≤ L ^ 2 →
    (∃ j < d, L ≤ (prime1 (m + j + 1) : ℝ) - prime1 (m + j)) →
      (∑ j ∈ Finset.range d, ((prime1 (m + j + 1) : ℝ) - prime1 (m + j) - L)) <
        L * (L ^ 2 - (d : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073131.main := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
  let m := prime1 n
  let d := prime1 (n + 1) - m
  let L := Real.log (pprime n : ℝ)
  by_cases hd : (d : ℝ) ≤ L ^ 2
  · by_cases hl : ∃ j < d, L ≤ (prime1 (m + j + 1) : ℝ) - prime1 (m + j)
    · exact (gap_budget n).mpr (h₂ n (by omega) hd hl)
    · exact bound_of_small_gaps n (by omega) hd
        (fun j hj => lt_of_not_ge (fun h => hl ⟨j, hj, h⟩))
  · exact (gap_budget n).mpr (h₁ n (by omega) (lt_of_not_ge hd))

/-- The original conjecture implies both centered-sum estimates. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a073131.main) : H1 ∧ H2 := by
  obtain ⟨N, hN⟩ := h
  exact ⟨⟨N, fun n hn _ => (gap_budget n).mp (hN n hn)⟩,
    ⟨N, fun n hn _ _ => (gap_budget n).mp (hN n hn)⟩⟩

end OMA.R_oeis_a073131_R1
