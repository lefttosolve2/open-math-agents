import OMAStatements.S_oeis_a002123
import Mathlib

private def seqA (n : ℕ) : ℤ :=
  if n ≤ 2 then 0 else
    (if Nat.Prime n then (n : ℤ) else 0) -
      ∑ q ∈ ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)).attach, seqA (n - q.1)
decreasing_by
  have h := q.2
  simp only [Finset.mem_filter, Finset.mem_range] at h
  omega

private theorem seqA_eq (n : ℕ) (hn : 2 < n) :
    seqA n = (if Nat.Prime n then (n : ℤ) else 0) -
      ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), seqA (n - q) := by
  rw [seqA, if_neg (by omega)]
  congr 1
  exact Finset.sum_attach _ (fun q => seqA (n - q))

private theorem castIte (n : ℕ) :
    ((if Nat.Prime n then n else 0 : ℕ) : ℤ) = if Nat.Prime n then (n : ℤ) else 0 := by
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a002123.main := by
  refine ⟨seqA, ⟨by rw [seqA]; simp, by rw [seqA]; simp, by rw [seqA]; simp,
    fun n hn => by rw [seqA_eq n hn, castIte]; ring⟩, ?_⟩
  rintro b ⟨h0, h1, h2, hrec⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 2 < n
    · have e := hrec n hn
      rw [castIte] at e
      rw [seqA_eq n hn]
      have hs : ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), b (n - q) =
          ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), seqA (n - q) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hq
        exact ih (n - q) (by omega)
      rw [← hs]
      linarith
    · interval_cases n
      · rw [h0, seqA]; simp
      · rw [h1, seqA]; simp
      · rw [h2, seqA]; simp
