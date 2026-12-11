import OMAStatements.S_oeis_a002123
import Mathlib
def OMA.seqA (n : ℕ) : ℤ :=
  if n ≤ 2 then 0 else
    ((if Nat.Prime n then n else 0 : ℕ) : ℤ) -
      ∑ q ∈ ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)).attach, OMA.seqA (n - q.1)
decreasing_by
  have h := q.2
  simp only [Finset.mem_filter, Finset.mem_range] at h
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a002123.main := by
  have key : ∀ n, 2 < n → OMA.seqA n +
      (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), OMA.seqA (n - q)) =
        ((if Nat.Prime n then n else 0 : ℕ) : ℤ) := by
    intro n hn
    rw [OMA.seqA, if_neg (by omega)]
    rw [Finset.sum_attach ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)) (fun q => OMA.seqA (n - q))]
    ring
  refine ⟨OMA.seqA, ⟨by rw [OMA.seqA]; simp, by rw [OMA.seqA]; simp, by rw [OMA.seqA]; simp, key⟩, ?_⟩
  rintro b ⟨h0, h1, h2, hb⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 2 < n
    · have e1 := hb n hn
      have e2 := key n hn
      have hs : (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), b (n - q)) =
          ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), OMA.seqA (n - q) := by
        apply Finset.sum_congr rfl
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_range] at hq
        exact ih _ (by omega)
      rw [hs] at e1
      linarith
    · interval_cases n
      · rw [h0, OMA.seqA]; simp
      · rw [h1, OMA.seqA]; simp
      · rw [h2, OMA.seqA]; simp
