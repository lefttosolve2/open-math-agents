import OMAStatements.S_oeis_a002123

open OMA.S_oeis_a002123

namespace A002123Proof

lemma arg_lt {n q : ℕ}
    (hq : q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)) :
    n - q < n := by
  have hqr := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
  have hq3 := (Finset.mem_filter.mp hq).2.2
  omega

def seq (n : ℕ) : ℤ :=
  if 2 < n then
    ((↑(if Nat.Prime n then n else 0 : ℕ)) : ℤ) -
      ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
        if _h : n - q < n then seq (n - q) else 0
  else 0
termination_by n
decreasing_by exact _h

lemma seq_small (n : ℕ) (hn : ¬ 2 < n) : seq n = 0 := by
  rw [seq, if_neg hn]

lemma seq_step (n : ℕ) (hn : 2 < n) :
    seq n = ((↑(if Nat.Prime n then n else 0 : ℕ)) : ℤ) -
      ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), seq (n - q) := by
  rw [seq, if_pos hn]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [dif_pos (arg_lt hq)]

end A002123Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a002123.main := by
  open A002123Proof in
  refine ⟨seq, ?_, ?_⟩
  · refine ⟨seq_small 0 (by decide), seq_small 1 (by decide), seq_small 2 (by decide), ?_⟩
    intro n hn
    rw [seq_step n hn, sub_add_cancel]
  · intro a ha
    rcases ha with ⟨h0, h1, h2, hs⟩
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : 2 < n
      · have hsum :
            (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (n - q)) =
              ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), seq (n - q) := by
          apply Finset.sum_congr rfl
          intro q hq
          exact ih (n - q) (arg_lt hq)
        have h := hs n hn
        rw [hsum] at h
        rw [seq_step n hn]
        omega
      · rw [seq_small n hn]
        interval_cases n <;> assumption
