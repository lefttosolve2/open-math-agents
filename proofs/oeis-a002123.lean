import OMAStatements.S_oeis_a002123
import Mathlib

-- Problem: oeis-a002123
-- Upstream: formal-conjectures statements/oeis-a002123.lean (declaration OMA.S_oeis_a002123.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The defining relation is a strong recursion: for n > 2, a n is determined by the values a (n - q),
q an odd prime below n, all at smaller indices. Define the sequence by well-founded recursion
(existence) and show any solution agrees with it by strong induction (uniqueness).
-/

namespace OMA.D_oeis_a002123

def P (n : ℕ) : Finset ℕ := (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)

def seq (n : ℕ) : ℤ :=
  if _h : n ≤ 2 then 0 else
    (((if Nat.Prime n then n else 0 : ℕ)) : ℤ) - ∑ q ∈ (P n).attach, seq (n - q.1)
termination_by n
decreasing_by
  have hq := q.2
  simp only [P, Finset.mem_filter, Finset.mem_range] at hq
  omega

lemma seq_small (n : ℕ) (h : n ≤ 2) : seq n = 0 := by
  rw [seq]; simp [h]

lemma seq_big (n : ℕ) (h : 2 < n) :
    seq n + ∑ q ∈ P n, seq (n - q) = (((if Nat.Prime n then n else 0 : ℕ)) : ℤ) := by
  rw [seq, dif_neg (by omega), Finset.sum_attach (P n) (fun q => seq (n - q))]
  ring

end OMA.D_oeis_a002123

open OMA.D_oeis_a002123 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002123.main := by
  refine ⟨seq, ⟨seq_small 0 (by norm_num), seq_small 1 (by norm_num), seq_small 2 (by norm_num),
    fun n hn => seq_big n hn⟩, ?_⟩
  rintro b ⟨h0, h1, h2, hrec⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 2 < n
    · have hb := hrec n hn
      have hs := seq_big n hn
      have hsum : ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), b (n - q) =
          ∑ q ∈ P n, seq (n - q) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [P, Finset.mem_filter, Finset.mem_range] at hq
        exact ih (n - q) (by omega)
      rw [hsum] at hb
      linarith
    · rw [seq_small n (by omega)]
      interval_cases n <;> assumption
