import OMAStatements.S_arxiv_2405_12836
import Mathlib

/-!
Handshake lemma: the sum of the degrees is twice the number of edges, and it is at most
`n * maxc` because every degree is at most `maxc`.
-/

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12836.main := by
  intro n d _ p v D _ maxc hdeg
  have h := (OMA.S_arxiv_2405_12836.conflictGraph p v D).sum_degrees_eq_twice_card_edges
  have h2 : ∑ i, (OMA.S_arxiv_2405_12836.conflictGraph p v D).degree i ≤ n * maxc := by
    calc ∑ i, (OMA.S_arxiv_2405_12836.conflictGraph p v D).degree i
        ≤ ∑ _i : Fin n, maxc := Finset.sum_le_sum fun i _ => hdeg i
      _ = n * maxc := by simp
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  linarith
