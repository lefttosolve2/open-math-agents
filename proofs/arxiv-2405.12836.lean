import OMAStatements.S_arxiv_2405_12836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12836.main := by
  intro n d _ p v D _ maxc hdeg
  classical
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges (OMA.S_arxiv_2405_12836.conflictGraph p v D)
  have hs : ∑ i, (OMA.S_arxiv_2405_12836.conflictGraph p v D).degree i ≤ n * maxc := by
    calc ∑ i, (OMA.S_arxiv_2405_12836.conflictGraph p v D).degree i ≤ ∑ _i : Fin n, maxc :=
          Finset.sum_le_sum (fun i _ => hdeg i)
      _ = n * maxc := by simp
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  convert (show 2 * (OMA.S_arxiv_2405_12836.conflictGraph p v D).edgeFinset.card ≤ n * maxc by
    rw [← h]; convert hs) using 1
  ring
