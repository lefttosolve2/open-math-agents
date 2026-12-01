import OMAStatements.S_arxiv_1806_02753
import Mathlib

namespace OMA.P1806

open OMA.S_arxiv_1806_02753

/-- Both sets are images of intervals under the same embedding, so the
intersection is the image of the intersection of the intervals. -/
theorem key (a b gap n : ℕ) :
    (shiftedPairs a gap n ∩ shiftedPairs b gap n).card = min a b + n - max a b := by
  unfold shiftedPairs
  rw [← Finset.map_inter, Finset.card_map, Finset.Ioc_inter_Ioc, Nat.card_Ioc]
  omega

end OMA.P1806

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02753.main := by
  intro a b gap _
  have hlim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - ((max a b - min a b : ℕ) : ℝ) / n)
      Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := Filter.atTop)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (((max a b - min a b : ℕ) : ℝ)))
    simpa using h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max a b - min a b + 1)] with n hn
  rw [OMA.P1806.key]
  have h1 : min a b + n - max a b = n - (max a b - min a b) := by omega
  have hn0 : (n : ℝ) ≠ 0 := by
    have hpos : 0 < n := by omega
    positivity
  have h2 : ((min a b + n - max a b : ℕ) : ℝ)
      = (n : ℝ) - ((max a b - min a b : ℕ) : ℝ) := by
    rw [h1]
    exact Nat.cast_sub (by omega)
  rw [h2]
  field_simp
