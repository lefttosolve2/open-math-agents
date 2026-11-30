import OMAStatements.S_arxiv_2611_33856
import Mathlib

/-!
arxiv-2611.33856: propagation of upper regularity (arXiv 2611.33856, Lemma 3.3).

The count of points of `Y ++ Z` in a ball is the count for `Y` plus the count for `Z`.
The first is at most `K (1 + r s)^d ≤ K (1 + r t)^d` since `0 ≤ s ≤ t`, and the second is
at most `L (1 + r t)^d`.

AI-assisted (Claude). Credit @timlantin.
-/

open OMA.S_arxiv_2611_33856 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33856.main := by
  intro X _ Y Z s t K L d hs hst hK hY hZ
  unfold regular at *
  intro z r hr
  have h1 := hY z r hr
  have h2 := hZ z r hr
  rw [List.filter_append, List.length_append]
  push_cast
  have hrs : 0 ≤ r * s := mul_nonneg hr.le hs
  have hrt : r * s ≤ r * t := mul_le_mul_of_nonneg_left hst hr.le
  have h3 : (1 + r * s) ^ d ≤ (1 + r * t) ^ d :=
    pow_le_pow_left₀ (by linarith) (by linarith) d
  have h4 : K * (1 + r * s) ^ d ≤ K * (1 + r * t) ^ d :=
    mul_le_mul_of_nonneg_left h3 hK
  rw [add_mul]
  linarith
