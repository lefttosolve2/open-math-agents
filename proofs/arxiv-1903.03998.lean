import OMAStatements.S_arxiv_1903_03998

/-!
The exact ordinary/strict edge recursion, whole root arxiv-1903.03998.

Source: Per Alexandersson, "LLT polynomials, elementary symmetric functions
and melting lollipops", Journal of Algebraic Combinatorics 53 (2021), 299-325,
https://doi.org/10.1007/s10801-019-00929-z; arXiv:1903.03998v3,
Proposition 15, equation (10) in that version. Refereed journal article.
Canonical statement/definition: @unbowedgod, PR #138116.
Uses: #138116 (definition only).

Own proof code: compare the contribution of each coloring and split on the
strict constraints and the new ascent. No external proof code is copied.
This proves the selected recursion over every commutative semiring and finite
alphabet; it does not claim a new elementary-basis positivity formula.
-/

open OMA.S_arxiv_1903_03998

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  classical
  intro n m R inst ordinary strict e hne x q
  unfold llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  have hnot : e ∉ ordinary.filter (fun z => c z.1 < c z.2) :=
    fun h => hne (Finset.mem_filter.mp h).1
  have hcount : ((insert e ordinary).filter (fun z => c z.1 < c z.2)).card =
      (ordinary.filter (fun z => c z.1 < c z.2)).card +
        if c e.1 < c e.2 then 1 else 0 := by
    by_cases he : c e.1 < c e.2
    · rw [Finset.filter_insert, if_pos he, Finset.card_insert_of_notMem hnot]
      simp only [he, ite_true]
    · rw [Finset.filter_insert, if_neg he]
      simp only [he, ite_false, add_zero]
  by_cases hs : ∀ z ∈ strict, c z.1 < c z.2
  · by_cases he : c e.1 < c e.2
    · have hsi : ∀ z ∈ insert e strict, c z.1 < c z.2 := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact he
        · exact hs z hz
      simp only [if_pos hs, if_pos hsi, hcount, if_pos he, pow_succ]
      ring
    · have hsi : ¬∀ z ∈ insert e strict, c z.1 < c z.2 := by
        intro h
        exact he (h e (Finset.mem_insert_self e strict))
      simp only [if_pos hs, if_neg hsi, hcount, if_neg he, add_zero, mul_zero]
  · have hsi : ¬∀ z ∈ insert e strict, c z.1 < c z.2 := by
      intro h
      exact hs (fun z hz => h z (Finset.mem_insert_of_mem hz))
    simp only [if_neg hs, if_neg hsi, mul_zero, add_zero]

