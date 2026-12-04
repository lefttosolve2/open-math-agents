import OMAStatements.S_arxiv_2608_15860
import Mathlib

open OMA.S_arxiv_2608_15860 in
theorem OMA.gen15860 (a b c d : Vertex) (h : [a, b, c, d].Nodup) :
    edgeChange a b c d ∈ realizable :=
  AddSubgroup.subset_closure ⟨a, b, c, d, h, rfl⟩

open OMA.S_arxiv_2608_15860 in
theorem OMA.basis15860 :
    (![2,0,0,0,0,0,0,0,0,0] : Split → ℤ) ∈ realizable ∧
    (![1,1,0,0,0,0,0,0,0,0] : Split → ℤ) ∈ realizable ∧
    (![1,0,1,0,0,0,0,0,0,0] : Split → ℤ) ∈ realizable ∧
    (![1,0,0,1,0,0,0,0,0,0] : Split → ℤ) ∈ realizable ∧
    (![1,0,0,0,1,0,0,0,0,0] : Split → ℤ) ∈ realizable ∧
    (![1,0,0,0,0,1,0,0,0,0] : Split → ℤ) ∈ realizable ∧
    (![1,0,0,0,0,0,1,0,0,0] : Split → ℤ) ∈ realizable ∧
    (![1,0,0,0,0,0,0,1,0,0] : Split → ℤ) ∈ realizable ∧
    (![1,0,0,0,0,0,0,0,1,0] : Split → ℤ) ∈ realizable ∧
    (![1,0,0,0,0,0,0,0,0,1] : Split → ℤ) ∈ realizable := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (![2,0,0,0,0,0,0,0,0,0] : Split → ℤ) =
        edgeChange 0 1 3 4 + edgeChange 0 2 3 5 + edgeChange 1 5 2 4 := by
      funext s; fin_cases s <;> decide
    rw [e]
    exact add_mem (add_mem (OMA.gen15860 _ _ _ _ (by decide)) (OMA.gen15860 _ _ _ _ (by decide)))
      (OMA.gen15860 _ _ _ _ (by decide))
  · have e : (![1,1,0,0,0,0,0,0,0,0] : Split → ℤ) = edgeChange 0 1 4 5 := by
      funext s; fin_cases s <;> decide
    rw [e]; exact OMA.gen15860 _ _ _ _ (by decide)
  · have e : (![1,0,1,0,0,0,0,0,0,0] : Split → ℤ) =
        -(edgeChange 0 2 3 4 + edgeChange 1 4 2 5) := by
      funext s; fin_cases s <;> decide
    rw [e]
    exact neg_mem (add_mem (OMA.gen15860 _ _ _ _ (by decide)) (OMA.gen15860 _ _ _ _ (by decide)))
  · have e : (![1,0,0,1,0,0,0,0,0,0] : Split → ℤ) = edgeChange 0 1 3 4 := by
      funext s; fin_cases s <;> decide
    rw [e]; exact OMA.gen15860 _ _ _ _ (by decide)
  · have e : (![1,0,0,0,1,0,0,0,0,0] : Split → ℤ) =
        edgeChange 0 1 3 4 - edgeChange 1 5 2 3 := by
      funext s; fin_cases s <;> decide
    rw [e]
    exact sub_mem (OMA.gen15860 _ _ _ _ (by decide)) (OMA.gen15860 _ _ _ _ (by decide))
  · have e : (![1,0,0,0,0,1,0,0,0,0] : Split → ℤ) = edgeChange 0 2 3 5 := by
      funext s; fin_cases s <;> decide
    rw [e]; exact OMA.gen15860 _ _ _ _ (by decide)
  · have e : (![1,0,0,0,0,0,1,0,0,0] : Split → ℤ) =
        -(edgeChange 0 1 3 5 + edgeChange 1 4 2 5) := by
      funext s; fin_cases s <;> decide
    rw [e]
    exact neg_mem (add_mem (OMA.gen15860 _ _ _ _ (by decide)) (OMA.gen15860 _ _ _ _ (by decide)))
  · have e : (![1,0,0,0,0,0,0,1,0,0] : Split → ℤ) = edgeChange 1 2 3 4 := by
      funext s; fin_cases s <;> decide
    rw [e]; exact OMA.gen15860 _ _ _ _ (by decide)
  · have e : (![1,0,0,0,0,0,0,0,1,0] : Split → ℤ) =
        edgeChange 0 1 3 4 - edgeChange 0 5 2 4 := by
      funext s; fin_cases s <;> decide
    rw [e]
    exact sub_mem (OMA.gen15860 _ _ _ _ (by decide)) (OMA.gen15860 _ _ _ _ (by decide))
  · have e : (![1,0,0,0,0,0,0,0,0,1] : Split → ℤ) = edgeChange 1 2 4 5 := by
      funext s; fin_cases s <;> decide
    rw [e]; exact OMA.gen15860 _ _ _ _ (by decide)

open OMA.S_arxiv_2608_15860 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860.main := by
  intro f ⟨k, hk⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := OMA.basis15860
  have key : f = (k - f 1 - f 2 - f 3 - f 4 - f 5 - f 6 - f 7 - f 8 - f 9) •
      (![2,0,0,0,0,0,0,0,0,0] : Split → ℤ) +
      f 1 • (![1,1,0,0,0,0,0,0,0,0] : Split → ℤ) +
      f 2 • (![1,0,1,0,0,0,0,0,0,0] : Split → ℤ) +
      f 3 • (![1,0,0,1,0,0,0,0,0,0] : Split → ℤ) +
      f 4 • (![1,0,0,0,1,0,0,0,0,0] : Split → ℤ) +
      f 5 • (![1,0,0,0,0,1,0,0,0,0] : Split → ℤ) +
      f 6 • (![1,0,0,0,0,0,1,0,0,0] : Split → ℤ) +
      f 7 • (![1,0,0,0,0,0,0,1,0,0] : Split → ℤ) +
      f 8 • (![1,0,0,0,0,0,0,0,1,0] : Split → ℤ) +
      f 9 • (![1,0,0,0,0,0,0,0,0,1] : Split → ℤ) := by
    have hs : ∑ s, f s = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
      simp [Fin.sum_univ_succ]; ring
    rw [hs] at hk
    funext s
    fin_cases s <;> simp <;> linarith
  rw [key]
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (zsmul_mem h0 _) (zsmul_mem h1 _)) (zsmul_mem h2 _)) (zsmul_mem h3 _)) (zsmul_mem h4 _))
    (zsmul_mem h5 _)) (zsmul_mem h6 _)) (zsmul_mem h7 _)) (zsmul_mem h8 _)) (zsmul_mem h9 _)
