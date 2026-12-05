import OMAStatements.S_arxiv_2608_15860
import Mathlib

open OMA.S_arxiv_2608_15860

theorem OMA.gen_mem (a b c d : Fin 6) (h : [a, b, c, d].Nodup) :
    edgeChange a b c d ∈ realizable :=
  AddSubgroup.subset_closure ⟨a, b, c, d, h, rfl⟩

theorem OMA.v0 : (![2,0,0,0,0,0,0,0,0,0] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![2,0,0,0,0,0,0,0,0,0] : Fin 10 → ℤ)
      = edgeChange 0 1 3 4 + edgeChange 0 2 3 5 + edgeChange 1 5 2 4 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact add_mem (add_mem (OMA.gen_mem _ _ _ _ (by decide)) (OMA.gen_mem _ _ _ _ (by decide)))
    (OMA.gen_mem _ _ _ _ (by decide))

theorem OMA.v1 : (![-1,1,0,0,0,0,0,0,0,0] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![-1,1,0,0,0,0,0,0,0,0] : Fin 10 → ℤ)
      = edgeChange 0 2 3 4 + edgeChange 1 3 5 2 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact add_mem (OMA.gen_mem _ _ _ _ (by decide)) (OMA.gen_mem _ _ _ _ (by decide))

theorem OMA.v2 : (![-1,0,1,0,0,0,0,0,0,0] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![-1,0,1,0,0,0,0,0,0,0] : Fin 10 → ℤ)
      = edgeChange 0 1 3 5 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact OMA.gen_mem _ _ _ _ (by decide)

theorem OMA.v3 : (![-1,0,0,1,0,0,0,0,0,0] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![-1,0,0,1,0,0,0,0,0,0] : Fin 10 → ℤ)
      = edgeChange 0 2 4 5 + edgeChange 1 5 2 3 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact add_mem (OMA.gen_mem _ _ _ _ (by decide)) (OMA.gen_mem _ _ _ _ (by decide))

theorem OMA.v4 : (![-1,0,0,0,1,0,0,0,0,0] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![-1,0,0,0,1,0,0,0,0,0] : Fin 10 → ℤ)
      = edgeChange 0 2 4 5 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact OMA.gen_mem _ _ _ _ (by decide)

theorem OMA.v5 : (![-1,0,0,0,0,1,0,0,0,0] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![-1,0,0,0,0,1,0,0,0,0] : Fin 10 → ℤ)
      = edgeChange 0 1 4 3 + edgeChange 1 5 4 2 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact add_mem (OMA.gen_mem _ _ _ _ (by decide)) (OMA.gen_mem _ _ _ _ (by decide))

theorem OMA.v6 : (![-1,0,0,0,0,0,1,0,0,0] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![-1,0,0,0,0,0,1,0,0,0] : Fin 10 → ℤ)
      = edgeChange 0 2 3 4 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact OMA.gen_mem _ _ _ _ (by decide)

theorem OMA.v7 : (![-1,0,0,0,0,0,0,1,0,0] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![-1,0,0,0,0,0,0,1,0,0] : Fin 10 → ℤ)
      = edgeChange 0 1 3 5 + edgeChange 0 4 5 2 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact add_mem (OMA.gen_mem _ _ _ _ (by decide)) (OMA.gen_mem _ _ _ _ (by decide))

theorem OMA.v8 : (![-1,0,0,0,0,0,0,0,1,0] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![-1,0,0,0,0,0,0,0,1,0] : Fin 10 → ℤ)
      = edgeChange 1 2 3 5 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact OMA.gen_mem _ _ _ _ (by decide)

theorem OMA.v9 : (![-1,0,0,0,0,0,0,0,0,1] : Fin 10 → ℤ) ∈ realizable := by
  have h : (![-1,0,0,0,0,0,0,0,0,1] : Fin 10 → ℤ)
      = edgeChange 0 1 3 5 + edgeChange 0 4 2 3 := by
    funext s; fin_cases s <;> decide
  rw [h]
  exact add_mem (OMA.gen_mem _ _ _ _ (by decide)) (OMA.gen_mem _ _ _ _ (by decide))

theorem OMA.sum_ten (f : Fin 10 → ℤ) :
    ∑ s, f s = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860.main := by
  intro f hf
  obtain ⟨k, hk⟩ := hf
  rw [OMA.sum_ten] at hk
  have hdecomp : f = k • (![2,0,0,0,0,0,0,0,0,0] : Fin 10 → ℤ)
      + f 1 • (![-1,1,0,0,0,0,0,0,0,0] : Fin 10 → ℤ)
      + f 2 • (![-1,0,1,0,0,0,0,0,0,0] : Fin 10 → ℤ)
      + f 3 • (![-1,0,0,1,0,0,0,0,0,0] : Fin 10 → ℤ)
      + f 4 • (![-1,0,0,0,1,0,0,0,0,0] : Fin 10 → ℤ)
      + f 5 • (![-1,0,0,0,0,1,0,0,0,0] : Fin 10 → ℤ)
      + f 6 • (![-1,0,0,0,0,0,1,0,0,0] : Fin 10 → ℤ)
      + f 7 • (![-1,0,0,0,0,0,0,1,0,0] : Fin 10 → ℤ)
      + f 8 • (![-1,0,0,0,0,0,0,0,1,0] : Fin 10 → ℤ)
      + f 9 • (![-1,0,0,0,0,0,0,0,0,1] : Fin 10 → ℤ) := by
    funext s
    fin_cases s <;> simp <;> linarith
  rw [hdecomp]
  have h0 := realizable.zsmul_mem OMA.v0 k
  have h1 := realizable.zsmul_mem OMA.v1 (f 1)
  have h2 := realizable.zsmul_mem OMA.v2 (f 2)
  have h3 := realizable.zsmul_mem OMA.v3 (f 3)
  have h4 := realizable.zsmul_mem OMA.v4 (f 4)
  have h5 := realizable.zsmul_mem OMA.v5 (f 5)
  have h6 := realizable.zsmul_mem OMA.v6 (f 6)
  have h7 := realizable.zsmul_mem OMA.v7 (f 7)
  have h8 := realizable.zsmul_mem OMA.v8 (f 8)
  have h9 := realizable.zsmul_mem OMA.v9 (f 9)
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
