import OMAStatements.S_arxiv_2509_03544
import Mathlib

theorem OMA.S_arxiv_2509_03544_card :
    ((Finset.univ : Finset (DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 ×
        DihedralGroup 5)).filter
      (fun x : DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 =>
        x.2.1 = x.1⁻¹ * x.2.2.1 * x.1 ∧ x.2.2.1 = x.2.2.2⁻¹ * x.2.1 * x.2.2.2 ∧
        x.1 = x.2.2.1⁻¹ * x.1 * x.2.2.1 ∧ x.2.2.2 = x.2.2.1⁻¹ * x.2.2.2 * x.2.2.1)).card = 220 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) := by
  intro h
  have := OMA.S_arxiv_2509_03544_card
  rw [h] at this
  exact absurd this (by norm_num)
