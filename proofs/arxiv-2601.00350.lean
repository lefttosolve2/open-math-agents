import OMAStatements.S_arxiv_2601_00350

open OMA.S_arxiv_2601_00350
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_00350.main) := by
  intro h
  let d : Bool → ℝ≥0 → ℝ := fun _ u => 1 - Real.exp (-(u : ℝ))
  have hd : ∀ x u, d x u ∈ Set.Icc 0 1 := by
    intro x u
    have hu : (u : ℝ) ≥ 0 := u.coe_nonneg
    have he : Real.exp (-(u : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hp := Real.exp_pos (-(u : ℝ))
    exact ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  obtain ⟨ψ, hψ, hmax⟩ := h.1 Bool inferInstance inferInstance id d monotone_id
    (fun _ ht => ht) hd
  let focus : Bool → Bool → ℝ≥0 → ℝ≥0 := fun a x t => if x = a then t else 0
  have hf (a : Bool) : admissible cellCost id (focus a) := by
    constructor
    · intro x t u htu
      by_cases hx : x = a <;> simp [focus, hx, htu]
    · intro t
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      cases a <;> simp [focus, tsum_fintype, Fintype.sum_bool]
  have atCell (a : Bool) : 1 ≤ (ψ a 1 : ℝ) := by
    have v := hmax a 1 (focus a) (hf a)
    change 1 - Real.exp (-((focus a a 1 : ℝ≥0) : ℝ)) ≤ 1 - Real.exp (-(ψ a 1 : ℝ)) at v
    simp only [focus, if_pos rfl, NNReal.coe_one, sub_le_sub_iff_left,
      Real.exp_le_exp, neg_le_neg_iff] at v
    exact v
  have hb := (hψ.2 1).2
  simp only [tsum_fintype, Fintype.sum_bool, id_eq, NNReal.coe_one] at hb
  linarith [atCell true, atCell false]
