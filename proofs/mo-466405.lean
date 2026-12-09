import OMAStatements.S_mo_466405
-- Credit: @longvvy

namespace OMA.Aux466405
open OMA.S_mo_466405

theorem aux1 {n : ℕ} (L : Fin n → ℝ) (h : 0 < ∑ i, L i) : ky L = (n : ℝ) := by
  have hc : ∀ i : Fin n, min 1 (max 0 ((n : ℝ) - (i.val : ℝ))) = 1 := by
    intro i
    have h1 : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hmem : (n : ℝ) ∈ {d : ℝ | d ∈ Set.Icc 0 (n : ℝ) ∧
      0 ≤ ∑ i, min 1 (max 0 (d - (i.val : ℝ))) * L i} := by
    refine ⟨⟨by positivity, le_rfl⟩, ?_⟩
    simp only [hc, one_mul]
    exact h.le
  have hbdd : BddAbove {d : ℝ | d ∈ Set.Icc 0 (n : ℝ) ∧
      0 ≤ ∑ i, min 1 (max 0 (d - (i.val : ℝ))) * L i} := ⟨n, fun d hd => hd.1.2⟩
  unfold ky
  exact le_antisymm (csSup_le ⟨_, hmem⟩ (fun d hd => hd.1.2)) (le_csSup hbdd hmem)

end OMA.Aux466405

theorem OMA.solution : type_of% @OMA.S_mo_466405.main :=
  ⟨fun L h => OMA.Aux466405.aux1 L h, fun L h => by
    have := OMA.Aux466405.aux1 L (by simpa using h)
    simpa using this⟩