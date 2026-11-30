import OMAStatements.S_mo_179549

open OMA.S_mo_179549

private abbrev gr (u v : Bool) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j =>
    (i.val < 2 ∧ 2 ≤ j.val) ∨ (u = true ∧ i.val < 2 ∧ j.val < 2) ∨ (v = true ∧ 2 ≤ i.val ∧ 2 ≤ j.val)

theorem OMA.solution : type_of% @OMA.S_mo_179549.main := by
  have en (u v : Bool) (x : Fin 4 → ℝ) : energy (gr u v) x =
      2 * ((x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 +
        (if u then (x 0 - x 1) ^ 2 else 0) + (if v then (x 2 - x 3) ^ 2 else 0)) := by
    cases u <;> cases v <;> simp +decide [energy, gr, SimpleGraph.fromRel_adj, Fin.sum_univ_four] <;> ring
  have gp (u v : Bool) : IsGap (gr u v) (if u && v then 4 else 2) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [en]; simp only [Fin.sum_univ_four] at hx ⊢
      rw [show x 3 = -(x 0 + x 1 + x 2) by linarith]
      cases u <;> cases v <;> simp <;> nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1 + 2 * x 2)]
    · cases u <;> cases v
      · exact ⟨![1, -1, 0, 0], fun h => by simpa using congrFun h 0, by norm_num [Fin.sum_univ_four], by rw [en]; norm_num [Fin.sum_univ_four]⟩
      · exact ⟨![1, -1, 0, 0], fun h => by simpa using congrFun h 0, by norm_num [Fin.sum_univ_four], by rw [en]; norm_num [Fin.sum_univ_four]⟩
      · exact ⟨![0, 0, 1, -1], fun h => by simpa using congrFun h 2, by norm_num [Fin.sum_univ_four], by rw [en]; norm_num [Fin.sum_univ_four]⟩
      · exact ⟨![1, -1, 0, 0], fun h => by simpa using congrFun h 0, by norm_num [Fin.sum_univ_four], by rw [en]; norm_num [Fin.sum_univ_four]⟩
  intro h
  have hi : gr false true ⊓ gr true false = gr false false := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hu : gr false true ⊔ gr true false = gr true true := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have bad := h 4 (by decide) (gr false true) (gr true false) (hi ▸ by unfold gr; decide)
    2 2 2 4 (gp false true) (gp true false) (hi ▸ gp false false) (hu ▸ gp true true)
  norm_num at bad
