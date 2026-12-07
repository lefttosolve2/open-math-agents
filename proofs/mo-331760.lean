import OMAStatements.S_mo_331760

namespace OMA.S_mo_331760_Proof

private theorem main_proof :
    ∃ P Q : ℝ → ℝ,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, P x ≠ 0 ∧ (P x - x) ^ 2 + 1 = x ^ 2 + 1) ∧
      (∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, Q x ≠ 0 ∧ (Q x - x) ^ 2 + 1 = x ^ 2 + 1 ∧
        x ^ 2 + 1 > (1 - x) ^ 2 + 1 ∧ P x = Q x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), Q x ≠ 1 ∧
        (Q x - x) ^ 2 + 1 = (1 - x) ^ 2 + 1 ∧
        x ^ 2 + 1 < (1 - x) ^ 2 + 1 ∧ P x ≠ Q x) ∧
      (Set.Ioo (1 / 2 : ℝ) 1).Infinite ∧
      Set.InjOn (fun x : ℝ => x ^ 2 + 1) (Set.Ioo (1 / 2 : ℝ) 1) := by
  classical
  refine ⟨fun x => 2 * x, fun x => if (1 / 2 : ℝ) < x then 2 * x else 2 * x - 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by ring⟩
  · intro x hx
    dsimp only
    rw [if_pos hx.1]
    exact ⟨by linarith [hx.1], by ring, by nlinarith [hx.1], rfl⟩
  · intro x hx
    dsimp only
    rw [if_neg (not_lt.mpr (le_of_lt hx.2))]
    exact ⟨by linarith [hx.2], by ring, by nlinarith [hx.2], by linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · intro x hx y hy hxy
    have hsq : (x - y) * (x + y) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with h1 | h2
    · linarith
    · linarith [hx.1, hy.1]

end OMA.S_mo_331760_Proof

theorem OMA.solution : type_of% @OMA.S_mo_331760.main :=
  OMA.S_mo_331760_Proof.main_proof
