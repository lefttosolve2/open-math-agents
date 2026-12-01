import OMAStatements.S_mo_331760

namespace OMA.W_mo_331760

theorem sol : ∃ P Q : ℝ → ℝ,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, P x ≠ 0 ∧ (P x - x)^2 + 1 = x^2 + 1) ∧
      (∀ x ∈ Set.Ioo (1/2 : ℝ) 1, Q x ≠ 0 ∧ (Q x - x)^2 + 1 = x^2 + 1 ∧
        x^2 + 1 > (1 - x)^2 + 1 ∧ P x = Q x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) (1/2), Q x ≠ 1 ∧
        (Q x - x)^2 + 1 = (1 - x)^2 + 1 ∧
        x^2 + 1 < (1 - x)^2 + 1 ∧ P x ≠ Q x) ∧
      (Set.Ioo (1/2 : ℝ) 1).Infinite ∧
      Set.InjOn (fun x : ℝ => x^2 + 1) (Set.Ioo (1/2 : ℝ) 1) := by
  refine ⟨fun x => 2 * x, fun x => if 1/2 < x then 2 * x else 2 * x - 1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨h0, h1⟩
    exact ⟨by simp only; linarith, by simp only; ring⟩
  · rintro x ⟨h0, h1⟩
    simp only [if_pos h0]
    exact ⟨by linarith, by ring, by nlinarith, trivial⟩
  · rintro x ⟨h0, h1⟩
    have h : ¬ (1/2 < x) := by linarith
    simp only [if_neg h]
    exact ⟨by intro h; linarith, by ring, by nlinarith, by intro h; linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · rintro x ⟨h0, h1⟩ y ⟨h2, h3⟩ h
    simp only at h
    nlinarith

end OMA.W_mo_331760

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := OMA.W_mo_331760.sol
