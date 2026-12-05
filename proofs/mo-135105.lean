import OMAStatements.S_mo_135105

open OMA.S_mo_135105

namespace OMA.P_mo_135105
end OMA.P_mo_135105

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135105.main) := by
  intro h
  have hn : (0 : Polynomial ℂ).natDegree = 0 := Polynomial.natDegree_zero
  obtain ⟨δ, hδ, h⟩ := h 1 1 0 1 isCoprime_one_left one_ne_zero isCoprime_one_right one_ne_zero
    (by simp) (fun _ => 0)
    (fun i j _ => by
      apply Fin.ext
      have hi : (i : ℕ) < 0 + 1 := lt_of_lt_of_eq i.isLt (by rw [hn])
      have hj : (j : ℕ) < 0 + 1 := lt_of_lt_of_eq j.isLt (by rw [hn])
      omega)
    (by simp) 1 one_pos
  obtain ⟨P₁, Q₁, -, hP, hQ, -, -, h2⟩ := h (fun _ => ((δ/2 : ℝ) : ℂ)) (by
    have hc : (Finset.univ : Finset (Fin ((0 : Polynomial ℂ).natDegree + 1))).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fin, hn]
    beta_reduce
    rw [Finset.sum_const, hc, one_smul]
    simp [abs_of_pos hδ]
    try linarith)
  rw [Polynomial.natDegree_one] at hP hQ
  obtain ⟨p, rfl⟩ : ∃ p, P₁ = Polynomial.C p := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hP⟩
  obtain ⟨q, rfl⟩ : ∃ q, Q₁ = Polynomial.C q := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hQ⟩
  have h3 := (h2 ⟨0, by simp⟩).2
  simp at h3
  have h4 : (δ:ℂ) = 0 := by linear_combination (-2 : ℂ) * h3
  exact hδ.ne' (by exact_mod_cast h4)
