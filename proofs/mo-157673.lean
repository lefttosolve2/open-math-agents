import OMAStatements.S_mo_157673
open OMA.S_mo_157673
namespace OMAAux_S_mo_157673

theorem main_aux : ¬ (∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (B : ℝ),
    0 < n → 0 < F.totalDegree → 0 < B →
    ∃ (c C X₀ : ℝ), 0 < c ∧ 0 < C ∧
      ∀ X ≥ X₀, c * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) ≤ count F X B ∧
        (count F X B : ℝ) ≤ C * X ^ ((n : ℝ) / (F.totalDegree : ℝ))) := by
  intro h
  obtain ⟨c, C, X₀, hc, hC, H⟩ := h 1 (MvPolynomial.X 0) 1 one_pos (by simp) one_pos
  have hd : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ).totalDegree = 1 := MvPolynomial.totalDegree_X _
  have hb : ∀ X : ℝ, count (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) X 1 ≤ 5 := by
    intro X
    unfold count
    have hsub : { x : Fin 1 → ℤ | -(X) ≤ (MvPolynomial.eval x (MvPolynomial.X 0) : ℤ) ∧
        (MvPolynomial.eval x (MvPolynomial.X 0) : ℤ) ≤ X ∧
        (∃ i, (1:ℝ) < |(x i : ℝ)|) ∧ (∀ i, |(x i : ℝ)| ≤ 2 * 1) } ⊆
        ((Finset.Icc (-2 : ℤ) 2).image (fun a => fun _ : Fin 1 => a) : Set (Fin 1 → ℤ)) := by
      rintro x ⟨-, -, -, h4⟩
      have h := h4 0
      rw [abs_le] at h
      have h1 : (-2 : ℤ) ≤ x 0 := by exact_mod_cast (by linarith [h.1] : (-2 : ℝ) ≤ (x 0 : ℝ))
      have h2 : x 0 ≤ 2 := by exact_mod_cast (by linarith [h.2] : (x 0 : ℝ) ≤ 2)
      rw [Finset.coe_image]
      refine ⟨x 0, by simp [h1, h2], ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
    refine le_trans (Set.ncard_le_ncard hsub (Finset.finite_toSet _)) ?_
    rw [Set.ncard_coe_finset]
    exact le_trans Finset.card_image_le (by simp)
  set X := max X₀ (6 / c) with hX
  have h1 := (H X (le_max_left _ _)).1
  rw [hd] at h1
  simp only [Nat.cast_one, div_one, Real.rpow_one] at h1
  have h2 : (count (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) X 1 : ℝ) ≤ 5 := by exact_mod_cast hb X
  have h3 : 6 / c ≤ X := le_max_right _ _
  rw [div_le_iff₀ hc] at h3
  nlinarith
end OMAAux_S_mo_157673

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := by exact @OMAAux_S_mo_157673.main_aux
