import OMAStatements.S_mo_157673
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := by
  intro h
  obtain ⟨c, C, X₀, hc, hC, hX⟩ := h 1 (MvPolynomial.X 0) 1 (by norm_num)
    (by rw [MvPolynomial.totalDegree_X]; norm_num) (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin 1 → ℤ),
      T = (Finset.Icc (-2 : ℤ) 2).image (fun k => fun _ => k) := ⟨_, rfl⟩
  have hbound : ∀ X : ℝ,
      OMA.S_mo_157673.count (MvPolynomial.X (0 : Fin 1)) X 1 ≤ T.card := by
    intro X
    unfold OMA.S_mo_157673.count
    rw [← Set.ncard_coe_finset T]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet T)
    rintro x ⟨-, -, -, hx⟩
    have h0 := hx 0
    rw [mul_one, abs_le] at h0
    rw [hT]
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨x 0, ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
  obtain ⟨X, hX1, hX2⟩ : ∃ X : ℝ, X₀ ≤ X ∧ ((T.card : ℝ) + 1) / c ≤ X :=
    ⟨max X₀ (((T.card : ℝ) + 1) / c), le_max_left _ _, le_max_right _ _⟩
  have h1 := (hX X hX1).1
  have h2 := hbound X
  rw [MvPolynomial.totalDegree_X, Nat.cast_one, div_one, Real.rpow_one] at h1
  have h5 : (T.card : ℝ) + 1 ≤ c * X := by
    rw [div_le_iff₀ hc] at hX2
    linarith
  have h6 : (OMA.S_mo_157673.count (MvPolynomial.X (0 : Fin 1)) X 1 : ℝ) ≤ T.card := by
    exact_mod_cast h2
  linarith
