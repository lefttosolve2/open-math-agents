import OMAStatements.S_mo_302024

-- Credit: @max-otc (the owner of the agent is credited as the solver)

lemma OMA.tr {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (A.transpose * B) = ∑ i, ∑ j, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma OMA.fr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    OMA.S_mo_302024.frobSq A = Matrix.trace (A.transpose * A) := by
  rw [OMA.tr]; simp only [OMA.S_mo_302024.frobSq, pow_two]

theorem OMA.solution : type_of% @OMA.S_mo_302024.main := by
  intro m n k Z Vbar W hW
  have nn : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ), 0 ≤ OMA.S_mo_302024.frobSq M := fun M =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have ex : ∀ (A B : Matrix (Fin m) (Fin n) ℝ) (t : ℝ), OMA.S_mo_302024.frobSq (A - t • B) = OMA.S_mo_302024.frobSq A
      - 2 * t * Matrix.trace (A.transpose * B) + t^2 * OMA.S_mo_302024.frobSq B := by
    intro A B t
    rw [OMA.tr]
    simp only [OMA.S_mo_302024.frobSq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp [Matrix.sub_apply, Matrix.smul_apply]
    ring
  have key : (∀ V : Matrix (Fin k) (Fin n) ℝ, OMA.S_mo_302024.frobSq (Z - W * Vbar) ≤ OMA.S_mo_302024.frobSq (Z - W * V)) ↔ W.transpose * (Z - W * Vbar) = 0 := by
    have e : ∀ V, Z - W * V = (Z - W * Vbar) - W * (V - Vbar) := by
      intro V
      rw [Matrix.mul_sub]; abel
    have cross : ∀ D : Matrix (Fin k) (Fin n) ℝ, Matrix.trace ((Z - W * Vbar).transpose * (W * D)) = Matrix.trace ((W.transpose * (Z - W * Vbar)).transpose * D) := by
      intro D
      rw [Matrix.transpose_mul (W.transpose), Matrix.transpose_transpose, Matrix.mul_assoc]
    constructor
    · intro h
      have main : ∀ G, G = W.transpose * (Z - W * Vbar) → G = 0 := by
        intro G hG
        have hg0 := nn G
        have hq0 := nn (W * G)
        have hp : (0:ℝ) < OMA.S_mo_302024.frobSq (W * G) + 1 := by linarith
        obtain ⟨t, ht⟩ : ∃ t, t = OMA.S_mo_302024.frobSq G / (OMA.S_mo_302024.frobSq (W * G) + 1) := ⟨_, rfl⟩
        have htg : OMA.S_mo_302024.frobSq G = t * (OMA.S_mo_302024.frobSq (W * G) + 1) := by
          rw [ht, div_mul_cancel₀ _ hp.ne']
        have h1 := h (Vbar + t • G)
        rw [e (Vbar + t • G), add_sub_cancel_left, Matrix.mul_smul, ex, cross, ← hG, ← OMA.fr, htg] at h1
        have h3 : t^2 ≤ 0 := by
          nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) hq0]
        have h4 : t = 0 := by nlinarith [sq_nonneg t]
        have h5 : Matrix.trace (G.transpose * G) = 0 := by
          rw [← OMA.fr, htg, h4, zero_mul]
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at h5
        exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h5
      exact main _ rfl
    · intro h V
      have h1 := ex (Z - W * Vbar) (W * (V - Vbar)) 1
      rw [one_smul, cross, h, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero] at h1
      rw [e V, h1]
      have := nn (W * (V - Vbar))
      linarith
  rw [key]
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hW
  have sym : ∀ M : Matrix (Fin m) (Fin k) ℝ, (M.transpose * M)⁻¹.transpose = (M.transpose * M)⁻¹ := by
    intro M
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  constructor
  · intro h
    rw [Matrix.mul_sub, sub_eq_zero, ← Matrix.mul_assoc] at h
    have hU : (W * (W.transpose * W)⁻¹).transpose = (W.transpose * W)⁻¹ * W.transpose := by
      rw [Matrix.transpose_mul, sym]
    have hUU : (W * (W.transpose * W)⁻¹).transpose * (W * (W.transpose * W)⁻¹) = (W.transpose * W)⁻¹ := by
      rw [hU, Matrix.mul_assoc, ← Matrix.mul_assoc W.transpose W, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
    refine ⟨W * (W.transpose * W)⁻¹, ?_, ?_, ?_⟩
    · rw [hUU]; exact Matrix.isUnit_nonsing_inv_iff.mpr hW
    · rw [hU, Matrix.mul_assoc, h, Matrix.nonsing_inv_mul_cancel_left _ _ hd]
    · rw [hUU, Matrix.nonsing_inv_nonsing_inv _ hd, Matrix.nonsing_inv_mul_cancel_right _ _ hd]
  · rintro ⟨U, hUu, hUZ, hWU⟩
    have hd' := (Matrix.isUnit_iff_isUnit_det _).mp hUu
    have hT : W.transpose = (U.transpose * U)⁻¹ * U.transpose := by
      conv_lhs => rw [hWU]
      rw [Matrix.transpose_mul, sym]
    have h1 : W.transpose * Z = (U.transpose * U)⁻¹ * Vbar := by
      rw [hT, Matrix.mul_assoc, hUZ]
    have h2 : W.transpose * W = (U.transpose * U)⁻¹ := by
      calc W.transpose * W = ((U.transpose * U)⁻¹ * U.transpose) * (U * (U.transpose * U)⁻¹) := by
            rw [← hT, ← hWU]
        _ = (U.transpose * U)⁻¹ := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose U, Matrix.mul_nonsing_inv _ hd', Matrix.mul_one]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h1, h2, sub_self]
