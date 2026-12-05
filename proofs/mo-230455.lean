import OMAStatements.S_mo_230455
open OMA.S_mo_230455
open Matrix
namespace OMAAux_S_mo_230455

theorem main_aux :
    ∀ (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ) (lams ν : Fin n → ℂ),
      UnitaryMatrix U → UnitaryMatrix V →
      ∃ π : Equiv.Perm (Fin n),
        (∑ i, ‖lams i - ν (π i)‖^2) ≤
          frobeniusSq (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ)  := by
  intro n U V lams ν hU hV
  obtain ⟨hU1, hU2⟩ := hU
  obtain ⟨hV1, hV2⟩ := hV
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin n) (Fin n) ℂ, W = Uᴴ * V := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℂ, M = U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ := ⟨_, rfl⟩
  rw [← hM]
  have hW1 : W * Wᴴ = 1 := by
    rw [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2, Matrix.one_mul, hU1]
  have hW2 : Wᴴ * W = 1 := by
    rw [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hV1]
  have hC : ∀ i j, (Uᴴ * M * V) i j = (lams i - ν j) * W i j := by
    have h1 : Uᴴ * (U * diagonal lams * Uᴴ) * V = diagonal lams * W := by
      rw [hW]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    have h2 : Uᴴ * (V * diagonal ν * Vᴴ) * V = W * diagonal ν := by
      rw [hW]
      simp only [Matrix.mul_assoc]
      rw [hV1, Matrix.mul_one]
    intro i j
    rw [hM, Matrix.mul_sub, Matrix.sub_mul, h1, h2, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have htr : ∀ A : Matrix (Fin n) (Fin n) ℂ, Matrix.trace (Aᴴ * A) = ((frobeniusSq A : ℝ) : ℂ) := by
    intro A
    simp only [frobeniusSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Complex.star_def, Complex.conj_mul']
  have hfro : frobeniusSq (Uᴴ * M * V) = frobeniusSq M := by
    have : (Uᴴ * M * V)ᴴ * (Uᴴ * M * V) = Vᴴ * (Mᴴ * M) * V := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
    have h := htr (Uᴴ * M * V)
    rw [this, Matrix.trace_mul_cycle, hV2, Matrix.one_mul, htr] at h
    exact_mod_cast h.symm
  have hrow : ∀ A : Matrix (Fin n) (Fin n) ℂ, A * Aᴴ = 1 → ∀ i, ∑ j, ‖A i j‖ ^ 2 = 1 := by
    intro A hA i
    have h := congrFun (congrFun hA i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have : ((∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]
      push_cast
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    exact_mod_cast this
  have hD : (Matrix.of fun i j => ‖W i j‖ ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => sq_nonneg _, fun i => hrow W hW1 i, fun j => ?_⟩
    have h := hrow Wᴴ (by rw [conjTranspose_conjTranspose]; exact hW2) j
    simpa [Matrix.conjTranspose_apply] using h
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  obtain ⟨σ₀, -, hσ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) => ∑ i, ‖lams i - ν (σ i)‖ ^ 2) Finset.univ_nonempty
  refine ⟨σ₀, ?_⟩
  have hkey : ∑ i, ∑ j, ‖W i j‖ ^ 2 * ‖lams i - ν j‖ ^ 2 = ∑ σ, w σ * ∑ i, ‖lams i - ν (σ i)‖ ^ 2 := by
    have h1 : ∀ i j, ‖W i j‖ ^ 2 = ∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0 := by
      intro i j
      have := congrFun (congrFun hw2 i) j
      rw [Matrix.sum_apply] at this
      rw [show ‖W i j‖ ^ 2 = (Matrix.of fun i j => ‖W i j‖ ^ 2) i j from rfl, ← this]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    simp only [h1, Finset.sum_mul, ite_mul, zero_mul, Finset.mul_sum]
    rw [eq_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  have hS : ∑ σ, w σ * ∑ i, ‖lams i - ν (σ i)‖ ^ 2 = frobeniusSq M := by
    rw [← hkey, ← hfro]
    unfold frobeniusSq
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hC, norm_mul, mul_pow, mul_comm]
  calc _ = ∑ σ, w σ * ∑ i, ‖lams i - ν (σ₀ i)‖ ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ σ, w σ * ∑ i, ‖lams i - ν (σ i)‖ ^ 2 :=
        Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hσ σ (Finset.mem_univ _)) (hw0 σ))
    _ = _ := hS
end OMAAux_S_mo_230455

theorem OMA.solution : type_of% @OMA.S_mo_230455.main := by exact @OMAAux_S_mo_230455.main_aux
