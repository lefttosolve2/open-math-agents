import OMAStatements.S_mo_230455

-- Problem: Weyl-type inequality for non-Hermitian matrices?
-- Upstream: formal-conjectures statements/mo-230455.lean:0 (declaration OMA.S_mo_230455.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open Matrix OMA.S_mo_230455

namespace OMA.HW

/-- The squared Frobenius norm is the trace of `Aᴴ * A`. -/
lemma frob_eq_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ((frobeniusSq A : ℝ) : ℂ) = (Aᴴ * A).trace := by
  unfold frobeniusSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul']
  rfl

/-- Unitary invariance of the squared Frobenius norm. -/
lemma frob_inv {n : ℕ} (U V M : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    frobeniusSq (Uᴴ * M * V) = frobeniusSq M := by
  have h : ((frobeniusSq (Uᴴ * M * V) : ℝ) : ℂ) = ((frobeniusSq M : ℝ) : ℂ) := by
    rw [frob_eq_trace, frob_eq_trace]
    have hU' : ∀ X : Matrix (Fin n) (Fin n) ℂ, U * (Uᴴ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    have e : (Uᴴ * M * V)ᴴ * (Uᴴ * M * V) = Vᴴ * (Mᴴ * M * V) := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hU']
    rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one]
  exact_mod_cast h

lemma row_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (h : W * Wᴴ = 1) (i : Fin n) :
    ∑ j, ‖W i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at h1
  have h2 : ((∑ j, ‖W i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.mul_conj']
    rfl
  exact_mod_cast h2

lemma col_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (h : Wᴴ * W = 1) (j : Fin n) :
    ∑ i, ‖W i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at h1
  have h2 : ((∑ i, ‖W i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.conj_mul']
    rfl
  exact_mod_cast h2

/-- A linear functional on a doubly stochastic matrix is bounded below by its value
at some permutation (Birkhoff). -/
lemma exists_perm_le {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S ∈ doublyStochastic ℝ (Fin n)) (c : Fin n → Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∑ i, c i (σ i) ≤ ∑ i, ∑ j, c i j * S i j := by
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hS
  obtain ⟨σ0, -, hσ0⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => ∑ i, c i (σ i)) ⟨1, Finset.mem_univ _⟩
  refine ⟨σ0, ?_⟩
  have hSij : ∀ i j, S i j = ∑ σ : Equiv.Perm (Fin n), w σ * (if σ i = j then 1 else 0) := by
    intro i j
    rw [← hw2]
    simp [Matrix.sum_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have key : ∑ i, ∑ j, c i j * S i j = ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, c i (σ i) := by
    simp_rw [hSij, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [key]
  calc ∑ i, c i (σ0 i) = ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, c i (σ0 i) := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, c i (σ i) :=
        Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (hσ0 σ (Finset.mem_univ _)) (hw0 σ)

end OMA.HW

theorem OMA.solution : type_of% @OMA.S_mo_230455.main := by
  intro n U V lams ν hU hV
  obtain ⟨hU1, hU2⟩ := hU
  obtain ⟨hV1, hV2⟩ := hV
  have hW1 : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, hV2, Matrix.one_mul, hU1]
  have hW2 : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hV1]
  have hS : (Matrix.of fun i j => ‖(Uᴴ * V) i j‖ ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => by simp only [Matrix.of_apply]; positivity, fun i => ?_, fun j => ?_⟩
    · simpa only [Matrix.of_apply] using OMA.HW.row_sum _ hW1 i
    · simpa only [Matrix.of_apply] using OMA.HW.col_sum _ hW2 j
  obtain ⟨σ, hσ⟩ := OMA.HW.exists_perm_le _ hS (fun i j => ‖lams i - ν j‖ ^ 2)
  refine ⟨σ, hσ.trans (le_of_eq ?_)⟩
  rw [← OMA.HW.frob_inv U V _ hU2 hV2]
  have hU1' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Uᴴ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hV1' : ∀ X : Matrix (Fin n) (Fin n) ℂ, Vᴴ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV1, Matrix.one_mul]
  have e : Uᴴ * (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) * V
      = diagonal lams * (Uᴴ * V) - (Uᴴ * V) * diagonal ν := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hU1', hV1, Matrix.mul_one]
  rw [e]
  unfold frobeniusSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    mul_comm ((Uᴴ * V) i j) (ν j), ← sub_mul, norm_mul, mul_pow]
