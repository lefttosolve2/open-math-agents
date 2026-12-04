import OMAStatements.S_mo_230455

-- Problem: Weyl-type inequality for non-Hermitian matrices?
-- Upstream: formal-conjectures statements/mo-230455.lean:0 (declaration OMA.S_mo_230455.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Hoffman–Wielandt. With `W = Uᴴ V` (unitary), `U Λ Uᴴ - V N Vᴴ = U (Λ W - W N) Vᴴ`, and the
Frobenius norm is unitarily invariant (`‖A‖_F² = tr(Aᴴ A)`), so the right side equals
`Σᵢⱼ |λᵢ - νⱼ|² |Wᵢⱼ|²`. The matrix `(|Wᵢⱼ|²)` is doubly stochastic, hence (Birkhoff,
`exists_eq_sum_perm_of_mem_doublyStochastic`) a convex combination of permutation matrices, and
the linear form is at least its value `Σᵢ |λᵢ - ν_{π i}|²` at a minimizing permutation `π`.
-/

namespace OMA.MO230455
open Matrix OMA.S_mo_230455

lemma frob_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ((frobeniusSq A : ℝ) : ℂ) = (Aᴴ * A).trace := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']

lemma frob_unitary {n : ℕ} (P A Q : Matrix (Fin n) (Fin n) ℂ) (hP : Pᴴ * P = 1)
    (hQ : Q * Qᴴ = 1) : frobeniusSq (P * A * Q) = frobeniusSq A := by
  have h : (((frobeniusSq (P * A * Q)) : ℝ) : ℂ) = ((frobeniusSq A : ℝ) : ℂ) := by
    rw [frob_cast, frob_cast, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (Qᴴ * (Aᴴ * Pᴴ) * (P * A * Q)).trace = (Qᴴ * (Aᴴ * A * Q)).trace := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Pᴴ P, hP, Matrix.one_mul]
      _ = (Aᴴ * A * Q * Qᴴ).trace := by rw [Matrix.trace_mul_comm]
      _ = (Aᴴ * A).trace := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
  exact_mod_cast h

theorem solution_main' : type_of% @OMA.S_mo_230455.main := by
  intro n U V lams ν hU hV
  set W := Uᴴ * V with hW
  have hWW : W * Wᴴ = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, hV.2, Matrix.one_mul, hU.1]
  have hWW' : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hU.2, Matrix.one_mul, hV.1]
  have hdecomp : U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ =
      U * (diagonal lams * W - W * diagonal ν) * Vᴴ := by
    rw [hW, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [hV.2, Matrix.mul_one]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU.2, Matrix.one_mul]
  have hentry : ∀ i j, (diagonal lams * W - W * diagonal ν) i j = (lams i - ν j) * W i j := by
    intro i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hF : frobeniusSq (diagonal lams * W - W * diagonal ν) =
      ∑ i, ∑ j, ‖lams i - ν j‖^2 * ‖W i j‖^2 := by
    unfold frobeniusSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hentry, norm_mul, mul_pow]
  have hrow : ∀ i, ∑ j, ‖W i j‖^2 = 1 := by
    intro i
    have h := congrFun (congrFun hWW i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have h2 : ((∑ j, ‖W i j‖^2 : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.star_def, Complex.mul_conj']
    exact_mod_cast h2
  have hcol : ∀ j, ∑ i, ‖W i j‖^2 = 1 := by
    intro j
    have h := congrFun (congrFun hWW' j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have h2 : ((∑ i, ‖W i j‖^2 : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.star_def, Complex.conj_mul']
    exact_mod_cast h2
  set S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ‖W i j‖^2 with hS
  have hSds : S ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [hS, Matrix.of_apply]; positivity
    · simpa [hS] using hrow i
    · simpa [hS] using hcol j
  obtain ⟨w, hw0, hw1, hwS⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hSds
  have hperm : ∀ (σ : Equiv.Perm (Fin n)) i j,
      (σ.permMatrix ℝ) i j = if σ i = j then 1 else 0 := by
    intro σ i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hSij : ∀ i j, ‖W i j‖^2 = ∑ σ : Equiv.Perm (Fin n), w σ * (if σ i = j then 1 else 0) := by
    intro i j
    have h := congrFun (congrFun hwS i) j
    rw [Matrix.sum_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul, hperm, hS, Matrix.of_apply] at h
    exact h.symm
  have h1 : ∀ i (σ : Equiv.Perm (Fin n)),
      ∑ j, ‖lams i - ν j‖^2 * (w σ * (if σ i = j then 1 else 0)) =
        w σ * ‖lams i - ν (σ i)‖^2 := by
    intro i σ
    rw [Finset.sum_eq_single (σ i)]
    · simp; ring
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hL : ∑ i, ∑ j, ‖lams i - ν j‖^2 * ‖W i j‖^2 =
      ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, ‖lams i - ν (σ i)‖^2 := by
    calc ∑ i, ∑ j, ‖lams i - ν j‖^2 * ‖W i j‖^2
        = ∑ i, ∑ σ : Equiv.Perm (Fin n), ∑ j,
            ‖lams i - ν j‖^2 * (w σ * (if σ i = j then 1 else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [hSij, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ i, ∑ σ : Equiv.Perm (Fin n), w σ * ‖lams i - ν (σ i)‖^2 := by simp_rw [h1]
      _ = ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, ‖lams i - ν (σ i)‖^2 := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
  obtain ⟨σ0, -, hσ0⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) => ∑ i, ‖lams i - ν (σ i)‖^2) Finset.univ_nonempty
  refine ⟨σ0, ?_⟩
  rw [hdecomp, frob_unitary U _ Vᴴ hU.1 (by rw [Matrix.conjTranspose_conjTranspose]; exact hV.1),
    hF, hL]
  calc ∑ i, ‖lams i - ν (σ0 i)‖^2
      = ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, ‖lams i - ν (σ0 i)‖^2 := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, ‖lams i - ν (σ i)‖^2 :=
        Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (hσ0 σ (Finset.mem_univ _)) (hw0 σ)

end OMA.MO230455

theorem OMA.solution : type_of% @OMA.S_mo_230455.main := OMA.MO230455.solution_main'
