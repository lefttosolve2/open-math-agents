import OMAStatements.S_mo_230455

namespace OMA.X_mo_230455

open Matrix

theorem frob_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    OMA.S_mo_230455.frobeniusSq A = (trace (Aᴴ * A)).re := by
  unfold OMA.S_mo_230455.frobeniusSq
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']
  norm_cast

theorem frob_unitary {n : ℕ} (U V M : Matrix (Fin n) (Fin n) ℂ)
    (hU : OMA.S_mo_230455.UnitaryMatrix U) (hV : OMA.S_mo_230455.UnitaryMatrix V) :
    OMA.S_mo_230455.frobeniusSq (Uᴴ * M * V) = OMA.S_mo_230455.frobeniusSq M := by
  rw [frob_eq, frob_eq]
  have h1 : (Uᴴ * M * V)ᴴ * (Uᴴ * M * V) = Vᴴ * (Mᴴ * M) * V := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Vᴴ * (Mᴴ * U) * (Uᴴ * M * V) = Vᴴ * Mᴴ * (U * Uᴴ) * M * V := by
          simp only [mul_assoc]
      _ = Vᴴ * (Mᴴ * M) * V := by rw [hU.2]; simp only [mul_one, mul_assoc]
  rw [h1, trace_mul_comm, ← mul_assoc, hV.2, one_mul]

theorem key {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) (lams ν : Fin n → ℂ)
    (hU : OMA.S_mo_230455.UnitaryMatrix U) (hV : OMA.S_mo_230455.UnitaryMatrix V) :
    Uᴴ * (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) * V =
      diagonal lams * (Uᴴ * V) - (Uᴴ * V) * diagonal ν := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · calc Uᴴ * (U * diagonal lams * Uᴴ) * V = (Uᴴ * U) * diagonal lams * (Uᴴ * V) := by
          simp only [mul_assoc]
      _ = _ := by rw [hU.1, one_mul]
  · calc Uᴴ * (V * diagonal ν * Vᴴ) * V = (Uᴴ * V) * diagonal ν * (Vᴴ * V) := by
          simp only [mul_assoc]
      _ = _ := by rw [hV.1, mul_one]

theorem frob_diag {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (lams ν : Fin n → ℂ) :
    OMA.S_mo_230455.frobeniusSq (diagonal lams * W - W * diagonal ν) =
      ∑ i, ∑ j, ‖lams i - ν j‖ ^ 2 * ‖W i j‖ ^ 2 := by
  unfold OMA.S_mo_230455.frobeniusSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal,
    show lams i * W i j - W i j * ν j = (lams i - ν j) * W i j by ring, norm_mul, mul_pow]

theorem row_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (h : A * Aᴴ = 1) (i : Fin n) :
    ∑ j, ‖A i j‖ ^ 2 = 1 := by
  have := congrFun (congrFun h i) i
  simp only [mul_apply, conjTranspose_apply, one_apply_eq] at this
  have h2 : ∀ j, A i j * star (A i j) = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [RCLike.star_def, Complex.mul_conj']
    norm_cast
  simp only [h2] at this
  exact_mod_cast this

theorem X_main :
    ∀ (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ) (lams ν : Fin n → ℂ),
      OMA.S_mo_230455.UnitaryMatrix U → OMA.S_mo_230455.UnitaryMatrix V →
      ∃ π : Equiv.Perm (Fin n),
        (∑ i, ‖lams i - ν (π i)‖^2) ≤
          OMA.S_mo_230455.frobeniusSq (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) := by
  intro n U V lams ν hU hV
  rw [← frob_unitary U V _ hU hV, key U V lams ν hU hV, frob_diag]
  set W := Uᴴ * V with hW
  have hWW : W * Wᴴ = 1 := by
    rw [hW, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp only [mul_assoc]
      _ = 1 := by rw [hV.2, mul_one, hU.1]
  have hWW' : Wᴴ * W = 1 := by
    rw [hW, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by simp only [mul_assoc]
      _ = 1 := by rw [hU.2, mul_one, hV.1]
  let Sm : Matrix (Fin n) (Fin n) ℝ := fun i j => ‖W i j‖ ^ 2
  have hS : Sm ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => by positivity, fun i => row_sum W hWW i, fun j => ?_⟩
    have := row_sum Wᴴ (by rw [conjTranspose_conjTranspose]; exact hWW') j
    simpa [conjTranspose_apply, norm_star] using this
  obtain ⟨w, hw0, hw1, hwS⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hS
  let c : Fin n → Fin n → ℝ := fun i j => ‖lams i - ν j‖ ^ 2
  let g : Equiv.Perm (Fin n) → ℝ := fun σ => ∑ i, c i (σ i)
  obtain ⟨π, -, hπ⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  refine ⟨π, ?_⟩
  have hP : ∀ σ : Equiv.Perm (Fin n), ∀ i j,
      σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
    intro σ i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hSe : ∀ i j, ‖W i j‖ ^ 2 = ∑ σ, w σ * (if σ i = j then 1 else 0) := by
    intro i j
    show Sm i j = _
    rw [← hwS, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.smul_apply, hP, smul_eq_mul]
  have hsum : ∑ i, ∑ j, c i j * ‖W i j‖ ^ 2 = ∑ σ, w σ * g σ := by
    simp only [hSe, Finset.mul_sum]
    have hi : ∀ i, ∑ j, ∑ σ, c i j * (w σ * if σ i = j then (1 : ℝ) else 0) =
        ∑ σ, w σ * c i (σ i) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    simp only [hi, g, Finset.mul_sum]
    rw [Finset.sum_comm]
  show g π ≤ ∑ i, ∑ j, c i j * ‖W i j‖ ^ 2
  rw [hsum]
  calc g π = ∑ σ, w σ * g π := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ σ, w σ * g σ :=
      Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hπ σ (Finset.mem_univ _)) (hw0 σ)

end OMA.X_mo_230455

theorem OMA.solution : type_of% @OMA.S_mo_230455.main := OMA.X_mo_230455.X_main
