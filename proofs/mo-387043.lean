import OMAStatements.S_mo_387043

open Matrix NormedSpace Filter
open scoped Matrix Matrix.Norms.L2Operator

private theorem expSpectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (t : ℝ) :
    exp (t • A) = hA.eigenvectorUnitary *
      diagonal (fun i => Real.exp (t * hA.eigenvalues i)) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  let U := hA.eigenvectorUnitary
  have hU : IsUnit (U : Matrix (Fin n) (Fin n) ℝ) := Unitary.isUnit_coe
  have hUi : (U : Matrix (Fin n) (Fin n) ℝ)⁻¹ = star (U : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    exact Unitary.coe_mul_star_self U
  have hdecomp : A =
      (U : Matrix (Fin n) (Fin n) ℝ) * diagonal hA.eigenvalues * star (U : Matrix _ _ ℝ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hA.spectral_theorem
  conv_lhs => rw [hdecomp]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul, ← hUi,
    exp_conj _ _ hU, exp_diagonal]
  simpa [U, Pi.exp_def, ← Real.exp_eq_exp_ℝ, Pi.smul_apply]

private theorem entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ‖M i j‖ ≤ ‖M‖ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ j
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j
  have hM := M.l2_opNorm_mulVec e
  rw [he, mul_one] at hM
  have he' : (e : Fin n → ℝ) = Pi.single j 1 := by
    simp [e, EuclideanSpace.basisFun_apply]
  let v := (EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ e)
  have hv : v i = M i j := by
    change (M *ᵥ (e : Fin n → ℝ)) i = M i j
    rw [he', mulVec_single_one]
    rfl
  rw [← hv]
  exact (PiLp.norm_apply_le v i).trans hM

theorem OMA.solution : type_of% @OMA.S_mo_387043.main := by
  intro n A B hA hB
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W : Matrix (Fin n) (Fin n) ℝ := star (U : Matrix _ _ ℝ) * (V : Matrix _ _ ℝ)
  let F (t : ℝ) := exp ((t / 2) • A) * exp ((t / 2) • B)
  let D (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i => Real.exp (t / 2 * hA.eigenvalues i)) *
      W * diagonal (fun j => Real.exp (t / 2 * hB.eigenvalues j))
  have hentry (t : ℝ) (i j : Fin n) :
      D t i j = W i j * Real.exp (t / 2 * (hA.eigenvalues i + hB.eigenvalues j)) := by
    simp [D, mul_diagonal, diagonal_mul, mul_add, Real.exp_add]
    ring
  have hnorm (t : ℝ) : ‖F t‖ = ‖D t‖ := by
    have hF : F t = (U : Matrix _ _ ℝ) * D t * (star V : Matrix _ _ ℝ) := by
      dsimp only [F, D, W]
      rw [expSpectral hA, expSpectral hB]
      simp [U, V, mul_assoc]
    rw [hF, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hsplit (t : ℝ) :
      ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ =
        ‖D t‖ * ‖D t‖ := by
    rw [← hnorm, ← CStarRing.norm_star_mul_self]
    congr 1
    have hs (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (a : ℝ) :
        star (exp (a • M)) = exp (a • M) := by
      change (exp (a • M))ᴴ = exp (a • M)
      rw [← exp_conjTranspose, conjTranspose_smul, star_trivial, hM.eq]
    dsimp only [F]
    rw [star_mul, hs A hA, hs B hB]
    have hdouble : exp (t • A) = exp ((t / 2) • A) * exp ((t / 2) • A) := by
      conv_lhs => rw [show t = t / 2 + t / 2 by ring, add_smul]
      exact exp_add_of_commute _ _ (Commute.refl _)
    rw [hdouble]
    simp [mul_assoc]
  change (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → _) ↔
    ∀ i j, W i j ≠ 0 → hA.eigenvalues i + hB.eigenvalues j ≤ 0
  constructor
  · rintro ⟨C, hC⟩ i j hWij
    by_contra! hp
    let a := hA.eigenvalues i + hB.eigenvalues j
    have ha : 0 < a := hp
    let E := max 1 C
    have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let t := max 0 (2 * (Real.log (E / ‖W i j‖ + 1) / a))
    have ht : 0 ≤ t := le_max_left _ _
    have hta : Real.log (E / ‖W i j‖ + 1) ≤ t / 2 * a := by
      have hh := le_max_right (0 : ℝ) (2 * (Real.log (E / ‖W i j‖ + 1) / a))
      exact (div_le_iff₀ ha).mp (by linarith : Real.log (E / ‖W i j‖ + 1) / a ≤ t / 2)
    have hw : 0 < ‖W i j‖ := norm_pos_iff.mpr hWij
    have hlt : E < ‖D t i j‖ := by
      rw [hentry, norm_mul]
      rw [show ‖Real.exp (t / 2 * (hA.eigenvalues i + hB.eigenvalues j))‖ =
        Real.exp (t / 2 * (hA.eigenvalues i + hB.eigenvalues j)) by
          exact Real.norm_of_nonneg (Real.exp_pos _).le]
      have hex := Real.exp_le_exp.mpr hta
      rw [Real.exp_log (by positivity)] at hex
      calc
        E < ‖W i j‖ * (E / ‖W i j‖ + 1) := by field_simp; nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hex hw.le
    have hlt' := hlt.trans_le (entry_le (D t) i j)
    have hb := hC t ht
    rw [hsplit] at hb
    have hEc : C ≤ E := le_max_right _ _
    have hE1 : 1 ≤ E := le_max_left _ _
    have hlarge : E * E < ‖D t‖ * ‖D t‖ :=
      mul_lt_mul hlt' hlt'.le hE (norm_nonneg _) 
    have hsmall : E ≤ E * E := by nlinarith
    linarith
  · intro h
    let R := ∑ i : Fin n, ∑ j : Fin n, ‖W i j‖
    have hr (i j : Fin n) : ‖W i j‖ ≤ R := by
      exact (Finset.single_le_sum (fun j _ => norm_nonneg (W i j)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (W i j))
          (Finset.mem_univ i))
    let S : Set (Matrix (Fin n) (Fin n) ℝ) := (Set.Icc (-R) R).matrix
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (isCompact_Icc.matrix : IsCompact S).isBounded
    refine ⟨(max 0 C) ^ 2, fun t ht => ?_⟩
    have hD : D t ∈ S := by
      intro i j
      have hh : ‖D t i j‖ ≤ ‖W i j‖ := by
        by_cases hw : W i j = 0
        · simp [hentry, hw]
        rw [hentry, norm_mul]
        rw [show ‖Real.exp (t / 2 * (hA.eigenvalues i + hB.eigenvalues j))‖ =
          Real.exp (t / 2 * (hA.eigenvalues i + hB.eigenvalues j)) by exact Real.norm_of_nonneg (Real.exp_pos _).le]
        nth_rewrite 2 [← mul_one ‖W i j‖]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (h i j hw)))
          (norm_nonneg _)
      exact abs_le.mp (hh.trans (hr i j))
    rw [hsplit, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hC _ hD).trans (le_max_right _ _)) 2
