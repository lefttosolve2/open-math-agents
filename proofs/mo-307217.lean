import OMAStatements.S_mo_307217

namespace OMA_mo_307217_proof

open OMA.S_mo_307217

private def x0 : Fin 4 → ℝ := -Pi.single 0 1
private def y0 : Fin 4 → ℝ := -Pi.single 2 1

/-- Map a 2×2 complex matrix to a 4×4 real matrix in `S x0 y0`. -/
private def phi (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![(M 0 0).re, -(M 0 0).im, (M 0 1).re, -(M 0 1).im],
    ![(M 0 0).im,  (M 0 0).re, (M 0 1).im,  (M 0 1).re],
    ![(M 1 0).re, -(M 1 0).im, (M 1 1).re, -(M 1 1).im],
    ![(M 1 0).im,  (M 1 0).re, (M 1 1).im,  (M 1 1).re]
  ]

/-- Inverse map extracting the 2×2 complex matrix from a 4×4 real matrix. -/
private def psi (B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![
    ![⟨B 0 0, B 1 0⟩, ⟨B 0 2, B 1 2⟩],
    ![⟨B 2 0, B 3 0⟩, ⟨B 2 2, B 3 2⟩]
  ]

private lemma phi_continuous : Continuous phi := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [phi] <;> fun_prop

private lemma phi_mem_S (M : Matrix (Fin 2) (Fin 2) ℂ) : phi M ∈ S x0 y0 := by
  constructor <;>
  · ext i
    fin_cases i <;>
      simp [A, x0, y0, phi, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
        Matrix.mul_apply, Pi.single_apply, Fin.isValue]

private lemma phi_psi_eq {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : B ∈ S x0 y0) :
    phi (psi B) = B := by
  obtain ⟨h0, h2⟩ := hB
  have e00 := congr_fun h0 0
  have e01 := congr_fun h0 1
  have e02 := congr_fun h0 2
  have e03 := congr_fun h0 3
  have e20 := congr_fun h2 0
  have e21 := congr_fun h2 1
  have e22 := congr_fun h2 2
  have e23 := congr_fun h2 3
  simp [A, x0, y0, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.mul_apply, Pi.single_apply, Fin.isValue] at e00 e01 e02 e03 e20 e21 e22 e23
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phi, psi, Fin.isValue] <;> linarith

private lemma det_phi (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (phi M).det = Complex.normSq M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_two]
  simp [Matrix.det_fin_three, phi, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Fin.isValue, Fin.succAbove]
  ring

private lemma det_phi_ne_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (phi M).det ≠ 0 ↔ M.det ≠ 0 := by
  rw [det_phi, ne_eq, Complex.normSq_eq_zero]

private lemma joinedIn_nonzero_complex (z : ℂ) (hz : z ≠ 0) :
    JoinedIn {w : ℂ | w ≠ 0} z 1 := by
  let f : ℝ → ℂ := fun t =>
    (((1 - t) * ‖z‖ + t : ℝ) : ℂ) * Complex.exp (((1 - t) * Complex.arg z : ℝ) * Complex.I)
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 = z := by
    simp [f, Complex.norm_mul_exp_arg_mul_I]
  have hf1 : f 1 = 1 := by
    simp [f]
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    rw [Complex.ofReal_ne_zero]
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h1 : 0 ≤ t := ht.1
    have h2 : t ≤ 1 := ht.2
    by_cases ht1 : t = 1
    · subst ht1; norm_num
    · have hpos : 0 < (1 - t) * ‖z‖ := mul_pos (by linarith [lt_of_le_of_ne h2 ht1]) hnorm
      linarith
  exact ⟨{
    toFun := fun t => f t.1
    continuous_toFun := hf_cont.comp continuous_subtype_val
    source' := hf0
    target' := hf1
  }, fun t => hf_ne t.1 t.2⟩

private lemma joinedIn_gl2_mul_right_shear (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0)
    (c : ℂ) :
    JoinedIn {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} M (M * !![1, 0; c, 1]) := by
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => M * !![1, 0; (t : ℂ) * c, 1]
  have hcont : Continuous γ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  refine ⟨{
    toFun := fun t => γ t.1
    continuous_toFun := hcont.comp continuous_subtype_val
    source' := by ext i j; fin_cases i <;> fin_cases j <;> simp [γ, Matrix.mul_apply, Fin.sum_univ_two]
    target' := by ext i j; fin_cases i <;> fin_cases j <;> simp [γ, Matrix.mul_apply, Fin.sum_univ_two]
  }, fun t => ?_⟩
  change (M * !![1, 0; (t.1 : ℂ) * c, 1]).det ≠ 0
  have hsh : (!![1, 0; (t.1 : ℂ) * c, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Matrix.det_fin_two]; simp
  rw [Matrix.det_mul, hsh, mul_one]
  exact hM

private lemma joinedIn_gl2_mul_upper_shear (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0)
    (c : ℂ) :
    JoinedIn {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} M (M * !![1, c; 0, 1]) := by
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => M * !![1, (t : ℂ) * c; 0, 1]
  have hcont : Continuous γ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  refine ⟨{
    toFun := fun t => γ t.1
    continuous_toFun := hcont.comp continuous_subtype_val
    source' := by ext i j; fin_cases i <;> fin_cases j <;> simp [γ, Matrix.mul_apply, Fin.sum_univ_two]
    target' := by ext i j; fin_cases i <;> fin_cases j <;> simp [γ, Matrix.mul_apply, Fin.sum_univ_two]
  }, fun t => ?_⟩
  change (M * !![1, (t.1 : ℂ) * c; 0, 1]).det ≠ 0
  have hsh : (!![1, (t.1 : ℂ) * c; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Matrix.det_fin_two]; simp
  rw [Matrix.det_mul, hsh, mul_one]
  exact hM

private lemma joinedIn_gl2_mul_left_shear (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0)
    (c : ℂ) :
    JoinedIn {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} M (!![1, 0; c, 1] * M) := by
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => !![1, 0; (t : ℂ) * c, 1] * M
  have hcont : Continuous γ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> fun_prop
  refine ⟨{
    toFun := fun t => γ t.1
    continuous_toFun := hcont.comp continuous_subtype_val
    source' := by ext i j; fin_cases i <;> fin_cases j <;> simp [γ, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    target' := by ext i j; fin_cases i <;> fin_cases j <;> simp [γ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  }, fun t => ?_⟩
  change (!![1, 0; (t.1 : ℂ) * c, 1] * M).det ≠ 0
  have hsh : (!![1, 0; (t.1 : ℂ) * c, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Matrix.det_fin_two]; simp
  rw [Matrix.det_mul, hsh, one_mul]
  exact hM

private lemma joinedIn_gl2_of_a_ne_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0)
    (ha : M 0 0 ≠ 0) :
    JoinedIn {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} M 1 := by
  let M1 := M * !![1, -(M 0 1 / M 0 0); 0, 1]
  have h1 : JoinedIn {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} M M1 :=
    joinedIn_gl2_mul_upper_shear M hM _
  have hM1_det : M1.det ≠ 0 := by
    have hsh : (!![1, -(M 0 1 / M 0 0); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [Matrix.det_fin_two]; simp
    rw [Matrix.det_mul, hsh, mul_one]; exact hM
  let M2 := !![1, 0; -(M1 1 0 / M 0 0), 1] * M1
  have h2 : JoinedIn {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} M1 M2 :=
    joinedIn_gl2_mul_left_shear M1 hM1_det _
  have hM2_eq : M2 = !![M 0 0, 0; 0, M2 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M2, M1, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue] <;>
      field_simp [ha] <;> ring
  have hM2_det : M2.det ≠ 0 := by
    have hsh : (!![1, 0; -(M1 1 0 / M 0 0), 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [Matrix.det_fin_two]; simp
    rw [Matrix.det_mul, hsh, one_mul]; exact hM1_det
  have hd : M2 1 1 ≠ 0 := by
    rw [hM2_eq, Matrix.det_fin_two] at hM2_det
    intro h0
    simp [h0] at hM2_det
  obtain ⟨pa, hpa⟩ := joinedIn_nonzero_complex (M 0 0) ha
  obtain ⟨pd, hpd⟩ := joinedIn_nonzero_complex (M2 1 1) hd
  have h3 : JoinedIn {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} M2 1 := by
    refine ⟨{
      toFun := fun t => !![pa t, 0; 0, pd t]
      continuous_toFun := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        fin_cases i <;> fin_cases j <;> simp <;> fun_prop
      source' := by rw [pa.source, pd.source]; exact hM2_eq.symm
      target' := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pa.target, pd.target]
    }, fun t => ?_⟩
    change (!![pa t, 0; 0, pd t]).det ≠ 0
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, sub_zero, ne_eq, mul_eq_zero, not_or]
    exact ⟨hpa t, hpd t⟩
  exact (h1.trans h2).trans h3

private lemma isPathConnected_gl2 :
    IsPathConnected {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} := by
  refine ⟨1, by simp, fun M hM => ?_⟩
  change M.det ≠ 0 at hM
  by_cases ha : M 0 0 ≠ 0
  · exact (joinedIn_gl2_of_a_ne_zero M hM ha).symm
  · have ha0 : M 0 0 = 0 := not_not.mp ha
    let M' := M * !![1, 0; 1, 1]
    have h1 : JoinedIn {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} M M' :=
      joinedIn_gl2_mul_right_shear M hM 1
    have hM'_det : M'.det ≠ 0 := by
      have hsh : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
        rw [Matrix.det_fin_two]; simp
      rw [Matrix.det_mul, hsh, mul_one]; exact hM
    have ha' : M' 0 0 ≠ 0 := by
      have hb : M 0 1 ≠ 0 := by
        rw [Matrix.det_fin_two] at hM
        intro hb0
        simp [ha0, hb0] at hM
      simpa [M', Matrix.mul_apply, Fin.sum_univ_two, ha0] using hb
    exact (h1.trans (joinedIn_gl2_of_a_ne_zero M' hM'_det ha')).symm

private lemma isConnected_target :
    IsConnected (S x0 y0 ∩ {B : Matrix (Fin 4) (Fin 4) ℝ | B.det ≠ 0}) := by
  have himg : phi '' {N : Matrix (Fin 2) (Fin 2) ℂ | N.det ≠ 0} =
      S x0 y0 ∩ {B : Matrix (Fin 4) (Fin 4) ℝ | B.det ≠ 0} := by
    ext B
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact ⟨phi_mem_S M, (det_phi_ne_zero M).mpr hM⟩
    · rintro ⟨hS, hdet⟩
      refine ⟨psi B, ?_, phi_psi_eq hS⟩
      change (psi B).det ≠ 0
      rwa [← det_phi_ne_zero, phi_psi_eq hS]
  rw [← himg]
  exact isPathConnected_gl2.isConnected.image phi phi_continuous.continuousOn

end OMA_mo_307217_proof

theorem OMA.solution : type_of% @OMA.S_mo_307217.main := by
  refine ⟨OMA_mo_307217_proof.x0, OMA_mo_307217_proof.y0, Or.inl ?_⟩
  have hconn := OMA_mo_307217_proof.isConnected_target
  haveI : ConnectedSpace ↥(OMA.S_mo_307217.S OMA_mo_307217_proof.x0 OMA_mo_307217_proof.y0 ∩
      {B : Matrix (Fin 4) (Fin 4) ℝ | B.det ≠ 0}) :=
    isConnected_iff_connectedSpace.mp hconn
  exact Nat.card_unique
