import OMAStatements.S_mo_162130
import Mathlib

/-!
Solution of MO 162130 (yes, in every dimension). Let `P`, `Q` be the Gram matrices of the two bases
(positive definite). There is a positive definite `S` with `S Q S = P`: take
`S = Q^{-1/2} (Q^{1/2} P Q^{1/2})^{1/2} Q^{-1/2}`. Diagonalize `S = V diag(σ) Vᵀ` with `V` orthogonal and
`σ > 0`, and let `O = Vᵀ` (with its first row negated if `det V = -1`). Then
`O P Oᵀ = diag(σ) (O Q Oᵀ) diag(σ)`, so the rotated families satisfy `⟪aᵢ, aⱼ⟫ = σᵢ σⱼ ⟪bᵢ, bⱼ⟫` and
`‖aᵢ‖ = σᵢ ‖bᵢ‖`, hence all the angles agree.
-/

namespace OMA.H_mo162130
open Matrix

open Matrix

variable {n : ℕ}

/-- Spectral decomposition of a real positive definite matrix with an orthogonal matrix. -/
lemma diag_of_posDef {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ), Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ (∀ i, 0 < σ i) ∧
      S = V * diagonal σ * Vᵀ := by
  refine ⟨(hS.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), hS.1.eigenvalues, ?_, ?_,
    hS.eigenvalues_pos, ?_⟩
  · have := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have h := hS.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    conv_lhs => rw [h]
    simp [Matrix.star_eq_conjTranspose]

lemma sqrt_of_posDef {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    ∃ Y : Matrix (Fin n) (Fin n) ℝ, Y.PosDef ∧ Y * Y = X := by
  obtain ⟨V, σ, h1, h2, hσ, hX'⟩ := diag_of_posDef hX
  refine ⟨V * diagonal (fun i => Real.sqrt (σ i)) * Vᵀ, ?_, ?_⟩
  · have hd : (diagonal (fun i => Real.sqrt (σ i))).PosDef :=
      PosDef.diagonal (fun i => Real.sqrt_pos.mpr (hσ i))
    have hinj : Function.Injective (V.vecMul) := by
      intro x y hxy
      have := congrArg (fun z => z ᵥ* Vᵀ) hxy
      simpa [Matrix.vecMul_vecMul, h2] using this
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same hinj
  · rw [hX']
    have : diagonal (fun i => Real.sqrt (σ i)) * diagonal (fun i => Real.sqrt (σ i)) = diagonal σ := by
      rw [diagonal_mul_diagonal]; congr 1; funext i; exact Real.mul_self_sqrt (hσ i).le
    calc V * diagonal (fun i => Real.sqrt (σ i)) * Vᵀ * (V * diagonal (fun i => Real.sqrt (σ i)) * Vᵀ)
        = V * (diagonal (fun i => Real.sqrt (σ i)) * (Vᵀ * V) * diagonal (fun i => Real.sqrt (σ i))) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * diagonal σ * Vᵀ := by rw [h1, Matrix.mul_one, this]


lemma symm_of_posDef {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) : Xᵀ = X := by
  have := hX.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma geom_mean {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef ∧ S * Q * S = P := by
  obtain ⟨R, hR, hRR⟩ := sqrt_of_posDef hQ
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRt : Rᵀ = R := symm_of_posDef hR
  have hinjR : Function.Injective R.mulVec := by
    intro x y hxy
    have := congrArg (fun z => R⁻¹ *ᵥ z) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hRu] using this
  have hX : (R * P * R).PosDef := by
    have := hP.conjTranspose_mul_mul_same hinjR
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] at this
  obtain ⟨Y, hY, hYY⟩ := sqrt_of_posDef hX
  have hRi : R⁻¹.PosDef := hR.inv
  have hRit : (R⁻¹)ᵀ = R⁻¹ := symm_of_posDef hRi
  have hinjRi : Function.Injective (R⁻¹).mulVec := by
    intro x y hxy
    have := congrArg (fun z => R *ᵥ z) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRu] using this
  refine ⟨R⁻¹ * Y * R⁻¹, ?_, ?_⟩
  · have := hY.conjTranspose_mul_mul_same hinjRi
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hRit] at this
  · have e1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hRu
    have e2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRu
    calc R⁻¹ * Y * R⁻¹ * Q * (R⁻¹ * Y * R⁻¹)
        = R⁻¹ * Y * (R⁻¹ * R) * (R * R⁻¹) * Y * R⁻¹ := by
          rw [← hRR]; simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (Y * Y) * R⁻¹ := by rw [e1, e2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (R⁻¹ * R) * P * (R * R⁻¹) := by rw [hYY]; simp only [Matrix.mul_assoc]
      _ = P := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]

lemma rotate {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ σ : Fin n → ℝ, (∀ i, 0 < σ i) ∧
      O * P * Oᵀ = diagonal σ * (O * Q * Oᵀ) * diagonal σ := by
  obtain ⟨S, hS, hSQS⟩ := geom_mean hP hQ
  obtain ⟨V, σ, h1, h2, hσ, hSV⟩ := diag_of_posDef hS
  have key : ∀ E : Matrix (Fin n) (Fin n) ℝ, E * Eᵀ = 1 → (∀ i j, i ≠ j → E i j = 0) →
      (E * Vᵀ) * P * (E * Vᵀ)ᵀ = diagonal σ * ((E * Vᵀ) * Q * (E * Vᵀ)ᵀ) * diagonal σ := by
    intro E hE hdiag
    have hEd : E = diagonal (fun i => E i i) := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [diagonal, h, hdiag i j h]
    have hcomm : E * diagonal σ = diagonal σ * E := by
      rw [hEd, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
    have hcommT : diagonal σ * Eᵀ = Eᵀ * diagonal σ := by
      have := congrArg Matrix.transpose hcomm
      simpa [Matrix.transpose_mul, diagonal_transpose] using this
    rw [← hSQS, hSV]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc E * Vᵀ * (V * diagonal σ * Vᵀ * Q * (V * diagonal σ * Vᵀ)) * (V * Eᵀ)
        = (E * diagonal σ) * (Vᵀ * Q * V) * (diagonal σ * Eᵀ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Vᵀ V, h1, Matrix.one_mul, ← Matrix.mul_assoc Vᵀ V, h1,
            Matrix.one_mul]
      _ = diagonal σ * (E * (Vᵀ * Q * V) * Eᵀ) * diagonal σ := by
          rw [hcomm, hcommT]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hdet : Vᵀ.det = 1 ∨ Vᵀ.det = -1 := by
    have : Vᵀ.det * Vᵀ.det = 1 := by
      rw [show Vᵀ.det * Vᵀ.det = Vᵀ.det * V.det by rw [Matrix.det_transpose V], ← Matrix.det_mul, h1,
        Matrix.det_one]
    rcases mul_self_eq_one_iff.mp this with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hdet with hd | hd
  · refine ⟨1 * Vᵀ, ?_, σ, hσ, key 1 (by simp) (fun i j h => by simp [Matrix.one_apply_ne h])⟩
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, by simpa using hd⟩
    simpa [Matrix.transpose_transpose] using h1
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hd; norm_num at hd
      · exact h
    let E : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => if i = ⟨0, hn⟩ then -1 else 1)
    have hEE : E * Eᵀ = 1 := by
      simp only [E, diagonal_transpose, diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]; congr 1; funext i; split_ifs <;> norm_num
    refine ⟨E * Vᵀ, ?_, σ, hσ, key E hEE (fun i j h => by simp [E, diagonal, h])⟩
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vᵀ V, h1, Matrix.one_mul, hEE]
    · rw [Matrix.det_mul, hd]
      simp only [E, Matrix.det_diagonal]
      rw [Finset.prod_eq_single ⟨0, hn⟩ (fun b _ hb => by simp [hb]) (by simp)]
      simp


open InnerProductGeometry in
lemma inner_rot (O : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    inner ℝ (∑ k, O i k • a k) (∑ k, O j k • a k) = (O * Matrix.gram ℝ a * Oᵀ) i j := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply,
    Matrix.gram_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [real_inner_comm]; ring

open InnerProductGeometry in
theorem main_proof : ∀ (n : ℕ) (a' b' : Fin n → EuclideanSpace ℝ (Fin n)),
    LinearIndependent ℝ a' → LinearIndependent ℝ b' →
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ i j : Fin n,
      angle (∑ k, O i k • a' k) (∑ k, O j k • a' k) =
        angle (∑ k, O i k • b' k) (∑ k, O j k • b' k) := by
  intro n a b ha hb
  obtain ⟨O, hO, σ, hσ, hM⟩ := rotate (Matrix.posDef_gram_of_linearIndependent ha)
    (Matrix.posDef_gram_of_linearIndependent hb)
  refine ⟨O, hO, fun i j => ?_⟩
  set x : Fin n → EuclideanSpace ℝ (Fin n) := fun i => ∑ k, O i k • a k with hx
  set y : Fin n → EuclideanSpace ℝ (Fin n) := fun i => ∑ k, O i k • b k with hy
  have hin : ∀ i j, inner ℝ (x i) (x j) = σ i * σ j * inner ℝ (y i) (y j) := by
    intro i j
    simp only [hx, hy, inner_rot, hM, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hnorm : ∀ i, ‖x i‖ = σ i * ‖y i‖ := by
    intro i
    have h2 : ‖x i‖ ^ 2 = (σ i * ‖y i‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hin, mul_pow, ← real_inner_self_eq_norm_sq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hσ i).le (norm_nonneg _))).mp h2
  show angle (x i) (x j) = angle (y i) (y j)
  unfold angle
  congr 1
  rw [hin, hnorm, hnorm]
  have hne : σ i * σ j ≠ 0 := mul_ne_zero (hσ i).ne' (hσ j).ne'
  rw [show σ i * ‖y i‖ * (σ j * ‖y j‖) = σ i * σ j * (‖y i‖ * ‖y j‖) by ring,
    mul_div_mul_left _ _ hne]

end OMA.H_mo162130

theorem OMA.solution : type_of% @OMA.S_mo_162130.main := OMA.H_mo162130.main_proof
