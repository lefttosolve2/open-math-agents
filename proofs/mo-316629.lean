import OMAStatements.S_mo_316629
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open OMA.S_mo_316629 Matrix

section Helpers

private lemma posDef_spectrum_pos {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    ∀ x ∈ spectrum ℝ X, 0 < x := by
  intro x hx
  rw [hX.1.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  exact hX.eigenvalues_pos i

private lemma contOn_log_spectrum {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    ContinuousOn Real.log (spectrum ℝ X) :=
  Real.continuousOn_log.mono fun x hx => (posDef_spectrum_pos hX x hx).ne'

private lemma contOn_invSqrt_spectrum {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    ContinuousOn (fun t : ℝ => (Real.sqrt t)⁻¹) (spectrum ℝ X) :=
  Real.continuous_sqrt.continuousOn.inv₀ fun x hx =>
    Real.sqrt_ne_zero'.mpr (posDef_spectrum_pos hX x hx)

private lemma matrix_mul_eq_one_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A * B = 1) :
    B * A = 1 := by
  have hdet : IsUnit A.det := by
    have h1 : A.det * B.det = 1 := by
      have := congrArg Matrix.det h
      simpa [Matrix.det_mul, Matrix.det_one] using this
    exact isUnit_iff_exists_inv.mpr ⟨B.det, h1⟩
  have hB : B = A⁻¹ := (Matrix.inv_eq_right_inv h).symm
  rw [hB]
  exact Matrix.nonsing_inv_mul A hdet

private lemma frobNorm_conj_orth {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q * Qᵀ = 1) :
    frobNorm (Q * A * Qᵀ) = frobNorm A := by
  have hQtQ : Qᵀ * Q = 1 := matrix_mul_eq_one_comm hQ
  unfold frobNorm
  congr 1
  calc
    ((Q * A * Qᵀ)ᵀ * (Q * A * Qᵀ)).trace
        = (Q * Aᵀ * (Qᵀ * Q) * A * Qᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (Q * (Aᵀ * A) * Qᵀ).trace := by
          rw [hQtQ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (Qᵀ * Q * (Aᵀ * A)).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by
          rw [hQtQ, Matrix.one_mul]

private lemma isHermitian_conj_orth {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : (Q * A * Qᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hAt : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  rw [hAt]

private lemma cfc_conj_orth {n : ℕ} (f : ℝ → ℝ) {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hQ : Q * Qᵀ = 1) (hf : ContinuousOn f (spectrum ℝ A)) :
    cfc f (Q * A * Qᵀ) = Q * cfc f A * Qᵀ := by
  have hQtQ : Qᵀ * Q = 1 := matrix_mul_eq_one_comm hQ
  let u : unitary (Matrix (Fin n) (Fin n) ℝ) :=
    ⟨Q, by
      rw [Unitary.mem_iff]
      exact ⟨by simpa [Matrix.star_eq_conjTranspose] using hQtQ,
             by simpa [Matrix.star_eq_conjTranspose] using hQ⟩⟩
  let φ : Matrix (Fin n) (Fin n) ℝ →⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) u).toStarAlgHom
  have hφ : ∀ M, φ M = Q * M * Qᵀ := fun M => by
    change Q * M * star Q = Q * M * Qᵀ
    simp [Matrix.star_eq_conjTranspose]
  have hcont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  have hφA : IsSelfAdjoint (φ A) := by
    rw [hφ]
    exact (isHermitian_conj_orth hA).isSelfAdjoint
  have hmap := φ.map_cfc f A hf hcont hA.isSelfAdjoint hφA
  simpa [hφ] using hmap.symm

private lemma isHermitian_cfc {n : ℕ} (f : ℝ → ℝ) {A : Matrix (Fin n) (Fin n) ℝ} :
    (cfc f A).IsHermitian :=
  cfc_predicate f A

private lemma cfc_exp_spdLog {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    cfc Real.exp (spdLog X) = X := by
  unfold spdLog
  rw [← cfc_comp Real.exp Real.log X (hg := Real.continuous_exp.continuousOn)
    (hf := contOn_log_spectrum hX) (ha := hX.1.isSelfAdjoint)]
  calc
    cfc (Real.exp ∘ Real.log) X = cfc id X := by
      refine cfc_congr fun x hx => ?_
      exact Real.exp_log (posDef_spectrum_pos hX x hx)
    _ = X := cfc_id ℝ X (ha := hX.1.isSelfAdjoint)

private lemma spdLog_cfc_exp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    spdLog (cfc Real.exp A) = A := by
  unfold spdLog
  have hlog_cont : ContinuousOn Real.log (Real.exp '' spectrum ℝ A) :=
    Real.continuousOn_log.mono (by rintro _ ⟨x, _, rfl⟩; exact (Real.exp_pos x).ne')
  rw [← cfc_comp Real.log Real.exp A (hg := hlog_cont)
    (hf := Real.continuous_exp.continuousOn) (ha := hA.isSelfAdjoint)]
  calc
    cfc (Real.log ∘ Real.exp) A = cfc id A := by
      refine cfc_congr fun x _ => Real.log_exp x
    _ = A := cfc_id ℝ A (ha := hA.isSelfAdjoint)

private lemma spdInvSqrt_eq_cfc_exp {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) :
    spdInvSqrt Y = cfc Real.exp ((-(1 / 2 : ℝ)) • spdLog Y) := by
  have hlog_cont : ContinuousOn Real.log (spectrum ℝ Y) := contOn_log_spectrum hY
  have hsmul_cont : ContinuousOn (fun t => -(1 / 2 : ℝ) * Real.log t) (spectrum ℝ Y) :=
    continuousOn_const.mul hlog_cont
  have hsmul : (-(1 / 2 : ℝ)) • spdLog Y = cfc (fun t => -(1 / 2 : ℝ) * Real.log t) Y := by
    unfold spdLog
    rw [← cfc_const_mul (-(1 / 2 : ℝ)) Real.log Y (hf := hlog_cont)]
  rw [hsmul, ← cfc_comp Real.exp (fun t => -(1 / 2 : ℝ) * Real.log t) Y
    (hg := Real.continuous_exp.continuousOn) (hf := hsmul_cont) (ha := hY.1.isSelfAdjoint)]
  unfold spdInvSqrt
  refine cfc_congr fun x hx => ?_
  have hxpos : 0 < x := posDef_spectrum_pos hY x hx
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hxpos.le, Real.rpow_def_of_pos hxpos]
  ring_nf

private lemma cfc_exp_eq_matrix_exp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = NormedSpace.exp A := by
  rw [hA.cfc_eq Real.exp]
  unfold Matrix.IsHermitian.cfc
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul, hU_mul'⟩, rfl⟩
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU_mul
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * U⁻¹ := by
    rw [hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  conv_rhs => rw [hspec]
  rw [Matrix.exp_conj U (Matrix.diagonal hA.eigenvalues) hU_unit, Matrix.exp_diagonal, hU_inv]
  change U * Matrix.diagonal (RCLike.ofReal ∘ Real.exp ∘ hA.eigenvalues) * star U =
    U * Matrix.diagonal (NormedSpace.exp hA.eigenvalues) * star U
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ, Pi.exp_def]

private lemma posDef_congruence {n : ℕ} {X L : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hL : IsUnit L.det) : (L * X * Lᵀ).PosDef := by
  have hLt_unit : IsUnit Lᵀ :=
    (Matrix.isUnit_iff_isUnit_det Lᵀ).mpr (by simpa [Matrix.det_transpose] using hL)
  have hLt_inj : Function.Injective Lᵀ.mulVec :=
    Matrix.mulVec_injective_of_isUnit hLt_unit
  have hH : (L * X * Lᵀ).IsHermitian := isHermitian_conj_orth hX.1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  have hLx : Lᵀ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    apply hLt_inj
    simpa [Matrix.mulVec_zero] using h0
  have hpos := hX.dotProduct_mulVec_pos hLx
  have heq : star x ⬝ᵥ (L * X * Lᵀ) *ᵥ x = star (Lᵀ *ᵥ x) ⬝ᵥ X *ᵥ (Lᵀ *ᵥ x) := by
    simp only [star_trivial]
    calc
      x ⬝ᵥ (L * X * Lᵀ) *ᵥ x = x ⬝ᵥ L *ᵥ (X *ᵥ (Lᵀ *ᵥ x)) := by
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (x ᵥ* L) ⬝ᵥ (X *ᵥ (Lᵀ *ᵥ x)) := by
        rw [Matrix.dotProduct_mulVec]
      _ = (Lᵀ *ᵥ x) ⬝ᵥ (X *ᵥ (Lᵀ *ᵥ x)) := by
        rw [← Matrix.mulVec_transpose]
  rw [heq]
  exact hpos

private lemma posDef_diagonal_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun x hx => ?_⟩
  have hex : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have := mul_self_nonneg (x i)
    nlinarith [hd i]
  · have hxsq : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
    nlinarith [hd i₀]

private lemma cfc_diagonal_fin2 (f : ℝ → ℝ) (a b : ℝ) (hab : a ≠ b) :
    cfc f (Matrix.diagonal ![a, b]) = Matrix.diagonal ![f a, f b] := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have hD : D.IsHermitian := by
    simp [D, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let m : ℝ := (f a - f b) / (a - b)
  let c : ℝ := f b - m * b
  have hspec : ∀ x ∈ spectrum ℝ D, x = a ∨ x = b := by
    intro x hx
    rw [spectrum.mem_iff] at hx
    by_contra h
    push Not at h
    apply hx
    have hmat : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) x - D =
        Matrix.diagonal ![x - a, x - b] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, Algebra.algebraMap_eq_smul_one]
    rw [hmat, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2))
  have hcongr : cfc f D = cfc (fun t : ℝ => c + m * t) D := by
    refine cfc_congr fun x hx => ?_
    rcases hspec x hx with rfl | rfl
    · dsimp only [c, m]; field_simp [sub_ne_zero.mpr hab]; ring
    · dsimp only [c, m]; ring
  rw [hcongr]
  have hadd : cfc (fun t : ℝ => c + m * t) D =
      cfc (fun _ : ℝ => c) D + cfc (fun t : ℝ => m * t) D :=
    cfc_add (a := D) (f := fun _ => c) (g := fun t => m * t)
      (hf := continuousOn_const) (hg := continuousOn_const.mul continuousOn_id)
  have hm : cfc (fun t : ℝ => m * t) D = m • D := by
    have h1 := cfc_const_mul m (id : ℝ → ℝ) D (hf := continuousOn_id)
    rw [cfc_id ℝ D (ha := hD.isSelfAdjoint)] at h1
    exact h1
  rw [hadd, cfc_const c D (ha := hD.isSelfAdjoint), hm, Algebra.algebraMap_eq_smul_one]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [D]; dsimp only [c, m]; field_simp [sub_ne_zero.mpr hab]; ring
  · simp [D]
  · simp [D]
  · simp [D]; dsimp only [c, m]; ring

end Helpers

section Part1

private lemma part1_commute {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.PosDef) (hY : Y.PosDef) (hcomm : Commute X Y) :
    dLE X Y = dR X Y := by
  have hlogX : (spdLog X).IsHermitian := isHermitian_cfc Real.log
  have hlogY : (spdLog Y).IsHermitian := isHermitian_cfc Real.log
  have hXt : star X = X := by
    simpa [Matrix.star_eq_conjTranspose] using hX.1.eq
  have hYt : star Y = Y := by
    simpa [Matrix.star_eq_conjTranspose] using hY.1.eq
  have hcomm_starX : Commute (star X) Y := by rwa [hXt]
  have hcomm_logX_Y : Commute (spdLog X) Y :=
    Commute.cfc hcomm hcomm_starX Real.log
  have hcomm_starY : Commute (star Y) (spdLog X) := by
    rw [hYt]; exact hcomm_logX_Y.symm
  have hcomm_log : Commute (spdLog X) (spdLog Y) :=
    (Commute.cfc hcomm_logX_Y.symm hcomm_starY Real.log).symm
  have hcomm_half : Commute ((-(1 / 2 : ℝ)) • spdLog Y) (spdLog X) :=
    (hcomm_log.symm).smul_left (-(1 / 2 : ℝ))
  have hX_exp : X = NormedSpace.exp (spdLog X) := by
    rw [← cfc_exp_eq_matrix_exp hlogX]
    exact (cfc_exp_spdLog hX).symm
  have hH_half : ((-(1 / 2 : ℝ)) • spdLog Y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hlogY.eq]
  have hY_invSqrt : spdInvSqrt Y = NormedSpace.exp ((-(1 / 2 : ℝ)) • spdLog Y) := by
    rw [← cfc_exp_eq_matrix_exp hH_half]
    exact spdInvSqrt_eq_cfc_exp hY
  have hprod : spdInvSqrt Y * X * spdInvSqrt Y = cfc Real.exp (spdLog X - spdLog Y) := by
    have hdiffH : (spdLog X - spdLog Y).IsHermitian := hlogX.sub hlogY
    calc
      spdInvSqrt Y * X * spdInvSqrt Y
          = NormedSpace.exp ((-(1 / 2 : ℝ)) • spdLog Y) * NormedSpace.exp (spdLog X) *
              NormedSpace.exp ((-(1 / 2 : ℝ)) • spdLog Y) := by
            conv_lhs => rw [hY_invSqrt, hX_exp]
      _ = NormedSpace.exp ((-(1 / 2 : ℝ)) • spdLog Y + spdLog X) *
              NormedSpace.exp ((-(1 / 2 : ℝ)) • spdLog Y) := by
            rw [← Matrix.exp_add_of_commute _ _ hcomm_half]
      _ = NormedSpace.exp ((-(1 / 2 : ℝ)) • spdLog Y + spdLog X + (-(1 / 2 : ℝ)) • spdLog Y) := by
            have hcomm2 : Commute ((-(1 / 2 : ℝ)) • spdLog Y + spdLog X) ((-(1 / 2 : ℝ)) • spdLog Y) :=
              (Commute.refl _).add_left hcomm_half.symm
            rw [← Matrix.exp_add_of_commute _ _ hcomm2]
      _ = NormedSpace.exp (spdLog X - spdLog Y) := by
            congr 1
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = cfc Real.exp (spdLog X - spdLog Y) :=
            (cfc_exp_eq_matrix_exp hdiffH).symm
  unfold dLE dR
  rw [hprod, spdLog_cfc_exp (hlogX.sub hlogY)]

end Part1

section Part2

private lemma part2_gl_invariance {n : ℕ} (X Y L : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.PosDef) (hY : Y.PosDef) (hL : IsUnit L.det) :
    dR (L * X * Lᵀ) (L * Y * Lᵀ) = dR X Y := by
  let X' := L * X * Lᵀ
  let Y' := L * Y * Lᵀ
  have hY' : Y'.PosDef := posDef_congruence hY hL
  let S := cfc Real.sqrt Y
  let T := spdInvSqrt Y
  let T' := spdInvSqrt Y'
  have hST : S * T = 1 := by
    dsimp only [S, T, spdInvSqrt]
    rw [← cfc_mul Real.sqrt (fun t => (Real.sqrt t)⁻¹) Y
      (hf := Real.continuous_sqrt.continuousOn) (hg := contOn_invSqrt_spectrum hY)]
    calc
      cfc (fun t => Real.sqrt t * (Real.sqrt t)⁻¹) Y = cfc (fun _ => (1 : ℝ)) Y := by
        refine cfc_congr fun x hx => ?_
        have hxpos : 0 < x := posDef_spectrum_pos hY x hx
        exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hxpos)
      _ = 1 := cfc_const_one ℝ Y (ha := hY.1.isSelfAdjoint)
  have hTS : T * S = 1 := matrix_mul_eq_one_comm hST
  have hSS : S * S = Y := by
    dsimp only [S]
    rw [← cfc_mul Real.sqrt Real.sqrt Y
      (hf := Real.continuous_sqrt.continuousOn) (hg := Real.continuous_sqrt.continuousOn)]
    calc
      cfc (fun t => Real.sqrt t * Real.sqrt t) Y = cfc id Y := by
        refine cfc_congr fun x hx => ?_
        exact Real.mul_self_sqrt (posDef_spectrum_pos hY x hx).le
      _ = Y := cfc_id ℝ Y (ha := hY.1.isSelfAdjoint)
  have hT'Y'T' : T' * Y' * T' = 1 := by
    dsimp only [T', spdInvSqrt]
    have hinv_cont : ContinuousOn (fun t => (Real.sqrt t)⁻¹) (spectrum ℝ Y') :=
      contOn_invSqrt_spectrum hY'
    have h1 : cfc (fun t => (Real.sqrt t)⁻¹) Y' * Y' =
        cfc (fun t => (Real.sqrt t)⁻¹ * t) Y' := by
      conv_lhs => rhs; rw [← cfc_id ℝ Y' (ha := hY'.1.isSelfAdjoint)]
      exact (cfc_mul (fun t => (Real.sqrt t)⁻¹) id Y' (hf := hinv_cont) (hg := continuousOn_id)).symm
    rw [h1, ← cfc_mul (fun t => (Real.sqrt t)⁻¹ * t) (fun t => (Real.sqrt t)⁻¹) Y'
      (hf := hinv_cont.mul continuousOn_id) (hg := hinv_cont)]
    calc
      cfc (fun t => (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹) Y' = cfc (fun _ => (1 : ℝ)) Y' := by
        refine cfc_congr fun x hx => ?_
        have hxpos : 0 < x := posDef_spectrum_pos hY' x hx
        have hsq : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hxpos
        calc
          (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹
              = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
                rw [Real.mul_self_sqrt hxpos.le]
          _ = 1 := by field_simp [hsq]
      _ = 1 := cfc_const_one ℝ Y' (ha := hY'.1.isSelfAdjoint)
  have hS_sym : Sᵀ = S := by
    have h : S.IsHermitian := isHermitian_cfc Real.sqrt
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hT'_sym : T'ᵀ = T' := by
    have h : T'.IsHermitian := isHermitian_cfc (fun t => (Real.sqrt t)⁻¹)
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hT_sym : Tᵀ = T := by
    have h : T.IsHermitian := isHermitian_cfc (fun t => (Real.sqrt t)⁻¹)
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hT_unit : IsUnit T.det := by
    have hdet : T.det * S.det = 1 := by
      have := congrArg Matrix.det hTS
      simpa [Matrix.det_mul, Matrix.det_one] using this
    exact isUnit_iff_exists_inv.mpr ⟨S.det, hdet⟩
  have hTXT : (T * X * T).PosDef := by
    simpa [hT_sym] using posDef_congruence hX hT_unit
  let Q := T' * L * S
  have hQ : Q * Qᵀ = 1 := by
    dsimp only [Q]
    calc
      (T' * L * S) * (T' * L * S)ᵀ
          = T' * L * (S * S) * Lᵀ * T' := by
            simp only [Matrix.transpose_mul, hS_sym, hT'_sym, Matrix.mul_assoc]
      _ = T' * Y' * T' := by
            rw [hSS]
            simp only [Y', Matrix.mul_assoc]
      _ = 1 := hT'Y'T'
  have hconj : T' * X' * T' = Q * (T * X * T) * Qᵀ := by
    dsimp only [Q, X']
    calc
      T' * (L * X * Lᵀ) * T'
          = T' * L * (1 * X * 1) * Lᵀ * T' := by
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = T' * L * ((S * T) * X * (T * S)) * Lᵀ * T' := by rw [hST, hTS]
      _ = (T' * L * S) * (T * X * T) * (T' * L * S)ᵀ := by
            simp only [Matrix.transpose_mul, hS_sym, hT'_sym, Matrix.mul_assoc]
  unfold dR
  change frobNorm (spdLog (T' * X' * T')) = frobNorm (spdLog (T * X * T))
  rw [hconj]
  unfold spdLog
  rw [cfc_conj_orth Real.log hTXT.1 hQ (contOn_log_spectrum hTXT)]
  exact frobNorm_conj_orth (cfc Real.log (T * X * T)) Q hQ

end Part2

section Part3

private lemma spdLog_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hM : M.PosDef) (ha : 0 < a) :
    spdLog (a • M) = Real.log a • (1 : Matrix (Fin n) (Fin n) ℝ) + spdLog M := by
  have hsmul : a • M = cfc (fun t => a * t) M := by
    have h1 := cfc_const_mul a (id : ℝ → ℝ) M (hf := continuousOn_id)
    rw [cfc_id ℝ M (ha := hM.1.isSelfAdjoint)] at h1
    exact h1.symm
  have hlog_img : ContinuousOn Real.log ((fun t => a * t) '' spectrum ℝ M) :=
    Real.continuousOn_log.mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact (mul_pos ha (posDef_spectrum_pos hM x hx)).ne')
  unfold spdLog
  rw [hsmul, ← cfc_comp Real.log (fun t => a * t) M
    (hg := hlog_img) (hf := continuousOn_const.mul continuousOn_id) (ha := hM.1.isSelfAdjoint)]
  calc
    cfc (Real.log ∘ fun t => a * t) M
        = cfc (fun t => Real.log a + Real.log t) M := by
          refine cfc_congr fun x hx => ?_
          exact Real.log_mul ha.ne' (posDef_spectrum_pos hM x hx).ne'
    _ = cfc (fun _ => Real.log a) M + cfc Real.log M := by
          exact cfc_add (a := M) (f := fun _ => Real.log a) (g := Real.log)
            (hf := continuousOn_const) (hg := contOn_log_spectrum hM)
    _ = Real.log a • (1 : Matrix (Fin n) (Fin n) ℝ) + cfc Real.log M := by
          rw [cfc_const (Real.log a) M (ha := hM.1.isSelfAdjoint), Algebra.algebraMap_eq_smul_one]

private lemma part3_sim_invariance {n : ℕ} (X Y Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hX : X.PosDef) (hY : Y.PosDef) (hQ : Q * Qᵀ = 1) (hc : 0 < c) :
    dLE ((c • Q) * X * (c • Q)ᵀ) ((c • Q) * Y * (c • Q)ᵀ) = dLE X Y := by
  have hQunit : IsUnit Q.det := by
    have hdet : Q.det * Q.det = 1 := by
      have := congrArg Matrix.det hQ
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
    exact isUnit_iff_exists_inv.mpr ⟨Q.det, hdet⟩
  have hQX : (Q * X * Qᵀ).PosDef := posDef_congruence hX hQunit
  have hQY : (Q * Y * Qᵀ).PosDef := posDef_congruence hY hQunit
  have hc2 : 0 < c * c := mul_pos hc hc
  have hXeq : (c • Q) * X * (c • Q)ᵀ = (c * c) • (Q * X * Qᵀ) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hYeq : (c • Q) * Y * (c • Q)ᵀ = (c * c) • (Q * Y * Qᵀ) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  unfold dLE
  rw [hXeq, hYeq, spdLog_smul hQX hc2, spdLog_smul hQY hc2]
  have hsub :
      (Real.log (c * c) • (1 : Matrix (Fin n) (Fin n) ℝ) + spdLog (Q * X * Qᵀ)) -
      (Real.log (c * c) • (1 : Matrix (Fin n) (Fin n) ℝ) + spdLog (Q * Y * Qᵀ)) =
      Q * (spdLog X - spdLog Y) * Qᵀ := by
    rw [add_sub_add_left_eq_sub]
    unfold spdLog
    rw [cfc_conj_orth Real.log hX.1 hQ (contOn_log_spectrum hX),
        cfc_conj_orth Real.log hY.1 hQ (contOn_log_spectrum hY)]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hsub]
  exact frobNorm_conj_orth (spdLog X - spdLog Y) Q hQ

end Part3

section Part4

private noncomputable def rot45 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / Real.sqrt 2, 1 / Real.sqrt 2; 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

private lemma rot45_orth : rot45 * rot45ᵀ = 1 := by
  have h2 : (Real.sqrt 2) * (Real.sqrt 2) = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot45, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)] <;>
    nlinarith [h2]

private lemma frobNorm_spdLog_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    frobNorm (spdLog M) = Real.sqrt (∑ i : Fin n, (Real.log (hM.1.eigenvalues i)) ^ 2) := by
  unfold spdLog
  rw [Matrix.IsHermitian.cfc_eq hM.1 Real.log]
  unfold Matrix.IsHermitian.cfc
  let U : Matrix (Fin n) (Fin n) ℝ := hM.1.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hconj :
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hM.1.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hM.1.eigenvalues)) =
      U * Matrix.diagonal (Real.log ∘ hM.1.eigenvalues) * Uᵀ := by
    change U * Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hM.1.eigenvalues) * star U = _
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hconj, frobNorm_conj_orth _ U hU]
  unfold frobNorm
  congr 1
  simp [Matrix.trace, Matrix.diag, sq]

private lemma part4_counterexample :
    ∃ (X Y L : Matrix (Fin 2) (Fin 2) ℝ),
      X.PosDef ∧ Y.PosDef ∧ IsUnit L.det ∧
      dLE X Y ≠ dR X Y ∧ dLE (L * X * Lᵀ) (L * Y * Lᵀ) ≠ dLE X Y := by
  let D16 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![16, 1]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 16]
  let X : Matrix (Fin 2) (Fin 2) ℝ := rot45 * D16 * rot45ᵀ
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 : ℝ) / 4]
  have hRdet : IsUnit rot45.det := by
    have hdet : rot45.det * rot45.det = 1 := by
      have := congrArg Matrix.det rot45_orth
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
    exact isUnit_iff_exists_inv.mpr ⟨rot45.det, hdet⟩
  have hD16 : D16.PosDef := posDef_diagonal_pos fun i => by fin_cases i <;> norm_num
  have hX : X.PosDef := posDef_congruence hD16 hRdet
  have hY : Y.PosDef := posDef_diagonal_pos fun i => by fin_cases i <;> norm_num
  have hL : IsUnit L.det := by
    have hdet : L.det = 1 / 4 := by
      simp [L, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hlogY : spdLog Y = Matrix.diagonal ![0, Real.log 16] := by
    unfold spdLog
    rw [cfc_diagonal_fin2 Real.log 1 16 (by norm_num), Real.log_one]
  have hlogX : spdLog X = rot45 * Matrix.diagonal ![Real.log 16, 0] * rot45ᵀ := by
    unfold spdLog
    rw [cfc_conj_orth Real.log hD16.1 rot45_orth (contOn_log_spectrum hD16),
        cfc_diagonal_fin2 Real.log 16 1 (by norm_num), Real.log_one]
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdLE_sq : ((spdLog X - spdLog Y)ᵀ * (spdLog X - spdLog Y)).trace = (Real.log 16) ^ 2 := by
    rw [hlogX, hlogY]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, rot45, Matrix.diagonal_apply, Fin.isValue]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, ite_false, Fin.reduceEq]
    field_simp [h2ne]
    nlinarith [h2sq]
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hdLE : dLE X Y = Real.log 16 := by
    unfold dLE frobNorm
    rw [hdLE_sq, Real.sqrt_sq hlog16_pos.le]
  have hL_eq : spdInvSqrt Y = L := by
    unfold spdInvSqrt
    rw [cfc_diagonal_fin2 (fun t => (Real.sqrt t)⁻¹) 1 16 (by norm_num)]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [L, h16]
  have hL_sym : Lᵀ = L := by simp [L]
  let M := L * X * Lᵀ
  have hM : M.PosDef := posDef_congruence hX hL
  have hX_explicit : X = !![(17 : ℝ) / 2, 15 / 2; 15 / 2, 17 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [X, D16, rot45, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      field_simp [h2ne]
      nlinarith [h2sq])
  have hM_explicit : M = !![(17 : ℝ) / 2, 15 / 8; 15 / 8, 17 / 32] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, hX_explicit, L, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hM_trace : hM.1.eigenvalues 0 + hM.1.eigenvalues 1 = 289 / 32 := by
    have htr := hM.1.trace_eq_sum_eigenvalues
    simp only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id_eq] at htr
    rw [← htr, hM_explicit]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  have hM_det : hM.1.eigenvalues 0 * hM.1.eigenvalues 1 = 1 := by
    have hdet := hM.1.det_eq_prod_eigenvalues
    simp only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id_eq] at hdet
    rw [← hdet, hM_explicit, Matrix.det_fin_two]
    norm_num
  have hμ0_pos : 0 < hM.1.eigenvalues 0 := hM.eigenvalues_pos 0
  have hμ1_pos : 0 < hM.1.eigenvalues 1 := hM.eigenvalues_pos 1
  have hlog_sum : Real.log (hM.1.eigenvalues 0) + Real.log (hM.1.eigenvalues 1) = 0 := by
    rw [← Real.log_mul hμ0_pos.ne' hμ1_pos.ne', hM_det, Real.log_one]
  have hlog_neg : Real.log (hM.1.eigenvalues 1) = -Real.log (hM.1.eigenvalues 0) := by
    linarith
  have hquad : (hM.1.eigenvalues 0 - 8) * (hM.1.eigenvalues 0 - 1 / 8) > 0 := by
    have h1 : hM.1.eigenvalues 0 * hM.1.eigenvalues 0 + 1 =
        hM.1.eigenvalues 0 * (hM.1.eigenvalues 0 + hM.1.eigenvalues 1) := by
      nlinarith [hM_det]
    nlinarith [hM_trace, h1, hμ0_pos]
  have hlog8_lt : Real.log 8 < |Real.log (hM.1.eigenvalues 0)| := by
    rcases lt_or_gt_of_ne (show hM.1.eigenvalues 0 ≠ 8 by intro h; rw [h] at hquad; norm_num at hquad)
      with hlt8 | hgt8
    · have hlt_inv : hM.1.eigenvalues 0 < 1 / 8 := by nlinarith
      have hgt8' : 8 < hM.1.eigenvalues 1 := by nlinarith [hM_det, hμ0_pos]
      have hlog1 : Real.log 8 < Real.log (hM.1.eigenvalues 1) :=
        Real.log_lt_log (by norm_num) hgt8'
      rw [hlog_neg] at hlog1
      have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
      rw [abs_of_neg (by linarith)]
      linarith
    · have hlog0 : Real.log 8 < Real.log (hM.1.eigenvalues 0) :=
        Real.log_lt_log (by norm_num) hgt8
      have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
      rw [abs_of_pos (by linarith)]
      exact hlog0
  have hlog8_eq : 4 * Real.log 8 = 3 * Real.log 16 := by
    have h1 : (8 : ℝ) ^ (4 : ℕ) = (16 : ℝ) ^ (3 : ℕ) := by norm_num
    have h2 := congrArg Real.log h1
    simpa [Real.log_pow] using h2
  have hdR_gt : dLE X Y < dR X Y := by
    have hdR_eq : dR X Y = Real.sqrt (2 * (Real.log (hM.1.eigenvalues 0)) ^ 2) := by
      unfold dR
      have hM_eq : spdInvSqrt Y * X * spdInvSqrt Y = M := by
        dsimp only [M]
        rw [hL_eq, hL_sym]
      rw [hM_eq, frobNorm_spdLog_eq hM, Fin.sum_univ_two, hlog_neg]
      congr 1; ring
    rw [hdLE, hdR_eq]
    have hsq_lt : (Real.log 16) ^ 2 < 2 * (Real.log (hM.1.eigenvalues 0)) ^ 2 := by
      have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
      have habs_sq : (Real.log 8) ^ 2 < (Real.log (hM.1.eigenvalues 0)) ^ 2 := by
        have := mul_lt_mul'' hlog8_lt hlog8_lt hlog8_pos.le hlog8_pos.le
        simpa [sq, sq_abs] using this
      nlinarith [hlog8_eq, hlog16_pos, habs_sq]
    rw [← Real.sqrt_sq hlog16_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  have hLYLt : L * Y * Lᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Y, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hcomm_LY : Commute (L * X * Lᵀ) (L * Y * Lᵀ) := by
    rw [hLYLt]
    exact Commute.one_right _
  have hdLE_cong : dLE (L * X * Lᵀ) (L * Y * Lᵀ) = dR X Y := by
    rw [part1_commute (L * X * Lᵀ) (L * Y * Lᵀ) hM (posDef_congruence hY hL) hcomm_LY]
    exact part2_gl_invariance X Y L hX hY hL
  refine ⟨X, Y, L, hX, hY, hL, hdR_gt.ne, ?_⟩
  rw [hdLE_cong]
  exact hdR_gt.ne'

end Part4

theorem OMA.solution : type_of% @OMA.S_mo_316629.main :=
  ⟨part1_commute, part2_gl_invariance, part3_sim_invariance, part4_counterexample⟩
