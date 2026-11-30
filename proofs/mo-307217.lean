import OMAStatements.S_mo_307217

open Set Matrix Polynomial OMA.S_mo_307217

private abbrev RMat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev CMat := Matrix (Fin 2) (Fin 2) ℂ

/-- Real matrix of a complex-linear endomorphism in the interleaved real basis. -/
private def realify (B : CMat) : RMat :=
  !![(B 0 0).re, -(B 0 0).im, (B 0 1).re, -(B 0 1).im;
     (B 0 0).im, (B 0 0).re, (B 0 1).im, (B 0 1).re;
     (B 1 0).re, -(B 1 0).im, (B 1 1).re, -(B 1 1).im;
     (B 1 0).im, (B 1 0).re, (B 1 1).im, (B 1 1).re]

private theorem continuous_realify : Continuous realify := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [realify] <;>
    first
    | exact Complex.continuous_re.comp (continuous_id.matrix_elem _ _)
    | exact Complex.continuous_im.comp (continuous_id.matrix_elem _ _)
    | exact (Complex.continuous_im.comp (continuous_id.matrix_elem _ _)).neg

private theorem det_realify (B : CMat) : (realify B).det = Complex.normSq B.det := by
  have hcast : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  rw [Matrix.det_succ_row_zero (n := 3)]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [realify, Fin.succAbove, Fin.lt_def, Fin.castAdd, Fin.castLE, Fin.succ, hcast,
    cons_val_two, cons_val_three, vecHead, vecTail, Matrix.det_fin_two, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private def colX : Fin 4 → ℝ := ![-1, 0, 0, 0]
private def colY : Fin 4 → ℝ := ![0, 0, -1, 0]
private def complexStructure : RMat := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

private theorem A_eq_complexStructure : A colX colY = complexStructure := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, colX, colY, complexStructure, Pi.single_apply] <;> decide

private theorem realify_mem_S (B : CMat) : realify B ∈ S colX colY := by
  change (A colX colY * realify B - realify B * A colX colY).mulVec (Pi.single 0 1) = 0 ∧
    (A colX colY * realify B - realify B * A colX colY).mulVec (Pi.single 2 1) = 0
  rw [A_eq_complexStructure]
  simp only [Matrix.mulVec_single_one]
  constructor <;> ext i <;> fin_cases i <;>
    simp [Matrix.col, realify, complexStructure]

/-- The equations prescribe the second real column in each complex column pair. -/
private theorem exists_realify (B : RMat) (hB : B ∈ S colX colY) : ∃ C : CMat, realify C = B := by
  change (A colX colY * B - B * A colX colY).mulVec (Pi.single 0 1) = 0 ∧
    (A colX colY * B - B * A colX colY).mulVec (Pi.single 2 1) = 0 at hB
  rw [A_eq_complexStructure] at hB
  simp only [Matrix.mulVec_single_one] at hB
  have equations (i : Fin 4) :=
    And.intro (congrFun hB.1 i) (congrFun hB.2 i)
  have h0 := equations 0
  have h1 := equations 1
  have h2 := equations 2
  have h3 := equations 3
  simp [Matrix.col, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
    complexStructure, sub_eq_zero] at h0 h1 h2 h3
  refine ⟨!![⟨B 0 0, B 1 0⟩, ⟨B 0 2, B 1 2⟩;
             ⟨B 2 0, B 3 0⟩, ⟨B 2 2, B 3 2⟩], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realify] <;> tauto

private def invertibleC : Set CMat := {B | B.det ≠ 0}

private theorem pathConnected_invertibleC : IsPathConnected invertibleC := by
  rw [isPathConnected_iff]
  refine ⟨⟨1, by simp [invertibleC]⟩, ?_⟩
  intro B hB D hD
  -- Only finitely many complex parameters on the affine line make the determinant zero.
  let path (z : ℂ) : CMat := B + z • (D - B)
  let P : ℂ[X] :=
    (Matrix.of fun i j => C (B i j) + X * C ((D - B) i j)).det
  have heval (z : ℂ) : P.eval z = (path z).det := by
    change (evalRingHom z) (Matrix.of fun i j => C (B i j) + X * C ((D - B) i j)).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [path, Matrix.smul_apply, smul_eq_mul]
  have hz : path 0 = B := by simp [path]
  have ho : path 1 = D := by simp [path, add_sub_cancel]
  have hP : P ≠ 0 := by
    intro h
    apply hB
    rw [← hz, ← heval, h, eval_zero]
  have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP
  have hpc := hfin.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num : 1 < Module.rank ℝ ℂ)
  have hzero : (0 : ℂ) ∈ {z : ℂ | P.IsRoot z}ᶜ := by
    change P.eval 0 ≠ 0
    rwa [heval, hz]
  have hone : (1 : ℂ) ∈ {z : ℂ | P.IsRoot z}ᶜ := by
    change P.eval 1 ≠ 0
    rwa [heval, ho]
  have hcont : Continuous path :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpath := (hpc.joinedIn 0 hzero 1 hone).map hcont
  rw [hz, ho] at hpath
  apply hpath.mono
  rintro _ ⟨z, hz, rfl⟩
  change P.eval z ≠ 0 at hz
  change (path z).det ≠ 0
  rwa [heval] at hz

theorem OMA.solution : type_of% @OMA.S_mo_307217.main := by
  refine ⟨colX, colY, Or.inl ?_⟩
  have himage : realify '' invertibleC =
      S colX colY ∩ {B : RMat | B.det ≠ 0} := by
    ext B
    constructor
    · rintro ⟨C, hC, rfl⟩
      exact ⟨realify_mem_S C, by
        simpa [det_realify, Complex.normSq_eq_zero, invertibleC] using hC⟩
    · intro hB
      obtain ⟨C, rfl⟩ := exists_realify B hB.1
      refine ⟨C, ?_, rfl⟩
      have h := hB.2
      simpa [det_realify, Complex.normSq_eq_zero, invertibleC] using h
  have hconn := (pathConnected_invertibleC.image continuous_realify).isConnected
  rw [himage] at hconn
  have := isConnected_iff_connectedSpace.mp hconn
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
