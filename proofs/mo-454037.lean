import OMAStatements.S_mo_454037
import Mathlib

open scoped Matrix
open OMA.S_mo_454037

namespace OMA.S_mo_454037_Proof

private def e4 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

private def embed4 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ e4 (Matrix.blockDiagonal (fun _ : Fin 2 => A))

private def twist4 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ e4
    (Matrix.blockDiagonal (fun k : Fin 2 => if k = 0 then A else -A))

private lemma embed4_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i k j l : Fin 2) :
    embed4 A (e4 (i, k)) (e4 (j, l)) =
      if k = l then A i j else 0 := by
  simp [embed4, Matrix.coe_reindexAlgEquiv, Matrix.blockDiagonal_apply]

private lemma twist4_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i k j l : Fin 2) :
    twist4 A (e4 (i, k)) (e4 (j, l)) =
      if k = l then (if k = 0 then A i j else -A i j) else 0 := by
  simp only [twist4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal_apply]
  split_ifs <;> simp

private lemma embed4_injective : Function.Injective embed4 := by
  intro A B h
  ext i j
  have h1 := congr_fun (congr_fun h (e4 (i, 0))) (e4 (j, 0))
  simpa [embed4_apply] using h1

private lemma embed4_one : embed4 1 = 1 := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  rw [embed4_apply]
  by_cases hkl : k = l
  · subst hkl
    simp [Matrix.one_apply]
  · simp [hkl]

private lemma embed4_zero : embed4 0 = 0 := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp [embed4_apply]

private lemma embed4_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed4 (A + B) = embed4 A + embed4 B := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp only [Matrix.add_apply, embed4_apply]
  split_ifs <;> simp

private lemma embed4_neg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embed4 (-A) = -embed4 A := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp only [Matrix.neg_apply, embed4_apply]
  split_ifs <;> simp

private lemma embed4_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed4 (A - B) = embed4 A - embed4 B := by
  rw [sub_eq_add_neg, embed4_add, embed4_neg, ← sub_eq_add_neg]

private lemma embed4_smul_real (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embed4 (c • A) = c • embed4 A := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp only [Matrix.smul_apply, embed4_apply, Complex.real_smul]
  split_ifs <;> simp

private lemma embed4_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed4 (A * B) = embed4 A * embed4 B := by
  simp only [embed4, ← map_mul, ← Matrix.blockDiagonal_mul]

private lemma embed4_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (embed4 A)ᴴ = embed4 Aᴴ := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp only [Matrix.conjTranspose_apply, embed4_apply]
  by_cases hkl : k = l
  · subst hkl; simp
  · have hlk : l ≠ k := Ne.symm hkl
    simp [hkl, hlk]

private lemma twist4_zero : twist4 0 = 0 := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp [twist4_apply]

private lemma twist4_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twist4 (A + B) = twist4 A + twist4 B := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp only [Matrix.add_apply, twist4_apply]
  split_ifs <;> ring

private lemma twist4_smul_real (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    twist4 (c • A) = c • twist4 A := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp only [Matrix.smul_apply, twist4_apply, Complex.real_smul]
  split_ifs <;> ring

private lemma twist4_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (twist4 A)ᴴ = twist4 Aᴴ := by
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp only [Matrix.conjTranspose_apply, twist4_apply]
  by_cases hkl : k = l
  · subst hkl
    split_ifs <;> simp
  · have hlk : l ≠ k := Ne.symm hkl
    simp [hkl, hlk]

private lemma embed4_mul_twist4 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed4 A * twist4 B = twist4 (A * B) := by
  simp only [embed4, twist4, ← map_mul, ← Matrix.blockDiagonal_mul]
  congr 1
  congr 1
  funext k
  split_ifs <;> simp

private lemma twist4_mul_embed4 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twist4 A * embed4 B = twist4 (A * B) := by
  simp only [embed4, twist4, ← map_mul, ← Matrix.blockDiagonal_mul]
  congr 1
  congr 1
  funext k
  split_ifs <;> simp

private lemma trace_twist4 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (twist4 A).trace = 0 := by
  rw [Matrix.trace, ← e4.sum_comp]
  simp only [Matrix.diag_apply, Fintype.sum_prod_type, twist4_apply, ↓reduceIte,
    Fin.sum_univ_two, Fin.isValue, Fin.reduceEq]
  ring

private lemma trace_embed4_conjTranspose_mul_twist4 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ((embed4 A)ᴴ * twist4 B).trace = 0 := by
  rw [embed4_conjTranspose, embed4_mul_twist4, trace_twist4]

private lemma embed4_continuous : Continuous embed4 := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
  simp only [embed4_apply]
  split_ifs
  · exact (continuous_apply j).comp (continuous_apply i)
  · exact continuous_const

private lemma embed4_exp (A : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (embed4 A) = embed4 (NormedSpace.exp A) := by
  open scoped Matrix.Norms.Operator in
  let f : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
    { toFun := embed4
      map_one' := embed4_one
      map_mul' := embed4_mul
      map_zero' := embed4_zero
      map_add' := embed4_add
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          embed4_smul_real, embed4_one] }
  have hcont : Continuous f := LinearMap.continuous_of_finiteDimensional f.toLinearMap
  exact (NormedSpace.map_exp f hcont A).symm

-- SU(2) and su(2)
private def isSU2 (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ U.det = 1

private def isSu2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Xᴴ = -X ∧ X.trace = 0

private lemma isSU2_one : isSU2 1 := ⟨OneMemClass.one_mem _, Matrix.det_one⟩

private lemma isSU2_mul {U V : Matrix (Fin 2) (Fin 2) ℂ} (hU : isSU2 U) (hV : isSU2 V) :
    isSU2 (U * V) :=
  ⟨Submonoid.mul_mem _ hU.1 hV.1, by rw [Matrix.det_mul, hU.2, hV.2, mul_one]⟩

private lemma isSU2_conjTranspose {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : isSU2 U) :
    isSU2 Uᴴ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU.1
  · rw [Matrix.det_conjTranspose, hU.2, star_one]

private lemma embed4_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    embed4 U ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [embed4_conjTranspose, ← embed4_mul, hU, embed4_one]

-- The subgroup G <= U(4) corresponding to SU(2)
private def G4 : Subgroup (Matrix.unitaryGroup (Fin 4) ℂ) where
  carrier := {U | ∃ A : Matrix (Fin 2) (Fin 2) ℂ, isSU2 A ∧ U.1 = embed4 A}
  mul_mem' := by
    rintro U V ⟨A, hA, hUA⟩ ⟨B, hB, hVB⟩
    exact ⟨A * B, isSU2_mul hA hB, by simp [hUA, hVB, embed4_mul]⟩
  one_mem' := ⟨1, isSU2_one, embed4_one.symm⟩
  inv_mem' := by
    rintro U ⟨A, hA, hUA⟩
    refine ⟨Aᴴ, isSU2_conjTranspose hA, ?_⟩
    have hinv : (U⁻¹ : Matrix.unitaryGroup (Fin 4) ℂ).1 = U.1ᴴ := by
      have h1 : (U⁻¹ : Matrix.unitaryGroup (Fin 4) ℂ).1 * U.1 = 1 :=
        congr_arg Subtype.val (inv_mul_cancel U)
      have h2 : U.1 * U.1ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      calc (U⁻¹ : Matrix.unitaryGroup (Fin 4) ℂ).1
          = (U⁻¹ : Matrix.unitaryGroup (Fin 4) ℂ).1 * 1 := (Matrix.mul_one _).symm
        _ = (U⁻¹ : Matrix.unitaryGroup (Fin 4) ℂ).1 * (U.1 * U.1ᴴ) := by rw [h2]
        _ = ((U⁻¹ : Matrix.unitaryGroup (Fin 4) ℂ).1 * U.1) * U.1ᴴ := by rw [Matrix.mul_assoc]
        _ = 1 * U.1ᴴ := by rw [h1]
        _ = U.1ᴴ := Matrix.one_mul _
    rw [hinv, hUA, embed4_conjTranspose]

-- Compactness and connectedness of G4 via the 3-sphere S^3
private def sphereToMat (v : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a : ℂ := ⟨v 0, v 1⟩
  let b : ℂ := ⟨v 2, v 3⟩
  !![a, -star b; b, star a]

private lemma sphereToMat_isSU2 {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    isSU2 (sphereToMat v) := by
  rw [Metric.mem_sphere, dist_zero_right] at hv
  have hnorm : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hdet : (sphereToMat v).det = 1 := by
    simp only [sphereToMat, Matrix.det_fin_two_of]
    apply Complex.ext <;> simp <;> linarith
  refine ⟨?_, hdet⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sphereToMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply, Fin.isValue, ↓reduceIte] <;>
    apply Complex.ext <;> simp <;> linarith

private lemma isSU2_mem_range_sphere {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : isSU2 A) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereToMat v = A := by
  have hU : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA.1
  have hadj : A * Matrix.adjugate A = 1 := by
    rw [Matrix.mul_adjugate, hA.2, one_smul]
  have hconj_eq_adj : Aᴴ = Matrix.adjugate A := by
    calc Aᴴ = Aᴴ * 1 := (Matrix.mul_one _).symm
      _ = Aᴴ * (A * Matrix.adjugate A) := by rw [hadj]
      _ = (Aᴴ * A) * Matrix.adjugate A := by rw [Matrix.mul_assoc]
      _ = 1 * Matrix.adjugate A := by rw [hU]
      _ = Matrix.adjugate A := Matrix.one_mul _
  have h11 : A 1 1 = star (A 0 0) := by
    have := congr_fun (congr_fun hconj_eq_adj 0) 0
    simpa [Matrix.adjugate_fin_two] using this.symm
  have h01 : A 0 1 = -star (A 1 0) := by
    have := congr_fun (congr_fun hconj_eq_adj 0) 1
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact neg_eq_iff_eq_neg.mp this.symm
  let v : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![((A 0 0).re), ((A 0 0).im), ((A 1 0).re), ((A 1 0).im)]
  refine ⟨v, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    have h00 : (Aᴴ * A) 0 0 = 1 := by rw [hU]; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h00
    have hre := congr_arg Complex.re h00
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re] at hre
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg v]
  · ext i j
    fin_cases i <;> fin_cases j
    · simp only [sphereToMat, v, Matrix.of_apply, Matrix.cons_val_zero]
      exact Complex.eta (A 0 0)
    · change (sphereToMat v) 0 1 = A 0 1
      rw [h01]
      apply Complex.ext <;> simp [sphereToMat, v]
    · change (sphereToMat v) 1 0 = A 1 0
      apply Complex.ext <;> simp [sphereToMat, v]
    · change (sphereToMat v) 1 1 = A 1 1
      rw [h11]
      apply Complex.ext <;> simp [sphereToMat, v]

private lemma sphereToMat_continuous : Continuous sphereToMat := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hcoord : ∀ k : Fin 4, Continuous (fun v : EuclideanSpace ℝ (Fin 4) => v k) :=
    fun k => (EuclideanSpace.proj k).continuous
  have hmk : ∀ k₁ k₂ : Fin 4,
      Continuous (fun v : EuclideanSpace ℝ (Fin 4) => (⟨v k₁, v k₂⟩ : ℂ)) := by
    intro k₁ k₂
    have heq : (fun v : EuclideanSpace ℝ (Fin 4) => (⟨v k₁, v k₂⟩ : ℂ)) =
        fun v => (v k₁ : ℂ) + (v k₂ : ℂ) * Complex.I := by
      funext v; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp (hcoord k₁)).add
      ((Complex.continuous_ofReal.comp (hcoord k₂)).mul continuous_const)
  have ha := hmk 0 1
  have hb := hmk 2 3
  fin_cases i <;> fin_cases j
  · exact ha
  · exact (Complex.continuous_conj.comp hb).neg
  · exact hb
  · exact Complex.continuous_conj.comp ha

private lemma G4_isConnected_and_isCompact :
    IsConnected (G4 : Set (Matrix.unitaryGroup (Fin 4) ℂ)) ∧
    IsCompact (G4 : Set (Matrix.unitaryGroup (Fin 4) ℂ)) := by
  let S : Set (EuclideanSpace ℝ (Fin 4)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_conn : IsConnected S := by
    apply isConnected_sphere
    · have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 :=
        finrank_euclideanSpace_fin
      rw [← Module.finrank_eq_rank, hfr]
      norm_num
    · norm_num
  let f : S → Matrix.unitaryGroup (Fin 4) ℂ := fun v =>
    ⟨embed4 (sphereToMat v.1), embed4_mem_unitaryGroup (sphereToMat_isSU2 v.2).1⟩
  have hf_cont : Continuous f := by
    apply Continuous.subtype_mk
    exact embed4_continuous.comp (sphereToMat_continuous.comp continuous_subtype_val)
  have hrange : Set.range f = (G4 : Set (Matrix.unitaryGroup (Fin 4) ℂ)) := by
    ext U
    simp only [Set.mem_range, Subtype.exists, SetLike.mem_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨sphereToMat v, sphereToMat_isSU2 hv, rfl⟩
    · rintro ⟨A, hA, hUA⟩
      obtain ⟨v, hv, rfl⟩ := isSU2_mem_range_sphere hA
      exact ⟨v, hv, Subtype.ext hUA.symm⟩
  rw [← hrange, ← Set.image_univ]
  have : ConnectedSpace S := Subtype.connectedSpace hS_conn
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  exact ⟨isConnected_univ.image f hf_cont.continuousOn, isCompact_univ.image hf_cont⟩

-- Derivative of matrix exponential entries
private lemma hasDerivAt_matrix_exp_entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (i j : Fin n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) i j)
      ((NormedSpace.exp (t • X) * X) i j) t := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X))
      (NormedSpace.exp (t • X) * X) t :=
    hasDerivAt_exp_smul_const X t
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact L.hasFDerivAt.comp_hasDerivAt t h1

private lemma exp_isSu2_mem_isSU2 {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : isSu2 Y) (t : ℝ) :
    isSU2 (NormedSpace.exp (t • Y)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose]
    have hsmul : (t • Y)ᴴ = -(t • Y) := by
      change ((t : ℂ) • Y)ᴴ = -((t : ℂ) • Y)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hY.1, smul_neg]
    rw [hsmul, ← Matrix.exp_add_of_commute (-(t • Y)) (t • Y) ((Commute.refl (t • Y)).neg_left),
      neg_add_cancel, NormedSpace.exp_zero]
  · let f : ℝ → ℂ := fun s => (NormedSpace.exp (s • Y)).det
    have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
      intro s
      have h00 := hasDerivAt_matrix_exp_entry Y s 0 0
      have h01 := hasDerivAt_matrix_exp_entry Y s 0 1
      have h10 := hasDerivAt_matrix_exp_entry Y s 1 0
      have h11 := hasDerivAt_matrix_exp_entry Y s 1 1
      have hdet_eq : f = fun s =>
          NormedSpace.exp (s • Y) 0 0 * NormedSpace.exp (s • Y) 1 1 -
          NormedSpace.exp (s • Y) 0 1 * NormedSpace.exp (s • Y) 1 0 := by
        funext s; simp [f, Matrix.det_fin_two]
      rw [hdet_eq]
      have hd : HasDerivAt (fun s : ℝ =>
          NormedSpace.exp (s • Y) 0 0 * NormedSpace.exp (s • Y) 1 1 -
          NormedSpace.exp (s • Y) 0 1 * NormedSpace.exp (s • Y) 1 0)
          ((NormedSpace.exp (s • Y) * Y) 0 0 * NormedSpace.exp (s • Y) 1 1 +
           NormedSpace.exp (s • Y) 0 0 * (NormedSpace.exp (s • Y) * Y) 1 1 -
          ((NormedSpace.exp (s • Y) * Y) 0 1 * NormedSpace.exp (s • Y) 1 0 +
           NormedSpace.exp (s • Y) 0 1 * (NormedSpace.exp (s • Y) * Y) 1 0)) s :=
        (h00.mul h11).sub (h01.mul h10)
      have hval :
          ((NormedSpace.exp (s • Y) * Y) 0 0 * NormedSpace.exp (s • Y) 1 1 +
           NormedSpace.exp (s • Y) 0 0 * (NormedSpace.exp (s • Y) * Y) 1 1 -
          ((NormedSpace.exp (s • Y) * Y) 0 1 * NormedSpace.exp (s • Y) 1 0 +
           NormedSpace.exp (s • Y) 0 1 * (NormedSpace.exp (s • Y) * Y) 1 0)) = 0 := by
        have htr : Y 0 0 + Y 1 1 = 0 := by
          simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hY.2
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (NormedSpace.exp (s • Y) 0 0 * NormedSpace.exp (s • Y) 1 1 -
          NormedSpace.exp (s • Y) 0 1 * NormedSpace.exp (s • Y) 1 0) * htr
      rwa [hval] at hd
    have hconst := is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
      (fun s => (hf_deriv s).deriv) t 0
    change f t = 1
    rw [hconst]
    simp only [f, zero_smul, NormedSpace.exp_zero, Matrix.det_one]

-- Define g4 and W4 as real submodules of Matrix (Fin 4) (Fin 4) ℂ
private def g4 : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {X | ∃ Y : Matrix (Fin 2) (Fin 2) ℂ, isSu2 Y ∧ X = embed4 Y}
  add_mem' := by
    rintro _ _ ⟨Y₁, h₁, rfl⟩ ⟨Y₂, h₂, rfl⟩
    refine ⟨Y₁ + Y₂, ⟨?_, ?_⟩, (embed4_add Y₁ Y₂).symm⟩
    · rw [Matrix.conjTranspose_add, h₁.1, h₂.1, neg_add]
    · rw [Matrix.trace_add, h₁.2, h₂.2, add_zero]
  zero_mem' := ⟨0, ⟨by simp, by simp⟩, embed4_zero.symm⟩
  smul_mem' := by
    rintro c _ ⟨Y, hY, rfl⟩
    refine ⟨c • Y, ⟨?_, ?_⟩, (embed4_smul_real c Y).symm⟩
    · change ((c : ℂ) • Y)ᴴ = -((c : ℂ) • Y)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hY.1, smul_neg]
    · change ((c : ℂ) • Y).trace = 0
      rw [Matrix.trace_smul, hY.2, smul_zero]

private def W4 : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {X | ∃ Y : Matrix (Fin 2) (Fin 2) ℂ, isSu2 Y ∧ X = twist4 Y}
  add_mem' := by
    rintro _ _ ⟨Y₁, h₁, rfl⟩ ⟨Y₂, h₂, rfl⟩
    refine ⟨Y₁ + Y₂, ⟨?_, ?_⟩, (twist4_add Y₁ Y₂).symm⟩
    · rw [Matrix.conjTranspose_add, h₁.1, h₂.1, neg_add]
    · rw [Matrix.trace_add, h₁.2, h₂.2, add_zero]
  zero_mem' := ⟨0, ⟨by simp, by simp⟩, twist4_zero.symm⟩
  smul_mem' := by
    rintro c _ ⟨Y, hY, rfl⟩
    refine ⟨c • Y, ⟨?_, ?_⟩, (twist4_smul_real c Y).symm⟩
    · change ((c : ℂ) • Y)ᴴ = -((c : ℂ) • Y)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hY.1, smul_neg]
    · change ((c : ℂ) • Y).trace = 0
      rw [Matrix.trace_smul, hY.2, smul_zero]

-- Lie algebra characterization of g4 from G4
private lemma g4_eq_lieAlgebra_of_G4 (X : Matrix (Fin 4) (Fin 4) ℂ) :
    X ∈ g4 ↔ X ∈ unitaryLieAlgebra 4 ∧
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈
        (Subtype.val '' (G4 : Set (Matrix.unitaryGroup (Fin 4) ℂ))) := by
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨?_, fun t => ?_⟩
    · change (embed4 Y)ᴴ = -embed4 Y
      rw [embed4_conjTranspose, hY.1, embed4_neg]
    · rw [← embed4_smul_real, embed4_exp]
      have hSU := exp_isSu2_mem_isSU2 hY t
      refine ⟨⟨embed4 (NormedSpace.exp (t • Y)), embed4_mem_unitaryGroup hSU.1⟩, ?_, rfl⟩
      exact ⟨NormedSpace.exp (t • Y), hSU, rfl⟩
  · rintro ⟨hXu, hexp⟩
    have hderiv0 : ∀ p q : Fin 4,
        HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) p q) (X p q) 0 := by
      intro p q
      simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
        hasDerivAt_matrix_exp_entry X 0 p q
    have hblock : ∀ s : ℝ, ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        isSU2 A ∧ NormedSpace.exp (s • X) = embed4 A := by
      intro s
      obtain ⟨U, ⟨A, hA, hUA⟩, hUs⟩ := hexp s
      exact ⟨A, hA, hUs.symm.trans hUA⟩
    have hoff : ∀ i k j l : Fin 2, k ≠ l →
        X (e4 (i, k)) (e4 (j, l)) = 0 := by
      intro i k j l hkl
      have hconst : (fun s : ℝ => NormedSpace.exp (s • X)
          (e4 (i, k)) (e4 (j, l))) = fun _ => 0 := by
        funext s
        obtain ⟨A, _, hA⟩ := hblock s
        rw [hA, embed4_apply, if_neg hkl]
      have hd := hderiv0 (e4 (i, k)) (e4 (j, l))
      rw [hconst] at hd
      exact hd.unique (hasDerivAt_const 0 0)
    have heq_blocks : ∀ i j : Fin 2,
        X (e4 (i, 0)) (e4 (j, 0)) =
        X (e4 (i, 1)) (e4 (j, 1)) := by
      intro i j
      have hfun : (fun s : ℝ => NormedSpace.exp (s • X) (e4 (i, 0)) (e4 (j, 0))) =
          (fun s : ℝ => NormedSpace.exp (s • X) (e4 (i, 1)) (e4 (j, 1))) := by
        funext s
        obtain ⟨A, _, hA⟩ := hblock s
        simp [hA, embed4_apply]
      have hd0 := hderiv0 (e4 (i, 0)) (e4 (j, 0))
      have hd1 := hderiv0 (e4 (i, 1)) (e4 (j, 1))
      rw [hfun] at hd0
      exact hd0.unique hd1
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => X (e4 (i, 0)) (e4 (j, 0))
    have hXY : X = embed4 Y := by
      ext p q
      obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective p
      obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective q
      rw [embed4_apply]
      by_cases hkl : k = l
      · subst hkl
        rw [if_pos rfl]
        fin_cases k
        · rfl
        · exact (heq_blocks i j).symm
      · rw [if_neg hkl]
        exact hoff i k j l hkl
    have hYskew : Yᴴ = -Y := by
      apply embed4_injective
      rw [← embed4_conjTranspose, embed4_neg, ← hXY]
      exact hXu
    have hYtr : Y.trace = 0 := by
      have hdet1 : (fun s : ℝ =>
          NormedSpace.exp (s • X) (e4 (0, 0)) (e4 (0, 0)) *
          NormedSpace.exp (s • X) (e4 (1, 0)) (e4 (1, 0)) -
          NormedSpace.exp (s • X) (e4 (0, 0)) (e4 (1, 0)) *
          NormedSpace.exp (s • X) (e4 (1, 0)) (e4 (0, 0))) =
          fun _ => (1 : ℂ) := by
        funext s
        obtain ⟨A, hA, hAs⟩ := hblock s
        simp only [hAs, embed4_apply, ↓reduceIte]
        simpa [Matrix.det_fin_two] using hA.2
      have hd_det : HasDerivAt (fun s : ℝ =>
          NormedSpace.exp (s • X) (e4 (0, 0)) (e4 (0, 0)) *
          NormedSpace.exp (s • X) (e4 (1, 0)) (e4 (1, 0)) -
          NormedSpace.exp (s • X) (e4 (0, 0)) (e4 (1, 0)) *
          NormedSpace.exp (s • X) (e4 (1, 0)) (e4 (0, 0)))
          (X (e4 (0, 0)) (e4 (0, 0)) * NormedSpace.exp ((0 : ℝ) • X) (e4 (1, 0)) (e4 (1, 0)) +
           NormedSpace.exp ((0 : ℝ) • X) (e4 (0, 0)) (e4 (0, 0)) * X (e4 (1, 0)) (e4 (1, 0)) -
          (X (e4 (0, 0)) (e4 (1, 0)) * NormedSpace.exp ((0 : ℝ) • X) (e4 (1, 0)) (e4 (0, 0)) +
           NormedSpace.exp ((0 : ℝ) • X) (e4 (0, 0)) (e4 (1, 0)) * X (e4 (1, 0)) (e4 (0, 0)))) 0 :=
        ((hderiv0 (e4 (0, 0)) (e4 (0, 0))).mul
          (hderiv0 (e4 (1, 0)) (e4 (1, 0)))).sub
          ((hderiv0 (e4 (0, 0)) (e4 (1, 0))).mul
          (hderiv0 (e4 (1, 0)) (e4 (0, 0))))
      rw [hdet1] at hd_det
      have hzero := hd_det.unique (hasDerivAt_const 0 (1 : ℂ))
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_true, ↓reduceIte, mul_one, one_mul,
        mul_zero, zero_mul, add_zero, sub_zero] at hzero
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Y] using hzero
    exact ⟨Y, ⟨hYskew, hYtr⟩, hXY⟩

-- Basis of su(2)
private def e1 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
private def e2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
private def e3 : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

private lemma e1_isSu2 : isSu2 e1 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e1]
  · simp [e1, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

private lemma e2_isSu2 : isSu2 e2 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e2]
  · simp [e2, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

private lemma e3_isSu2 : isSu2 e3 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e3]
  · simp [e3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

private lemma isSu2_decomp {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : isSu2 Y) :
    ∃ a b c : ℝ, Y = a • e1 + b • e2 + c • e3 := by
  have h00_re : (Y 0 0).re = 0 := by
    have := congr_arg Complex.re (congr_fun (congr_fun hY.1 0) 0)
    simp at this; linarith
  have h11_eq : Y 1 1 = -Y 0 0 := by
    have := hY.2
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at this
    exact eq_neg_of_add_eq_zero_right this
  have h10_eq : Y 1 0 = -star (Y 0 1) := by
    have := congr_fun (congr_fun hY.1 1) 0
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
    exact neg_eq_iff_eq_neg.mp this.symm
  refine ⟨(Y 0 0).im, (Y 0 1).re, (Y 0 1).im, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change Y 0 0 = _
    apply Complex.ext <;> simp [e1, e2, e3, h00_re]
  · change Y 0 1 = _
    apply Complex.ext <;> simp [e1, e2, e3]
  · change Y 1 0 = _
    rw [h10_eq]; apply Complex.ext <;> simp [e1, e2, e3]
  · change Y 1 1 = _
    rw [h11_eq]; apply Complex.ext <;> simp [e1, e2, e3, h00_re]

private lemma bracket_e1_e2 : e1 * e2 - e2 * e1 = (2 : ℝ) • e3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [e1, e2, e3, Complex.real_smul] <;> ring

private lemma bracket_e2_e3 : e2 * e3 - e3 * e2 = (2 : ℝ) • e1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [e1, e2, e3, Complex.real_smul] <;> ring

private lemma bracket_e3_e1 : e3 * e1 - e1 * e3 = (2 : ℝ) • e2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [e1, e2, e3, Complex.real_smul] <;> ring

-- Simplicity of g4 (as an ideal of itself)
private lemma g4_isSimpleIdeal : IsSimpleIdeal g4 g4 := by
  have hlie : IsLieSubalgebra g4 := by
    rintro _ ⟨Y₁, h₁, rfl⟩ _ ⟨Y₂, h₂, rfl⟩
    refine ⟨Y₁ * Y₂ - Y₂ * Y₁, ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        h₁.1, h₂.1]
      simp
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · rw [embed4_sub, embed4_mul, embed4_mul]
  refine ⟨⟨le_rfl, fun X hX Y hY => hlie X hX Y hY⟩, ?_, ?_⟩
  · refine ⟨embed4 e1, ⟨e1, e1_isSu2, rfl⟩, embed4 e2, ⟨e2, e2_isSu2, rfl⟩, ?_⟩
    rw [← embed4_mul, ← embed4_mul, ← embed4_sub, bracket_e1_e2, embed4_smul_real]
    intro hzero
    have h01 := congr_fun (congr_fun hzero (e4 (0, 0))) (e4 (1, 0))
    simp [embed4_apply, e3, Complex.real_smul] at h01
  · intro J hJ
    by_cases hbot : J = ⊥
    · exact Or.inl hbot
    · right
      have hne : ∃ X ∈ J, X ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        ext X
        simp only [Submodule.mem_bot]
        exact ⟨hall X, fun h => h ▸ J.zero_mem⟩
      obtain ⟨X, hXJ, hXne⟩ := hne
      obtain ⟨Y, hY, rfl⟩ := hJ.1 hXJ
      obtain ⟨a, b, c, rfl⟩ := isSu2_decomp hY
      have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
        by_contra h
        push Not at h
        rcases h with ⟨rfl, rfl, rfl⟩
        apply hXne
        simp [embed4_zero]
      have had : ∀ E, isSu2 E → ∀ Z, embed4 Z ∈ J → embed4 (E * Z - Z * E) ∈ J := by
        intro E hE Z hZ
        have := hJ.2 (embed4 E) ⟨E, hE, rfl⟩ (embed4 Z) hZ
        rwa [← embed4_mul, ← embed4_mul, ← embed4_sub] at this
      have hproj1 : a • e1 + b • e2 + c • e3 +
          (1 / 4 : ℝ) • (e1 * (e1 * (a • e1 + b • e2 + c • e3) -
            (a • e1 + b • e2 + c • e3) * e1) -
            (e1 * (a • e1 + b • e2 + c • e3) -
            (a • e1 + b • e2 + c • e3) * e1) * e1) = a • e1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          apply Complex.ext <;> simp [e1, e2, e3, Complex.real_smul] <;> ring
      have hproj2 : a • e1 + b • e2 + c • e3 +
          (1 / 4 : ℝ) • (e2 * (e2 * (a • e1 + b • e2 + c • e3) -
            (a • e1 + b • e2 + c • e3) * e2) -
            (e2 * (a • e1 + b • e2 + c • e3) -
            (a • e1 + b • e2 + c • e3) * e2) * e2) = b • e2 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          apply Complex.ext <;> simp [e1, e2, e3, Complex.real_smul] <;> ring
      have hproj3 : a • e1 + b • e2 + c • e3 +
          (1 / 4 : ℝ) • (e3 * (e3 * (a • e1 + b • e2 + c • e3) -
            (a • e1 + b • e2 + c • e3) * e3) -
            (e3 * (a • e1 + b • e2 + c • e3) -
            (a • e1 + b • e2 + c • e3) * e3) * e3) = c • e3 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          apply Complex.ext <;> simp [e1, e2, e3, Complex.real_smul] <;> ring
      have h1in : embed4 (a • e1) ∈ J := by
        rw [← hproj1, embed4_add, embed4_smul_real]
        exact J.add_mem hXJ (J.smul_mem _ (had e1 e1_isSu2 _ (had e1 e1_isSu2 _ hXJ)))
      have h2in : embed4 (b • e2) ∈ J := by
        rw [← hproj2, embed4_add, embed4_smul_real]
        exact J.add_mem hXJ (J.smul_mem _ (had e2 e2_isSu2 _ (had e2 e2_isSu2 _ hXJ)))
      have h3in : embed4 (c • e3) ∈ J := by
        rw [← hproj3, embed4_add, embed4_smul_real]
        exact J.add_mem hXJ (J.smul_mem _ (had e3 e3_isSu2 _ (had e3 e3_isSu2 _ hXJ)))
      have hall_basis : embed4 e1 ∈ J ∧ embed4 e2 ∈ J ∧ embed4 e3 ∈ J := by
        have hstep123 : embed4 e1 ∈ J → embed4 e2 ∈ J ∧ embed4 e3 ∈ J := by
          intro he1
          have he2 : embed4 e2 ∈ J := by
            have := had e3 e3_isSu2 e1 he1
            rw [bracket_e3_e1, embed4_smul_real] at this
            simpa using J.smul_mem (1 / 2 : ℝ) this
          have he3 : embed4 e3 ∈ J := by
            have := had e1 e1_isSu2 e2 he2
            rw [bracket_e1_e2, embed4_smul_real] at this
            simpa using J.smul_mem (1 / 2 : ℝ) this
          exact ⟨he2, he3⟩
        rcases habc with ha | hb | hc
        · have he1 : embed4 e1 ∈ J := by
            rw [embed4_smul_real] at h1in
            simpa [ha] using J.smul_mem a⁻¹ h1in
          exact ⟨he1, hstep123 he1⟩
        · have he2 : embed4 e2 ∈ J := by
            rw [embed4_smul_real] at h2in
            simpa [hb] using J.smul_mem b⁻¹ h2in
          have he3 : embed4 e3 ∈ J := by
            have := had e1 e1_isSu2 e2 he2
            rw [bracket_e1_e2, embed4_smul_real] at this
            simpa using J.smul_mem (1 / 2 : ℝ) this
          have he1 : embed4 e1 ∈ J := by
            have := had e2 e2_isSu2 e3 he3
            rw [bracket_e2_e3, embed4_smul_real] at this
            simpa using J.smul_mem (1 / 2 : ℝ) this
          exact ⟨he1, he2, he3⟩
        · have he3 : embed4 e3 ∈ J := by
            rw [embed4_smul_real] at h3in
            simpa [hc] using J.smul_mem c⁻¹ h3in
          have he1 : embed4 e1 ∈ J := by
            have := had e2 e2_isSu2 e3 he3
            rw [bracket_e2_e3, embed4_smul_real] at this
            simpa using J.smul_mem (1 / 2 : ℝ) this
          exact ⟨he1, hstep123 he1⟩
      apply le_antisymm hJ.1
      rintro Z ⟨W, hW, rfl⟩
      obtain ⟨x, y, z, rfl⟩ := isSu2_decomp hW
      rw [embed4_add, embed4_add, embed4_smul_real, embed4_smul_real, embed4_smul_real]
      exact J.add_mem (J.add_mem (J.smul_mem x hall_basis.1) (J.smul_mem y hall_basis.2.1))
        (J.smul_mem z hall_basis.2.2)

-- Explicit SU(2) matrices for irreducibility of W4
private def U1 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
private def U2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
private def U3 : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
private noncomputable def Ucyc : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![1 + Complex.I, 1 + Complex.I; -1 + Complex.I, 1 - Complex.I]

private lemma U1_isSU2 : isSU2 U1 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U1, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [U1, Matrix.det_fin_two]

private lemma U2_isSU2 : isSU2 U2 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [U2, Matrix.det_fin_two]

private lemma U3_isSU2 : isSU2 U3 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U3, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [U3, Matrix.det_fin_two]

private lemma Ucyc_isSU2 : isSU2 Ucyc := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ucyc, Matrix.mul_apply, Fin.sum_univ_two] <;> apply Complex.ext <;> simp <;> norm_num
  · simp [Ucyc, Matrix.det_fin_two]
    apply Complex.ext
    · simp; norm_num
    · simp

private lemma W4_irreducible :
    W4 ≠ ⊥ ∧ ∀ V : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ), V ≤ W4 →
      IsGInvariant G4 V → V = ⊥ ∨ V = W4 := by
  constructor
  · intro hbot
    have hmem : twist4 e1 ∈ W4 := ⟨e1, e1_isSu2, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h00 := congr_fun (congr_fun hmem (e4 (0, 0))) (e4 (0, 0))
    simp [twist4_apply, e1] at h00
  · intro V hVW hVinv
    by_cases hbot : V = ⊥
    · exact Or.inl hbot
    · right
      have hne : ∃ X ∈ V, X ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        ext X
        simp only [Submodule.mem_bot]
        exact ⟨hall X, fun h => h ▸ V.zero_mem⟩
      obtain ⟨X, hXV, hXne⟩ := hne
      obtain ⟨Y, hY, rfl⟩ := hVW hXV
      obtain ⟨a, b, c, rfl⟩ := isSu2_decomp hY
      have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
        by_contra h
        push Not at h
        rcases h with ⟨rfl, rfl, rfl⟩
        apply hXne
        simp [twist4_zero]
      have hconj : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, isSU2 A →
          ∀ Z, twist4 Z ∈ V → twist4 (A * Z * Aᴴ) ∈ V := by
        intro A hA Z hZ
        let U : Matrix.unitaryGroup (Fin 4) ℂ :=
          ⟨embed4 A, embed4_mem_unitaryGroup hA.1⟩
        have hUG : U ∈ G4 := ⟨A, hA, rfl⟩
        have := hVinv U hUG (twist4 Z) hZ
        simpa [U, embed4_conjTranspose, embed4_mul_twist4, twist4_mul_embed4] using this
      have hU1h : U1ᴴ = -U1 := e1_isSu2.1
      have hU2h : U2ᴴ = -U2 := e2_isSu2.1
      have hU3h : U3ᴴ = -U3 := e3_isSu2.1
      have hp1 : (1 / 2 : ℝ) • ((a • e1 + b • e2 + c • e3) +
          U1 * (a • e1 + b • e2 + c • e3) * U1ᴴ) = a • e1 := by
        rw [hU1h]
        ext i j; fin_cases i <;> fin_cases j <;>
          apply Complex.ext <;> simp [U1, e1, e2, e3, Complex.real_smul] <;> ring
      have hp2 : (1 / 2 : ℝ) • ((a • e1 + b • e2 + c • e3) +
          U2 * (a • e1 + b • e2 + c • e3) * U2ᴴ) = b • e2 := by
        rw [hU2h]
        ext i j; fin_cases i <;> fin_cases j <;>
          apply Complex.ext <;> simp [U2, e1, e2, e3, Complex.real_smul] <;> ring
      have hp3 : (1 / 2 : ℝ) • ((a • e1 + b • e2 + c • e3) +
          U3 * (a • e1 + b • e2 + c • e3) * U3ᴴ) = c • e3 := by
        rw [hU3h]
        ext i j; fin_cases i <;> fin_cases j <;>
          apply Complex.ext <;> simp [U3, e1, e2, e3, Complex.real_smul] <;> ring
      have hcyc1 : Ucyc * e1 * Ucycᴴ = e2 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Ucyc, e1, e2, Matrix.mul_apply, Fin.sum_univ_two] <;>
          apply Complex.ext <;> simp <;> norm_num
      have hcyc2 : Ucyc * e2 * Ucycᴴ = e3 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Ucyc, e2, e3, Matrix.mul_apply, Fin.sum_univ_two] <;>
          apply Complex.ext <;> simp <;> norm_num
      have hcyc3 : Ucyc * e3 * Ucycᴴ = e1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Ucyc, e3, e1, Matrix.mul_apply, Fin.sum_univ_two] <;>
          apply Complex.ext <;> simp <;> norm_num
      have h1in : twist4 (a • e1) ∈ V := by
        rw [← hp1, twist4_smul_real, twist4_add]
        exact V.smul_mem _ (V.add_mem hXV (hconj U1 U1_isSU2 _ hXV))
      have h2in : twist4 (b • e2) ∈ V := by
        rw [← hp2, twist4_smul_real, twist4_add]
        exact V.smul_mem _ (V.add_mem hXV (hconj U2 U2_isSU2 _ hXV))
      have h3in : twist4 (c • e3) ∈ V := by
        rw [← hp3, twist4_smul_real, twist4_add]
        exact V.smul_mem _ (V.add_mem hXV (hconj U3 U3_isSU2 _ hXV))
      have hall_basis : twist4 e1 ∈ V ∧ twist4 e2 ∈ V ∧ twist4 e3 ∈ V := by
        rcases habc with ha | hb | hc
        · have he1 : twist4 e1 ∈ V := by
            rw [twist4_smul_real] at h1in
            simpa [ha] using V.smul_mem a⁻¹ h1in
          have he2 : twist4 e2 ∈ V := hcyc1 ▸ hconj Ucyc Ucyc_isSU2 e1 he1
          have he3 : twist4 e3 ∈ V := hcyc2 ▸ hconj Ucyc Ucyc_isSU2 e2 he2
          exact ⟨he1, he2, he3⟩
        · have he2 : twist4 e2 ∈ V := by
            rw [twist4_smul_real] at h2in
            simpa [hb] using V.smul_mem b⁻¹ h2in
          have he3 : twist4 e3 ∈ V := hcyc2 ▸ hconj Ucyc Ucyc_isSU2 e2 he2
          have he1 : twist4 e1 ∈ V := hcyc3 ▸ hconj Ucyc Ucyc_isSU2 e3 he3
          exact ⟨he1, he2, he3⟩
        · have he3 : twist4 e3 ∈ V := by
            rw [twist4_smul_real] at h3in
            simpa [hc] using V.smul_mem c⁻¹ h3in
          have he1 : twist4 e1 ∈ V := hcyc3 ▸ hconj Ucyc Ucyc_isSU2 e3 he3
          have he2 : twist4 e2 ∈ V := hcyc1 ▸ hconj Ucyc Ucyc_isSU2 e1 he1
          exact ⟨he1, he2, he3⟩
      apply le_antisymm hVW
      rintro Z ⟨M, hM, rfl⟩
      obtain ⟨x, y, z, rfl⟩ := isSu2_decomp hM
      rw [twist4_add, twist4_add, twist4_smul_real, twist4_smul_real, twist4_smul_real]
      exact V.add_mem (V.add_mem (V.smul_mem x hall_basis.1) (V.smul_mem y hall_basis.2.1))
        (V.smul_mem z hall_basis.2.2)

-- Diagonal sign matrix for the G-module isomorphism g4 ≃ₗ[ℝ] W4
private def diagSign : Matrix (Fin 4) (Fin 4) ℂ :=
  twist4 1

private lemma diagSign_mul_embed4 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    diagSign * embed4 A = twist4 A := by
  rw [diagSign, twist4_mul_embed4, Matrix.one_mul]

private lemma diagSign_mul_twist4 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    diagSign * twist4 A = embed4 A := by
  simp only [diagSign, twist4, embed4, ← map_mul, ← Matrix.blockDiagonal_mul]
  congr 1
  congr 1
  funext k
  split_ifs <;> simp

private lemma conj_isSu2 {A Y : Matrix (Fin 2) (Fin 2) ℂ} (hA : isSU2 A) (hY : isSu2 Y) :
    isSu2 (A * Y * Aᴴ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hY.1, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have hAA : Aᴴ * A = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA.1
    rw [Matrix.trace_mul_cycle, hAA, Matrix.one_mul, hY.2]

end OMA.S_mo_454037_Proof

open OMA.S_mo_454037_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_454037.main := by
  refine ⟨4, G4, g4, ?_, ?_, G4_isConnected_and_isCompact.1, G4_isConnected_and_isCompact.2,
    g4_eq_lieAlgebra_of_G4, g4, W4, g4_isSimpleIdeal, ?_, ?_, ?_,
    W4_irreducible.1, W4_irreducible.2, ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    change (embed4 Y)ᴴ = -embed4 Y
    rw [embed4_conjTranspose, hY.1, embed4_neg]
  · rintro _ ⟨Y₁, h₁, rfl⟩ _ ⟨Y₂, h₂, rfl⟩
    refine ⟨Y₁ * Y₂ - Y₂ * Y₁, ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        h₁.1, h₂.1]
      simp
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · rw [embed4_sub, embed4_mul, embed4_mul]
  · rintro U ⟨A, hA, hUA⟩ _ ⟨Y, hY, rfl⟩
    refine ⟨A * Y * Aᴴ, conj_isSu2 hA hY, ?_⟩
    rw [hUA, embed4_conjTranspose, ← embed4_mul, ← embed4_mul]
  · rintro _ ⟨Y, hY, rfl⟩
    refine ⟨?_, ?_⟩
    · change (twist4 Y)ᴴ = -twist4 Y
      rw [twist4_conjTranspose, hY.1]
      ext x y
      obtain ⟨⟨i, k⟩, rfl⟩ := e4.surjective x
      obtain ⟨⟨j, l⟩, rfl⟩ := e4.surjective y
      simp only [Matrix.neg_apply, twist4_apply]
      split_ifs <;> ring
    · rintro _ ⟨Z, _, rfl⟩
      rw [trace_embed4_conjTranspose_mul_twist4, Complex.zero_re]
  · rintro U ⟨A, hA, hUA⟩ _ ⟨Y, hY, rfl⟩
    refine ⟨A * Y * Aᴴ, conj_isSu2 hA hY, ?_⟩
    rw [hUA, embed4_conjTranspose, embed4_mul_twist4, twist4_mul_embed4]
  · let φ : g4 ≃ₗ[ℝ] W4 :=
      { toFun := fun X => ⟨diagSign * X.1, by
          obtain ⟨Y, hY, hXY⟩ := X.2
          exact ⟨Y, hY, by rw [hXY, diagSign_mul_embed4]⟩⟩
        invFun := fun Z => ⟨diagSign * Z.1, by
          obtain ⟨Y, hY, hZY⟩ := Z.2
          exact ⟨Y, hY, by rw [hZY, diagSign_mul_twist4]⟩⟩
        map_add' := fun X₁ X₂ => Subtype.ext (Matrix.mul_add diagSign X₁.1 X₂.1)
        map_smul' := fun c X => Subtype.ext (by
          change diagSign * ((c : ℂ) • X.1) = (c : ℂ) • (diagSign * X.1)
          rw [Matrix.mul_smul])
        left_inv := fun X => Subtype.ext (by
          obtain ⟨Y, _, hXY⟩ := X.2
          simp [hXY, diagSign_mul_embed4, diagSign_mul_twist4])
        right_inv := fun Z => Subtype.ext (by
          obtain ⟨Y, _, hZY⟩ := Z.2
          simp [hZY, diagSign_mul_embed4, diagSign_mul_twist4]) }
    refine ⟨φ, ?_⟩
    rintro U ⟨A, _, hUA⟩ ⟨_, ⟨Y, _, rfl⟩⟩ ⟨_, ⟨Y', _, rfl⟩⟩ hY'
    change diagSign * embed4 Y' = U.1 * (diagSign * embed4 Y) * U.1ᴴ
    rw [diagSign_mul_embed4, diagSign_mul_embed4, hUA, embed4_conjTranspose,
      embed4_mul_twist4, twist4_mul_embed4]
    have hY'_eq : Y' = A * Y * Aᴴ := by
      apply embed4_injective
      simpa [hUA, embed4_conjTranspose, embed4_mul] using hY'
    rw [hY'_eq]
