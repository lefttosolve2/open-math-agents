import OMAStatements.S_mo_200917
import Mathlib

open scoped BigOperators Matrix
open OMA.S_mo_200917

namespace OMA_mo_200917_Proof

noncomputable section

abbrev Idx2 := Fin 2 ⊕ Fin 2
abbrev Mat4 := Matrix Idx2 Idx2 ℂ
abbrev J4 : Mat4 := Matrix.J (Fin 2) ℂ

/-! ### Section 1: Concrete CompactSp 2 subgroups and 4-factor decomposition -/

lemma J4_apply_inl_inl (i j : Fin 2) : J4 (Sum.inl i) (Sum.inl j) = 0 := by
  simp [J4, Matrix.J, Matrix.fromBlocks]

lemma J4_apply_inr_inr (i j : Fin 2) : J4 (Sum.inr i) (Sum.inr j) = 0 := by
  simp [J4, Matrix.J, Matrix.fromBlocks]

lemma J4_apply_inl_inr (i j : Fin 2) : J4 (Sum.inl i) (Sum.inr j) = -(if i = j then 1 else 0) := by
  simp [J4, Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

lemma J4_apply_inr_inl (i j : Fin 2) : J4 (Sum.inr i) (Sum.inl j) = (if i = j then 1 else 0) := by
  simp [J4, Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

lemma J4_mul_J4 : J4 * J4 = -1 := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl]

lemma J4_transpose : J4ᵀ = -J4 := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl]

lemma J4_map_star : J4.map star = J4 := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl]

lemma mat_mul_eq_one_comm {A B : Mat4} (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hunit : IsUnit A.det := ⟨⟨A.det, B.det, hdet, mul_comm A.det B.det ▸ hdet⟩, rfl⟩
  have hinv' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hBeq : B = A⁻¹ := by
    calc B = 1 * B := (one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [hinv']
      _ = A⁻¹ * (A * B) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [h, mul_one]
  rw [hBeq, hinv']

lemma transpose_mem_symplectic {A : Mat4} (hsp : A * J4 * Aᵀ = J4) :
    Aᵀ * J4 * A = J4 := by
  have h1 : (-J4 * A * J4) * Aᵀ = 1 := by
    calc (-J4 * A * J4) * Aᵀ = -J4 * (A * J4 * Aᵀ) := by simp [Matrix.mul_assoc]
      _ = -J4 * J4 := by rw [hsp]
      _ = -(J4 * J4) := by simp
      _ = 1 := by rw [J4_mul_J4, neg_neg]
  have h2 : Aᵀ * (-J4 * A * J4) = 1 := mat_mul_eq_one_comm h1
  calc Aᵀ * J4 * A = Aᵀ * (-J4 * A * J4) * J4 := by
        simp only [Matrix.mul_assoc, neg_mul, mul_neg]
        rw [J4_mul_J4]; simp
    _ = 1 * J4 := by rw [h2]
    _ = J4 := one_mul _

lemma star_mem_symplectic_unitary {A : Mat4}
    (hsp : A * J4 * Aᵀ = J4) (hu : A * star A = 1) :
    star A * J4 * (star A)ᵀ = J4 ∧ star A * star (star A) = 1 := by
  have hu' : star A * A = 1 := mat_mul_eq_one_comm hu
  have hAt : Aᵀ * J4 * A = J4 := transpose_mem_symplectic hsp
  have hstar_sp : star A * J4 * (star A)ᵀ = J4 := by
    have hmap := congrArg (Matrix.map · star) hAt
    have h1 : (Aᵀ * J4 * A).map star = star A * J4 * (star A)ᵀ := by
      ext a b
      simp only [Matrix.map_apply, Matrix.mul_apply, Complex.star_def, map_sum, map_mul,
        Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.star_eq_conjTranspose]
      apply Finset.sum_congr rfl; intro k _
      congr 1
      apply Finset.sum_congr rfl; intro l _
      have hj : (starRingEnd ℂ) (J4 l k) = J4 l k := by
        have := congrFun (congrFun J4_map_star l) k
        simpa [Matrix.map_apply, Complex.star_def] using this
      rw [hj]
    rw [h1, J4_map_star] at hmap
    exact hmap
  exact ⟨hstar_sp, by simpa using hu'⟩

def mkSp2 (A : Mat4) (hsp : A * J4 * Aᵀ = J4) (hu : A * star A = 1) : CompactSp 2 :=
  let hst := star_mem_symplectic_unitary hsp hu
  ⟨⟨A, ⟨hsp, Matrix.mem_unitaryGroup_iff.mpr hu⟩⟩,
    ⟨star A, ⟨hst.1, Matrix.mem_unitaryGroup_iff.mpr hst.2⟩⟩,
    by apply Subtype.ext; exact hu,
    by apply Subtype.ext; exact mat_mul_eq_one_comm hu⟩

@[simp] lemma matrixOf_mkSp2 (A : Mat4) (hsp : A * J4 * Aᵀ = J4) (hu : A * star A = 1) :
    matrixOf (mkSp2 A hsp hu) = A := rfl

lemma matrixOf_one : matrixOf (1 : CompactSp 2) = 1 := rfl

lemma matrixOf_mul (g₁ g₂ : CompactSp 2) :
    matrixOf (g₁ * g₂) = matrixOf g₁ * matrixOf g₂ := rfl

lemma matrixOf_symplectic (g : CompactSp 2) :
    matrixOf g * J4 * (matrixOf g)ᵀ = J4 := g.val.property.1

lemma matrixOf_unitary (g : CompactSp 2) :
    matrixOf g * star (matrixOf g) = 1 := Matrix.mem_unitaryGroup_iff.mp g.val.property.2

lemma matrixOf_unitary' (g : CompactSp 2) :
    star (matrixOf g) * matrixOf g = 1 :=
  mat_mul_eq_one_comm (matrixOf_unitary g)

lemma matrixOf_inv (g : CompactSp 2) :
    matrixOf g⁻¹ = star (matrixOf g) := by
  have h1 : matrixOf g * matrixOf g⁻¹ = 1 := by
    rw [← matrixOf_mul, mul_inv_cancel, matrixOf_one]
  calc matrixOf g⁻¹ = (star (matrixOf g) * matrixOf g) * matrixOf g⁻¹ := by
        rw [matrixOf_unitary', one_mul]
    _ = star (matrixOf g) * (matrixOf g * matrixOf g⁻¹) := by rw [Matrix.mul_assoc]
    _ = star (matrixOf g) := by rw [h1, mul_one]

lemma ext_matrixOf {g₁ g₂ : CompactSp 2} (h : matrixOf g₁ = matrixOf g₂) : g₁ = g₂ := by
  apply Units.ext
  apply Subtype.ext
  exact h

lemma matrixOf_comm_J4_star (g : CompactSp 2) :
    matrixOf g * J4 = J4 * (matrixOf g).map star := by
  have hAt_st : (matrixOf g)ᵀ * (matrixOf g).map star = 1 := by
    have hu' := congrArg Matrix.transpose (matrixOf_unitary' g)
    rw [Matrix.transpose_mul, Matrix.transpose_one] at hu'
    have hst : (star (matrixOf g))ᵀ = (matrixOf g).map star := by
      ext a b; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rwa [hst] at hu'
  calc matrixOf g * J4 = matrixOf g * J4 * ((matrixOf g)ᵀ * (matrixOf g).map star) := by
        rw [hAt_st, mul_one]
    _ = (matrixOf g * J4 * (matrixOf g)ᵀ) * (matrixOf g).map star := by
        simp only [Matrix.mul_assoc]
    _ = J4 * (matrixOf g).map star := by rw [matrixOf_symplectic g]

/-! #### Explicit subgroups: embT, embSU1, embSU2, R1, R2, embSO2 -/

lemma circle_mul_star (t : Circle) : (t : ℂ) * star (t : ℂ) = 1 := by
  have h1 : (t : ℂ) * ((t⁻¹ : Circle) : ℂ) = 1 := by
    exact_mod_cast congrArg Subtype.val (mul_inv_cancel t)
  rwa [Circle.coe_inv_eq_conj] at h1

lemma circle_star_eq_inv (t : Circle) : star (t : ℂ) = ((t⁻¹ : Circle) : ℂ) :=
  (Circle.coe_inv_eq_conj t).symm

lemma circle_coe_inv (z : Circle) : ((z⁻¹ : Circle) : ℂ) = (z : ℂ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by exact_mod_cast congrArg Subtype.val (mul_inv_cancel z))

def embT (t₀ t₁ : Circle) : CompactSp 2 :=
  mkSp2 (torusDiagonal ![t₀, t₁])
    (by
      ext a b
      rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [torusDiagonal, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl,
          ← circle_star_eq_inv, circle_mul_star, mul_comm])
    (by
      have hcm : ∀ t : Circle, (t : ℂ) * (starRingEnd ℂ) (t : ℂ) = 1 := fun t => by
        simpa [Complex.star_def] using circle_mul_star t
      have hcm_inv : ∀ t : Circle, (t : ℂ)⁻¹ * ((starRingEnd ℂ) (t : ℂ))⁻¹ = 1 := fun t => by
        rw [← mul_inv, hcm t, inv_one]
      ext a b
      rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [torusDiagonal, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hcm, hcm_inv])

@[simp] lemma matrixOf_embT (t₀ t₁ : Circle) :
    matrixOf (embT t₀ t₁) = torusDiagonal ![t₀, t₁] := rfl

lemma embT_mul (s₀ s₁ t₀ t₁ : Circle) :
    embT s₀ s₁ * embT t₀ t₁ = embT (s₀ * t₀) (s₁ * t₁) := by
  apply ext_matrixOf
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matrixOf_mul, torusDiagonal, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      mul_inv] <;> ring

lemma embT_one : embT 1 1 = 1 := by
  apply ext_matrixOf
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matrixOf_one, torusDiagonal]

lemma embT_inv (t₀ t₁ : Circle) : (embT t₀ t₁)⁻¹ = embT t₀⁻¹ t₁⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [embT_mul, mul_inv_cancel, mul_inv_cancel, embT_one]

def matSU1 (a b : ℂ) : Mat4 :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl 0, Sum.inl 0 => a
    | Sum.inl 0, Sum.inr 0 => -star b
    | Sum.inr 0, Sum.inl 0 => b
    | Sum.inr 0, Sum.inr 0 => star a
    | Sum.inl 1, Sum.inl 1 => 1
    | Sum.inr 1, Sum.inr 1 => 1
    | _, _ => 0

def embSU1 (a b : ℂ) (h : a * star a + b * star b = 1) : CompactSp 2 :=
  mkSp2 (matSU1 a b)
    (by
      simp only [Complex.star_def] at h
      have ha : a * (starRingEnd ℂ) a = 1 - b * (starRingEnd ℂ) b := by linear_combination h
      ext r c
      rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [matSU1, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl]
      all_goals (try simp only [mul_comm ((starRingEnd ℂ) a) a, mul_comm ((starRingEnd ℂ) b) b, ha])
      all_goals ring)
    (by
      simp only [Complex.star_def] at h
      have ha : a * (starRingEnd ℂ) a = 1 - b * (starRingEnd ℂ) b := by linear_combination h
      ext r c
      rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [matSU1, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      all_goals (try simp only [mul_comm ((starRingEnd ℂ) a) a, mul_comm ((starRingEnd ℂ) b) b, ha])
      all_goals ring)

def matSU2 (a b : ℂ) : Mat4 :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl 0, Sum.inl 0 => 1
    | Sum.inr 0, Sum.inr 0 => 1
    | Sum.inl 1, Sum.inl 1 => a
    | Sum.inl 1, Sum.inr 1 => -star b
    | Sum.inr 1, Sum.inl 1 => b
    | Sum.inr 1, Sum.inr 1 => star a
    | _, _ => 0

def embSU2 (a b : ℂ) (h : a * star a + b * star b = 1) : CompactSp 2 :=
  mkSp2 (matSU2 a b)
    (by
      simp only [Complex.star_def] at h
      have ha : a * (starRingEnd ℂ) a = 1 - b * (starRingEnd ℂ) b := by linear_combination h
      ext r c
      rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [matSU2, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl]
      all_goals (try simp only [mul_comm ((starRingEnd ℂ) a) a, mul_comm ((starRingEnd ℂ) b) b, ha])
      all_goals ring)
    (by
      simp only [Complex.star_def] at h
      have ha : a * (starRingEnd ℂ) a = 1 - b * (starRingEnd ℂ) b := by linear_combination h
      ext r c
      rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [matSU2, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      all_goals (try simp only [mul_comm ((starRingEnd ℂ) a) a, mul_comm ((starRingEnd ℂ) b) b, ha])
      all_goals ring)

lemma cos_sin_unit (θ : ℝ) :
    ((Real.cos θ : ℂ) * star (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * star (Real.sin θ : ℂ)) = 1 := by
  simp only [Complex.star_def, Complex.conj_ofReal]
  norm_cast
  have := Real.cos_sq_add_sin_sq θ
  linarith [sq (Real.cos θ), sq (Real.sin θ)]

def R1 (θ : ℝ) : CompactSp 2 := embSU1 (Real.cos θ) (Real.sin θ) (cos_sin_unit θ)
def R2 (θ : ℝ) : CompactSp 2 := embSU2 (Real.cos θ) (Real.sin θ) (cos_sin_unit θ)

def matSO2 (θ : ℝ) : Mat4 :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl 0, Sum.inl 0 => (Real.cos θ : ℂ)
    | Sum.inl 0, Sum.inl 1 => -(Real.sin θ : ℂ)
    | Sum.inl 1, Sum.inl 0 => (Real.sin θ : ℂ)
    | Sum.inl 1, Sum.inl 1 => (Real.cos θ : ℂ)
    | Sum.inr 0, Sum.inr 0 => (Real.cos θ : ℂ)
    | Sum.inr 0, Sum.inr 1 => -(Real.sin θ : ℂ)
    | Sum.inr 1, Sum.inr 0 => (Real.sin θ : ℂ)
    | Sum.inr 1, Sum.inr 1 => (Real.cos θ : ℂ)
    | _, _ => 0

def embSO2 (θ : ℝ) : CompactSp 2 :=
  mkSp2 (matSO2 θ)
    (by
      have hcs : (Real.cos θ : ℂ) ^ 2 = 1 - (Real.sin θ : ℂ) ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ
        exact_mod_cast (by linarith : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2)
      have hcs2 : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 - (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
        rw [← sq, ← sq]; exact hcs
      ext r c
      rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, matSO2, Matrix.mul_apply,
          Fintype.sum_sum_type, Fin.sum_univ_two,
          J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl]
      all_goals (try simp only [hcs, hcs2])
      all_goals ring)
    (by
      have hcs : (Real.cos θ : ℂ) ^ 2 = 1 - (Real.sin θ : ℂ) ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ
        exact_mod_cast (by linarith : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2)
      have hcs2 : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 - (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
        rw [← sq, ← sq]; exact hcs
      ext r c
      rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, matSO2, Matrix.mul_apply,
          Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.conj_ofReal]
      all_goals (try simp only [hcs, hcs2])
      all_goals ring)

def w0 : CompactSp 2 := R1 (Real.pi / 2)
def w1 : CompactSp 2 := R2 (Real.pi / 2)
def s1 : CompactSp 2 := embSO2 (Real.pi / 2)

lemma R1_add (θ φ : ℝ) : R1 (θ + φ) = R1 θ * R1 φ := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, R1, embSU1, matSU1, matrixOf_mul,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma R2_add (θ φ : ℝ) : R2 (θ + φ) = R2 θ * R2 φ := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, R2, embSU2, matSU2, matrixOf_mul,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma embSO2_add (θ φ : ℝ) : embSO2 (θ + φ) = embSO2 θ * embSO2 φ := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, embSO2, matSO2, matrixOf_mul,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma R1_zero : R1 0 = 1 := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [R1, embSU1, matSU1, matrixOf_one]

lemma R2_zero : R2 0 = 1 := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [R2, embSU2, matSU2, matrixOf_one]

lemma embSO2_zero : embSO2 0 = 1 := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [embSO2, matSO2, matrixOf_one]

lemma R1_neg (θ : ℝ) : R1 (-θ) = (R1 θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← R1_add, neg_add_cancel, R1_zero]

lemma R2_neg (θ : ℝ) : R2 (-θ) = (R2 θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← R2_add, neg_add_cancel, R2_zero]

lemma embSO2_neg (θ : ℝ) : embSO2 (-θ) = (embSO2 θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← embSO2_add, neg_add_cancel, embSO2_zero]

lemma R1_pi : R1 Real.pi = embT (-1) 1 := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [R1, embSU1, matSU1, embT, torusDiagonal]

lemma R2_pi : R2 Real.pi = embT 1 (-1) := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [R2, embSU2, matSU2, embT, torusDiagonal]

lemma embSO2_pi : embSO2 Real.pi = embT (-1) (-1) := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [embSO2, matSO2, embT, torusDiagonal]

lemma w0_sq : w0 * w0 = embT (-1) 1 := by
  rw [w0, ← R1_add, add_halves, R1_pi]

lemma w1_sq : w1 * w1 = embT 1 (-1) := by
  rw [w1, ← R2_add, add_halves, R2_pi]

lemma s1_sq : s1 * s1 = embT (-1) (-1) := by
  rw [s1, ← embSO2_add, add_halves, embSO2_pi]

lemma s1_mul_w0 : s1 * w0 = w1 * s1 := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [s1, w0, w1, embSO2, matSO2, R1, R2, embSU1, embSU2, matSU1, matSU2,
      matrixOf_mul, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

lemma w0_conj_embT (t₀ t₁ : Circle) : w0 * embT t₀ t₁ * w0⁻¹ = embT t₀⁻¹ t₁ := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [w0, R1, embSU1, matSU1, embT, torusDiagonal, matrixOf_mul, matrixOf_inv,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ← circle_star_eq_inv]

lemma w1_conj_embT (t₀ t₁ : Circle) : w1 * embT t₀ t₁ * w1⁻¹ = embT t₀ t₁⁻¹ := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [w1, R2, embSU2, matSU2, embT, torusDiagonal, matrixOf_mul, matrixOf_inv,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ← circle_star_eq_inv]

lemma s1_conj_embT (t₀ t₁ : Circle) : s1 * embT t₀ t₁ * s1⁻¹ = embT t₁ t₀ := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [s1, embSO2, matSO2, embT, torusDiagonal, matrixOf_mul, matrixOf_inv,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ← circle_star_eq_inv]

lemma half_unit :
    ((1 / (Real.sqrt 2 : ℂ)) * star (1 / (Real.sqrt 2 : ℂ)) +
      (-Complex.I / (Real.sqrt 2 : ℂ)) * star (-Complex.I / (Real.sqrt 2 : ℂ))) = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0; rw [h0] at h2; norm_num at h2
  simp only [map_div₀, map_one, map_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  field_simp [hne]
  ring_nf
  simp only [h2, Complex.I_sq]
  ring

def C1 : CompactSp 2 := embSU1 (1 / Real.sqrt 2) (-Complex.I / Real.sqrt 2) half_unit
def C2 : CompactSp 2 := embSU2 (1 / Real.sqrt 2) (-Complex.I / Real.sqrt 2) half_unit

def matCU : Mat4 :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl 0, Sum.inl 0 => 1 / (Real.sqrt 2 : ℂ)
    | Sum.inl 0, Sum.inl 1 => -Complex.I / (Real.sqrt 2 : ℂ)
    | Sum.inl 1, Sum.inl 0 => -Complex.I / (Real.sqrt 2 : ℂ)
    | Sum.inl 1, Sum.inl 1 => 1 / (Real.sqrt 2 : ℂ)
    | Sum.inr 0, Sum.inr 0 => 1 / (Real.sqrt 2 : ℂ)
    | Sum.inr 0, Sum.inr 1 => Complex.I / (Real.sqrt 2 : ℂ)
    | Sum.inr 1, Sum.inr 0 => Complex.I / (Real.sqrt 2 : ℂ)
    | Sum.inr 1, Sum.inr 1 => 1 / (Real.sqrt 2 : ℂ)
    | _, _ => 0

lemma inv_sqrt2_mul_self : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
  rw [← mul_inv, show (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 by
    norm_cast; exact Real.mul_self_sqrt (by norm_num), one_div]

lemma matCU_symplectic : matCU * J4 * matCUᵀ = J4 := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [sq]; exact inv_sqrt2_mul_self
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matCU, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl, div_eq_mul_inv]
  all_goals (try ring_nf)
  all_goals (try simp only [hs, Complex.I_sq])
  all_goals norm_num

lemma matCU_unitary : matCU * star matCU = 1 := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [sq]; exact inv_sqrt2_mul_self
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matCU, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.conj_I, Complex.conj_ofReal, div_eq_mul_inv]
  all_goals (try ring_nf)
  all_goals (try simp only [hs, Complex.I_sq])
  all_goals norm_num

def CU : CompactSp 2 := mkSp2 matCU matCU_symplectic matCU_unitary

lemma C1_comm_embT (t₁ : Circle) : C1 * embT 1 t₁ = embT 1 t₁ * C1 := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [C1, embSU1, matSU1, embT, torusDiagonal, matrixOf_mul, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]

lemma C2_comm_embT (t₀ : Circle) : C2 * embT t₀ 1 = embT t₀ 1 * C2 := by
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [C2, embSU2, matSU2, embT, torusDiagonal, matrixOf_mul, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]

lemma C1_conj_diag (θ : ℝ) : C1 * embT (Circle.exp θ) 1 * C1⁻¹ = R1 θ := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [sq]; exact inv_sqrt2_mul_self
  have hexp_pos : (Circle.exp θ : ℂ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : ((Circle.exp θ)⁻¹ : Circle) = ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I : ℂ) := by
    rw [Circle.coe_inv_eq_conj, hexp_pos]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hexp_inv1 : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [← hexp_pos, ← circle_coe_inv, hexp_neg]
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, C1, R1, embSU1, matSU1, embT, torusDiagonal,
      matrixOf_mul, matrixOf_inv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hexp_pos, hexp_neg, hexp_inv1,
      Complex.conj_ofReal, div_eq_mul_inv]
  all_goals (try ring_nf)
  all_goals (try simp only [hs, Complex.I_sq, Complex.I_pow_three])
  all_goals ring

lemma C2_conj_diag (θ : ℝ) : C2 * embT 1 (Circle.exp θ) * C2⁻¹ = R2 θ := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [sq]; exact inv_sqrt2_mul_self
  have hexp_pos : (Circle.exp θ : ℂ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : ((Circle.exp θ)⁻¹ : Circle) = ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I : ℂ) := by
    rw [Circle.coe_inv_eq_conj, hexp_pos]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hexp_inv1 : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [← hexp_pos, ← circle_coe_inv, hexp_neg]
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, C2, R2, embSU2, matSU2, embT, torusDiagonal,
      matrixOf_mul, matrixOf_inv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hexp_pos, hexp_neg, hexp_inv1,
      Complex.conj_ofReal, div_eq_mul_inv]
  all_goals (try ring_nf)
  all_goals (try simp only [hs, Complex.I_sq, Complex.I_pow_three])
  all_goals ring

lemma CU_conj_diag (θ : ℝ) : CU * embT (Circle.exp θ) (Circle.exp θ)⁻¹ * CU⁻¹ = embSO2 θ := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [sq]; exact inv_sqrt2_mul_self
  have hexp_pos : (Circle.exp θ : ℂ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : ((Circle.exp θ)⁻¹ : Circle) = ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I : ℂ) := by
    rw [Circle.coe_inv_eq_conj, hexp_pos]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hexp_inv1 : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [← hexp_pos, ← circle_coe_inv, hexp_neg]
  have hexp_inv2 : ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)⁻¹ =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [← hexp_neg, circle_coe_inv, inv_inv, hexp_pos]
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, CU, matCU, embSO2, matSO2, embT, torusDiagonal,
      matrixOf_mul, matrixOf_inv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hexp_pos, hexp_neg, hexp_inv1,
      hexp_inv2, Complex.conj_ofReal, div_eq_mul_inv]
  all_goals (try ring_nf)
  all_goals (try simp only [hs, Complex.I_sq, Complex.I_pow_three])
  all_goals ring

/-! #### Euler decomposition for embSU1, embSU2 and 4-factor generation of CompactSp 2 -/

lemma circle_exp_surjective (z : Circle) : ∃ α : ℝ, Circle.exp α = z := by
  refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
  rw [Circle.coe_exp]
  have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
  exact h1

lemma complex_polar_unit (z : ℂ) : ∃ α : ℝ, z = (‖z‖ : ℂ) * (Circle.exp α : ℂ) := by
  by_cases hz : z = 0
  · subst hz; exact ⟨0, by simp⟩
  · refine ⟨Complex.arg z, ?_⟩
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

lemma embSU1_euler (a b : ℂ) (h : a * star a + b * star b = 1) :
    ∃ (s t : Circle) (θ : ℝ), embSU1 a b h = embT s 1 * R1 θ * embT t 1 := by
  obtain ⟨α, hα⟩ := complex_polar_unit a
  obtain ⟨β, hβ⟩ := complex_polar_unit b
  have hnorm_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h1 : a * star a = (‖a‖ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have h2 : b * star b = (‖b‖ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    rw [h1, h2] at h
    exact_mod_cast h
  have ha_le1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  have ha_ge : -1 ≤ ‖a‖ := by linarith [norm_nonneg a]
  let θ : ℝ := Real.arccos ‖a‖
  have hcos : Real.cos θ = ‖a‖ := Real.cos_arccos ha_ge ha_le1
  have hsin : Real.sin θ = ‖b‖ := by
    rw [Real.sin_arccos]
    have hsq : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (norm_nonneg b)]
  let s : Circle := Circle.exp ((α - β) / 2)
  let t : Circle := Circle.exp ((α + β) / 2)
  refine ⟨s, t, θ, ?_⟩
  have hst : (s : ℂ) * (t : ℂ) = (Circle.exp α : ℂ) := by
    have : s * t = Circle.exp α := by
      simp only [s, t, ← Circle.exp_add]; congr 1; ring
    exact_mod_cast congrArg Subtype.val this
  have hsit : (s : ℂ)⁻¹ * (t : ℂ) = (Circle.exp β : ℂ) := by
    rw [← circle_coe_inv]
    have : s⁻¹ * t = Circle.exp β := by
      simp only [s, t, ← Circle.exp_neg, ← Circle.exp_add]; congr 1; ring
    exact_mod_cast congrArg Subtype.val this
  have hsti : (s : ℂ) * (t : ℂ)⁻¹ = (starRingEnd ℂ) (Circle.exp β : ℂ) := by
    rw [← circle_coe_inv, ← Circle.coe_inv_eq_conj]
    have : s * t⁻¹ = (Circle.exp β)⁻¹ := by
      simp only [s, t, ← Circle.exp_neg, ← Circle.exp_add]; congr 1; ring
    exact_mod_cast congrArg Subtype.val this
  have hsiti : (s : ℂ)⁻¹ * (t : ℂ)⁻¹ = (starRingEnd ℂ) (Circle.exp α : ℂ) := by
    rw [← circle_coe_inv, ← circle_coe_inv, ← Circle.coe_inv_eq_conj]
    have : s⁻¹ * t⁻¹ = (Circle.exp α)⁻¹ := by
      simp only [s, t, ← Circle.exp_neg, ← Circle.exp_add]; congr 1; ring
    exact_mod_cast congrArg Subtype.val this
  have ha_star : (starRingEnd ℂ) a = (‖a‖ : ℂ) * (starRingEnd ℂ) (Circle.exp α : ℂ) := by
    conv_lhs => rw [hα]
    simp only [map_mul, Complex.conj_ofReal]
  have hb_star : (starRingEnd ℂ) b = (‖b‖ : ℂ) * (starRingEnd ℂ) (Circle.exp β : ℂ) := by
    conv_lhs => rw [hβ]
    simp only [map_mul, Complex.conj_ofReal]
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, embSU1, matSU1, R1, embT, torusDiagonal,
      matrixOf_mul, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hcos, hsin,
      circle_coe_inv]
  · calc a = (‖a‖ : ℂ) * (Circle.exp α : ℂ) := hα
      _ = (‖a‖ : ℂ) * ((s : ℂ) * (t : ℂ)) := by rw [← hst]
      _ = _ := by ring
  · calc (starRingEnd ℂ) b = (‖b‖ : ℂ) * (starRingEnd ℂ) (Circle.exp β : ℂ) := hb_star
      _ = (‖b‖ : ℂ) * ((s : ℂ) * (t : ℂ)⁻¹) := by rw [← hsti]
      _ = _ := by ring
  · calc b = (‖b‖ : ℂ) * (Circle.exp β : ℂ) := hβ
      _ = (‖b‖ : ℂ) * ((s : ℂ)⁻¹ * (t : ℂ)) := by rw [← hsit]
      _ = _ := by ring
  · calc (starRingEnd ℂ) a = (‖a‖ : ℂ) * (starRingEnd ℂ) (Circle.exp α : ℂ) := ha_star
      _ = (‖a‖ : ℂ) * ((s : ℂ)⁻¹ * (t : ℂ)⁻¹) := by rw [← hsiti]
      _ = _ := by ring

lemma embSU2_euler (a b : ℂ) (h : a * star a + b * star b = 1) :
    ∃ (s t : Circle) (θ : ℝ), embSU2 a b h = embT 1 s * R2 θ * embT 1 t := by
  obtain ⟨α, hα⟩ := complex_polar_unit a
  obtain ⟨β, hβ⟩ := complex_polar_unit b
  have hnorm_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h1 : a * star a = (‖a‖ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have h2 : b * star b = (‖b‖ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    rw [h1, h2] at h
    exact_mod_cast h
  have ha_le1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  have ha_ge : -1 ≤ ‖a‖ := by linarith [norm_nonneg a]
  let θ : ℝ := Real.arccos ‖a‖
  have hcos : Real.cos θ = ‖a‖ := Real.cos_arccos ha_ge ha_le1
  have hsin : Real.sin θ = ‖b‖ := by
    rw [Real.sin_arccos]
    have hsq : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (norm_nonneg b)]
  let s : Circle := Circle.exp ((α - β) / 2)
  let t : Circle := Circle.exp ((α + β) / 2)
  refine ⟨s, t, θ, ?_⟩
  have hst : (s : ℂ) * (t : ℂ) = (Circle.exp α : ℂ) := by
    have : s * t = Circle.exp α := by
      simp only [s, t, ← Circle.exp_add]; congr 1; ring
    exact_mod_cast congrArg Subtype.val this
  have hsit : (s : ℂ)⁻¹ * (t : ℂ) = (Circle.exp β : ℂ) := by
    rw [← circle_coe_inv]
    have : s⁻¹ * t = Circle.exp β := by
      simp only [s, t, ← Circle.exp_neg, ← Circle.exp_add]; congr 1; ring
    exact_mod_cast congrArg Subtype.val this
  have hsti : (s : ℂ) * (t : ℂ)⁻¹ = (starRingEnd ℂ) (Circle.exp β : ℂ) := by
    rw [← circle_coe_inv, ← Circle.coe_inv_eq_conj]
    have : s * t⁻¹ = (Circle.exp β)⁻¹ := by
      simp only [s, t, ← Circle.exp_neg, ← Circle.exp_add]; congr 1; ring
    exact_mod_cast congrArg Subtype.val this
  have hsiti : (s : ℂ)⁻¹ * (t : ℂ)⁻¹ = (starRingEnd ℂ) (Circle.exp α : ℂ) := by
    rw [← circle_coe_inv, ← circle_coe_inv, ← Circle.coe_inv_eq_conj]
    have : s⁻¹ * t⁻¹ = (Circle.exp α)⁻¹ := by
      simp only [s, t, ← Circle.exp_neg, ← Circle.exp_add]; congr 1; ring
    exact_mod_cast congrArg Subtype.val this
  have ha_star : (starRingEnd ℂ) a = (‖a‖ : ℂ) * (starRingEnd ℂ) (Circle.exp α : ℂ) := by
    conv_lhs => rw [hα]
    simp only [map_mul, Complex.conj_ofReal]
  have hb_star : (starRingEnd ℂ) b = (‖b‖ : ℂ) * (starRingEnd ℂ) (Circle.exp β : ℂ) := by
    conv_lhs => rw [hβ]
    simp only [map_mul, Complex.conj_ofReal]
  apply ext_matrixOf
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, embSU2, matSU2, R2, embT, torusDiagonal,
      matrixOf_mul, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hcos, hsin,
      circle_coe_inv]
  · calc a = (‖a‖ : ℂ) * (Circle.exp α : ℂ) := hα
      _ = (‖a‖ : ℂ) * ((s : ℂ) * (t : ℂ)) := by rw [← hst]
      _ = _ := by ring
  · calc (starRingEnd ℂ) b = (‖b‖ : ℂ) * (starRingEnd ℂ) (Circle.exp β : ℂ) := hb_star
      _ = (‖b‖ : ℂ) * ((s : ℂ) * (t : ℂ)⁻¹) := by rw [← hsti]
      _ = _ := by ring
  · calc b = (‖b‖ : ℂ) * (Circle.exp β : ℂ) := hβ
      _ = (‖b‖ : ℂ) * ((s : ℂ)⁻¹ * (t : ℂ)) := by rw [← hsit]
      _ = _ := by ring
  · calc (starRingEnd ℂ) a = (‖a‖ : ℂ) * (starRingEnd ℂ) (Circle.exp α : ℂ) := ha_star
      _ = (‖a‖ : ℂ) * ((s : ℂ)⁻¹ * (t : ℂ)⁻¹) := by rw [← hsiti]
      _ = _ := by ring

def Ggen : Subgroup (CompactSp 2) :=
  Subgroup.closure
    (Set.range (fun p : Circle × Circle => embT p.1 p.2) ∪
      Set.range R1 ∪ Set.range R2 ∪ Set.range embSO2)

lemma embT_mem_Ggen (t₀ t₁ : Circle) : embT t₀ t₁ ∈ Ggen :=
  Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨(t₀, t₁), rfl⟩)))

lemma R1_mem_Ggen (θ : ℝ) : R1 θ ∈ Ggen :=
  Subgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨θ, rfl⟩)))

lemma R2_mem_Ggen (θ : ℝ) : R2 θ ∈ Ggen :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨θ, rfl⟩))

lemma embSO2_mem_Ggen (θ : ℝ) : embSO2 θ ∈ Ggen :=
  Subgroup.subset_closure (Or.inr ⟨θ, rfl⟩)

lemma embSU1_mem_Ggen (a b : ℂ) (h : a * star a + b * star b = 1) : embSU1 a b h ∈ Ggen := by
  obtain ⟨s, t, θ, heq⟩ := embSU1_euler a b h
  rw [heq]
  exact Ggen.mul_mem (Ggen.mul_mem (embT_mem_Ggen s 1) (R1_mem_Ggen θ)) (embT_mem_Ggen t 1)

lemma embSU2_mem_Ggen (a b : ℂ) (h : a * star a + b * star b = 1) : embSU2 a b h ∈ Ggen := by
  obtain ⟨s, t, θ, heq⟩ := embSU2_euler a b h
  rw [heq]
  exact Ggen.mul_mem (Ggen.mul_mem (embT_mem_Ggen 1 s) (R2_mem_Ggen θ)) (embT_mem_Ggen 1 t)

lemma kill_pair_unit (x y : ℂ) :
    ∃ (a b : ℂ) (h : a * star a + b * star b = 1) (r : ℝ),
      0 ≤ r ∧ a * x - star b * y = (r : ℂ) ∧ b * x + star a * y = 0 := by
  let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hr0 : r = 0
  · have hxy0 : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2)
      change r ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 at hsq
      rw [hr0] at hsq; linarith
    have hx0 : x = 0 := by
      have : ‖x‖ = 0 := by nlinarith [norm_nonneg x, norm_nonneg y]
      exact norm_eq_zero.mp this
    have hy0 : y = 0 := by
      have : ‖y‖ = 0 := by nlinarith [norm_nonneg x, norm_nonneg y]
      exact norm_eq_zero.mp this
    refine ⟨1, 0, by simp, 0, le_refl 0, by simp [hx0, hy0], by simp [hx0, hy0]⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    have hrC_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hr_sq : (r : ℂ) * (r : ℂ) = x * star x + y * star y := by
      have h1 : x * star x = (‖x‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      have h2 : y * star y = (‖y‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      rw [h1, h2]
      norm_cast
      exact Real.mul_self_sqrt (by positivity)
    let a : ℂ := star x / (r : ℂ)
    let b : ℂ := -y / (r : ℂ)
    have hab : a * star a + b * star b = 1 := by
      simp only [a, b, map_div₀, map_neg, Complex.star_def, Complex.conj_ofReal,
        starRingEnd_self_apply]
      field_simp [hrC_ne]
      simp only [Complex.star_def] at hr_sq
      linear_combination -hr_sq
    refine ⟨a, b, hab, r, hr_nn, ?_, ?_⟩
    · simp only [a, b, map_div₀, map_neg, Complex.star_def, Complex.conj_ofReal,
        starRingEnd_self_apply]
      field_simp [hrC_ne]
      simp only [Complex.star_def] at hr_sq
      linear_combination -hr_sq
    · simp only [a, b, map_div₀, Complex.star_def, Complex.conj_ofReal,
        starRingEnd_self_apply]
      field_simp [hrC_ne]; ring

lemma sp2_eq_embSU2_of_fix_inl0 (g : CompactSp 2)
    (hcol : ∀ r : Idx2, matrixOf g r (Sum.inl 0) = if r = Sum.inl 0 then 1 else 0) :
    ∃ (a b : ℂ) (h : a * star a + b * star b = 1), g = embSU2 a b h := by
  set M := matrixOf g with hM
  have hrow0 : ∀ c : Idx2, M (Sum.inl 0) c = if c = Sum.inl 0 then 1 else 0 := by
    have hu := congrFun (congrFun (matrixOf_unitary g) (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply_eq, ← hM] at hu
    have h00 : M (Sum.inl 0) (Sum.inl 0) = 1 := by simpa using hcol (Sum.inl 0)
    rw [h00] at hu
    have hsum0 : ‖M (Sum.inl 0) (Sum.inl 1)‖ ^ 2 + ‖M (Sum.inl 0) (Sum.inr 0)‖ ^ 2 +
        ‖M (Sum.inl 0) (Sum.inr 1)‖ ^ 2 = 0 := by
      have hmc : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      have hre := congrArg Complex.re hu
      simp only [Complex.add_re, Complex.one_re, hmc, one_mul, star_one] at hre
      linarith
    have h1 : M (Sum.inl 0) (Sum.inl 1) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (M (Sum.inl 0) (Sum.inl 1)), norm_nonneg (M (Sum.inl 0) (Sum.inr 0)), norm_nonneg (M (Sum.inl 0) (Sum.inr 1))])
    have h2 : M (Sum.inl 0) (Sum.inr 0) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (M (Sum.inl 0) (Sum.inl 1)), norm_nonneg (M (Sum.inl 0) (Sum.inr 0)), norm_nonneg (M (Sum.inl 0) (Sum.inr 1))])
    have h3 : M (Sum.inl 0) (Sum.inr 1) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (M (Sum.inl 0) (Sum.inl 1)), norm_nonneg (M (Sum.inl 0) (Sum.inr 0)), norm_nonneg (M (Sum.inl 0) (Sum.inr 1))])
    intro c; rcases c with j | j <;> fin_cases j <;> simp [h00, h1, h2, h3]
  have hcol2 : ∀ r : Idx2, M r (Sum.inr 0) = if r = Sum.inr 0 then 1 else 0 := by
    intro r
    have hc' := congrFun (congrFun (matrixOf_comm_J4_star g) r) (Sum.inl 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.map_apply,
      J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl,
      ← hM, hcol] at hc'
    rcases r with i | i <;> fin_cases i <;> simp at hc' ⊢ <;> exact hc'
  have hrow2 : ∀ c : Idx2, M (Sum.inr 0) c = if c = Sum.inr 0 then 1 else 0 := by
    have hu := congrFun (congrFun (matrixOf_unitary g) (Sum.inr 0)) (Sum.inr 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply_eq, ← hM] at hu
    have h22 : M (Sum.inr 0) (Sum.inr 0) = 1 := by simpa using hcol2 (Sum.inr 0)
    rw [h22] at hu
    have hsum0 : ‖M (Sum.inr 0) (Sum.inl 0)‖ ^ 2 + ‖M (Sum.inr 0) (Sum.inl 1)‖ ^ 2 +
        ‖M (Sum.inr 0) (Sum.inr 1)‖ ^ 2 = 0 := by
      have hmc : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      have hre := congrArg Complex.re hu
      simp only [Complex.add_re, Complex.one_re, hmc, one_mul, star_one] at hre
      linarith
    have h1 : M (Sum.inr 0) (Sum.inl 0) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (M (Sum.inr 0) (Sum.inl 0)), norm_nonneg (M (Sum.inr 0) (Sum.inl 1)), norm_nonneg (M (Sum.inr 0) (Sum.inr 1))])
    have h2 : M (Sum.inr 0) (Sum.inl 1) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (M (Sum.inr 0) (Sum.inl 0)), norm_nonneg (M (Sum.inr 0) (Sum.inl 1)), norm_nonneg (M (Sum.inr 0) (Sum.inr 1))])
    have h3 : M (Sum.inr 0) (Sum.inr 1) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (M (Sum.inr 0) (Sum.inl 0)), norm_nonneg (M (Sum.inr 0) (Sum.inl 1)), norm_nonneg (M (Sum.inr 0) (Sum.inr 1))])
    intro c; rcases c with j | j <;> fin_cases j <;> simp [h22, h1, h2, h3]
  have h13 : M (Sum.inl 1) (Sum.inr 1) = -star (M (Sum.inr 1) (Sum.inl 1)) := by
    have hc := congrFun (congrFun (matrixOf_comm_J4_star g) (Sum.inl 1)) (Sum.inl 1)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.map_apply,
      J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl, ← hM] at hc
    simpa [hcol, hrow0, hcol2, hrow2] using hc
  have h33 : M (Sum.inr 1) (Sum.inr 1) = star (M (Sum.inl 1) (Sum.inl 1)) := by
    have hc := congrFun (congrFun (matrixOf_comm_J4_star g) (Sum.inr 1)) (Sum.inl 1)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.map_apply,
      J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl, ← hM] at hc
    simpa [hcol, hrow0, hcol2, hrow2] using hc
  have hab : M (Sum.inl 1) (Sum.inl 1) * star (M (Sum.inl 1) (Sum.inl 1)) +
      M (Sum.inr 1) (Sum.inl 1) * star (M (Sum.inr 1) (Sum.inl 1)) = 1 := by
    have hu := congrFun (congrFun (matrixOf_unitary' g) (Sum.inl 1)) (Sum.inl 1)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      ← hM, hrow0, hrow2] at hu
    simpa [mul_comm] using hu
  refine ⟨M (Sum.inl 1) (Sum.inl 1), M (Sum.inr 1) (Sum.inl 1), hab, ?_⟩
  apply ext_matrixOf
  ext r c
  rw [← hM]
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [embSU2, matSU2, hcol, hrow0, hcol2, hrow2, h13, h33]

lemma sp2_mem_Ggen (g : CompactSp 2) : g ∈ Ggen := by
  let M := matrixOf g
  obtain ⟨a₁, b₁, h1, r₁, hr1_nn, hr1_eq, hz1_eq⟩ :=
    kill_pair_unit (M (Sum.inl 0) (Sum.inl 0)) (M (Sum.inr 0) (Sum.inl 0))
  obtain ⟨a₂, b₂, h2, r₂, hr2_nn, hr2_eq, hz2_eq⟩ :=
    kill_pair_unit (M (Sum.inl 1) (Sum.inl 0)) (M (Sum.inr 1) (Sum.inl 0))
  let g₁ := embSU1 a₁ b₁ h1
  let g₂ := embSU2 a₂ b₂ h2
  let g12 := g₂ * g₁ * g
  have hcol12 :
      matrixOf g12 (Sum.inl 0) (Sum.inl 0) = (r₁ : ℂ) ∧
      matrixOf g12 (Sum.inl 1) (Sum.inl 0) = (r₂ : ℂ) ∧
      matrixOf g12 (Sum.inr 0) (Sum.inl 0) = 0 ∧
      matrixOf g12 (Sum.inr 1) (Sum.inl 0) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [g12, g₂, g₁, M, matrixOf_mul, embSU1, embSU2, matSU1, matSU2,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      first
      | (rw [← sub_eq_add_neg]; exact hr1_eq)
      | (rw [← sub_eq_add_neg]; exact hr2_eq)
      | exact hz1_eq
      | exact hz2_eq
  have hr_sq : r₁ ^ 2 + r₂ ^ 2 = 1 := by
    have hu := congrFun (congrFun (matrixOf_unitary' g12) (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      hcol12.1, hcol12.2.1, hcol12.2.2.1, hcol12.2.2.2,
      Complex.star_def, Complex.conj_ofReal] at hu
    have hre := congrArg Complex.re hu
    simp at hre
    nlinarith
  have hr1_le1 : r₁ ≤ 1 := by nlinarith
  let θ : ℝ := Real.arccos r₁
  have hcos : Real.cos θ = r₁ := Real.cos_arccos (by linarith) hr1_le1
  have hsin : Real.sin θ = r₂ := by
    rw [Real.sin_arccos, show 1 - r₁ ^ 2 = r₂ ^ 2 by linarith, Real.sqrt_sq hr2_nn]
  let g₃ := embSO2 (-θ)
  let g' := g₃ * g12
  have hcol' : ∀ r : Idx2, matrixOf g' r (Sum.inl 0) = if r = Sum.inl 0 then 1 else 0 := by
    intro r
    rcases r with i | i <;> fin_cases i <;>
    · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, g', g₃, embSO2, matSO2, matrixOf_mul,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        hcol12.1, hcol12.2.1, hcol12.2.2.1, hcol12.2.2.2, hcos, hsin]
      try (norm_cast; first | linarith | ring)
  obtain ⟨a₃, b₃, h3, hg'⟩ := sp2_eq_embSU2_of_fix_inl0 g' hcol'
  have hg_eq : g = g₁⁻¹ * g₂⁻¹ * g₃⁻¹ * g' := by
    simp only [g', g12]; group
  rw [hg_eq, hg']
  exact Ggen.mul_mem
    (Ggen.mul_mem
      (Ggen.mul_mem (Ggen.inv_mem (embSU1_mem_Ggen a₁ b₁ h1)) (Ggen.inv_mem (embSU2_mem_Ggen a₂ b₂ h2)))
      (Ggen.inv_mem (embSO2_mem_Ggen (-θ))))
    (embSU2_mem_Ggen a₃ b₃ h3)

/-! ### Section 2: Continuous Circle characters and T² weight decomposition -/

lemma continuous_hom_circle_eq_zpow (φ : Circle →* ℂˣ)
    (hcont : Continuous (fun z : Circle => (φ z : ℂ))) :
    ∃ m : ℤ, ∀ z : Circle, (φ z : ℂ) = (z : ℂ) ^ m := by
  let f : ℝ → ℂ := fun x => (φ (Circle.exp x) : ℂ)
  have hf_cont : Continuous f := hcont.comp Circle.exp.continuous
  have hf0 : f 0 = 1 := by simp [f, Circle.exp_zero]
  have hf_add : ∀ x y : ℝ, f (x + y) = f x * f y := by
    intro x y; simp only [f, Circle.exp_add, map_mul, Units.val_mul]
  have hf_2pi : f (2 * Real.pi) = 1 := by simp [f, Circle.exp_two_pi]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let h : ℝ := δ / 2
  have hh_eq : h = δ / 2 := rfl
  have hh_pos : 0 < h := by positivity
  have hre_ge : ∀ t ∈ Set.uIcc (0 : ℝ) h, (1 / 2 : ℝ) ≤ (f t).re := by
    intro t ht
    rw [Set.uIcc_of_le hh_pos.le] at ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    have hlt := hδ_ball hdist
    rw [hf0, Complex.dist_eq] at hlt
    have hre : |(f t - 1).re| ≤ ‖f t - 1‖ := Complex.abs_re_le_norm (f t - 1)
    have h1 : (f t - 1).re = (f t).re - 1 := by simp
    rw [h1] at hre
    linarith [abs_le.mp (le_trans hre hlt.le)]
  let I₀ : ℂ := ∫ t in (0 : ℝ)..h, f t
  have hI₀_ne : I₀ ≠ 0 := by
    have hre_I₀ : I₀.re = ∫ t in (0 : ℝ)..h, (f t).re := by
      have h1 := Complex.reCLM.intervalIntegral_comp_comm
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 h)
      simpa [I₀] using h1.symm
    have hge : ∫ t in (0 : ℝ)..h, (1 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..h, (f t).re := by
      apply intervalIntegral.integral_mono_on hh_pos.le intervalIntegrable_const
        ((Complex.continuous_re.comp hf_cont).intervalIntegrable 0 h)
      intro t ht
      exact hre_ge t (by rwa [Set.uIcc_of_le hh_pos.le])
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hge
    intro h0
    rw [h0, Complex.zero_re] at hre_I₀
    linarith
  have hmul_eq : ∀ x : ℝ, f x * I₀ = (∫ u in (0 : ℝ)..(x + h), f u) - (∫ u in (0 : ℝ)..x, f u) := by
    intro x
    have h1 : f x * I₀ = ∫ t in (0 : ℝ)..h, f (x + t) := by
      simp only [I₀, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      exact (hf_add x t).symm
    have h2 : ∫ t in (0 : ℝ)..h, f (x + t) = ∫ u in x..(x + h), f u := by
      have := intervalIntegral.integral_comp_add_left f x (a := (0 : ℝ)) (b := h)
      simp only [add_zero] at this
      exact this
    have h3 : (∫ u in (0 : ℝ)..x, f u) + (∫ u in x..(x + h), f u) = ∫ u in (0 : ℝ)..(x + h), f u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 x) (hf_cont.intervalIntegrable x (x + h))
    rw [h1, h2]
    linear_combination h3
  let c : ℂ := (f h - 1) / I₀
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (c * f x) x := by
    intro x
    have hd1 : HasDerivAt (fun y : ℝ => ∫ u in (0 : ℝ)..(y + h), f u) (f (x + h)) x := by
      have hA := intervalIntegral.integral_hasDerivAt_right
        (hf_cont.intervalIntegrable 0 (x + h))
        (hf_cont.stronglyMeasurableAtFilter _ _)
        hf_cont.continuousAt
      have hB : HasDerivAt (fun y : ℝ => y + h) 1 x := (hasDerivAt_id x).add_const h
      exact (HasDerivAt.scomp x hA hB).congr_deriv (one_smul ℝ (f (x + h)))
    have hd2 : HasDerivAt (fun y : ℝ => ∫ u in (0 : ℝ)..y, f u) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hf_cont.intervalIntegrable 0 x)
        (hf_cont.stronglyMeasurableAtFilter _ _)
        hf_cont.continuousAt
    have hd_sub := hd1.sub hd2
    have hfun : ((fun y : ℝ => ∫ u in (0 : ℝ)..(y + h), f u) - fun y : ℝ => ∫ u in (0 : ℝ)..y, f u) =
        fun y => f y * I₀ := funext fun y => (hmul_eq y).symm
    rw [hfun] at hd_sub
    have hd_div := hd_sub.div_const I₀
    have hfun2 : (fun y : ℝ => f y * I₀ / I₀) = f := funext fun y => mul_div_cancel_right₀ (f y) hI₀_ne
    rw [hfun2] at hd_div
    exact hd_div.congr_deriv (by rw [hf_add x h]; simp only [c]; field_simp [hI₀_ne])
  let g : ℝ → ℂ := fun x => Complex.exp (-c * (x : ℂ)) * f x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g 0 x := by
    intro x
    have hexp_d : HasDerivAt (fun y : ℝ => Complex.exp (-c * (y : ℂ)))
        (Complex.exp (-c * (x : ℂ)) * (-c)) x := by
      have hlin : HasDerivAt (fun y : ℝ => -c * (y : ℂ)) (-c) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
      exact hlin.cexp
    have hprod := hexp_d.mul (hf_deriv x)
    exact hprod.congr_deriv (by ring)
  have hg_const : ∀ x : ℝ, g x = 1 := by
    intro x
    have h0 := is_const_of_deriv_eq_zero (fun y => (hg_deriv y).differentiableAt)
      (fun y => (hg_deriv y).deriv) x 0
    simpa [g, hf0] using h0
  have hf_exp : ∀ x : ℝ, f x = Complex.exp (c * (x : ℂ)) := by
    intro x
    have h1 := hg_const x
    simp only [g] at h1
    calc f x = Complex.exp (c * (x : ℂ)) * (Complex.exp (-c * (x : ℂ)) * f x) := by
          rw [← mul_assoc, ← Complex.exp_add, show c * (x : ℂ) + -c * (x : ℂ) = 0 by ring,
            Complex.exp_zero, one_mul]
      _ = Complex.exp (c * (x : ℂ)) := by rw [h1, mul_one]
  have h2pi_exp : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [← hf_exp, hf_2pi]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h2pi_exp
  have hc_eq : c = (m : ℂ) * Complex.I := by
    have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    push_cast at hm
    apply mul_right_cancel₀ hpi_ne
    push_cast
    linear_combination hm
  refine ⟨m, fun z => ?_⟩
  obtain ⟨α, rfl⟩ := circle_exp_surjective z
  change f α = (Circle.exp α : ℂ) ^ m
  rw [hf_exp α, hc_eq, Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1; ring

/-! #### T²-invariant double-integral inner product and torus weight decomposition -/

local instance instTopSp2 : TopologicalSpace (CompactSp 2) :=
  TopologicalSpace.induced (matrixOf (n := 2)) inferInstance

lemma continuous_embT_pair :
    Continuous (fun p : Circle × Circle => embT p.1 p.2) := by
  rw [continuous_induced_rng]
  apply continuous_pi; intro r
  apply continuous_pi; intro c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [Function.comp_def, matrixOf_embT, torusDiagonal, Matrix.diagonal_apply,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Circle.coe_inv_eq_conj, reduceCtorEq, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  all_goals first
    | exact continuous_const
    | (exact continuous_subtype_val.comp continuous_fst)
    | (exact continuous_subtype_val.comp continuous_snd)
    | (exact continuous_star.comp (continuous_subtype_val.comp continuous_fst))
    | (exact continuous_star.comp (continuous_subtype_val.comp continuous_snd))

lemma continuous_embT_exp :
    Continuous (fun p : ℝ × ℝ => embT (Circle.exp p.1) (Circle.exp p.2)) :=
  continuous_embT_pair.comp ((Circle.exp.continuous.comp continuous_fst).prodMk (Circle.exp.continuous.comp continuous_snd))

lemma periodic_intervalIntegral_shift {F : ℝ → ℂ} (hcont : Continuous F)
    (hper : ∀ x, F (x + 2 * Real.pi) = F x) (α : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), F (x + α) = ∫ x in (0 : ℝ)..(2 * Real.pi), F x := by
  have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi), F (x + α) = ∫ u in α..(2 * Real.pi + α), F u := by
    have := intervalIntegral.integral_comp_add_right F α (a := (0 : ℝ)) (b := 2 * Real.pi)
    simpa using this
  have h2 : (∫ u in (0 : ℝ)..α, F u) + (∫ u in α..(2 * Real.pi + α), F u) =
      ∫ u in (0 : ℝ)..(2 * Real.pi + α), F u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 α) (hcont.intervalIntegrable α (2 * Real.pi + α))
  have h3 : (∫ u in (0 : ℝ)..(2 * Real.pi), F u) + (∫ u in (2 * Real.pi)..(2 * Real.pi + α), F u) =
      ∫ u in (0 : ℝ)..(2 * Real.pi + α), F u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * Real.pi)) (hcont.intervalIntegrable (2 * Real.pi) (2 * Real.pi + α))
  have h4 : ∫ u in (2 * Real.pi)..(2 * Real.pi + α), F u = ∫ t in (0 : ℝ)..α, F t := by
    have ha := intervalIntegral.integral_comp_add_right F (2 * Real.pi) (a := (0 : ℝ)) (b := α)
    simp only [zero_add] at ha
    have hcongr : (∫ t in (0 : ℝ)..α, F (t + 2 * Real.pi)) = ∫ t in (0 : ℝ)..α, F t :=
      intervalIntegral.integral_congr fun t _ => hper t
    rw [← hcongr, ha, add_comm α (2 * Real.pi)]
  rw [h1]
  linear_combination h2 - h3 + h4

def stdInner {d : ℕ} (u v : Fin d → ℂ) : ℂ := ∑ k : Fin d, star (u k) * v k

lemma stdInner_add_right {d : ℕ} (u v₁ v₂ : Fin d → ℂ) :
    stdInner u (v₁ + v₂) = stdInner u v₁ + stdInner u v₂ := by
  simp only [stdInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma stdInner_smul_right {d : ℕ} (u v : Fin d → ℂ) (c : ℂ) :
    stdInner u (c • v) = c * stdInner u v := by
  simp only [stdInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

lemma stdInner_smul_left {d : ℕ} (u v : Fin d → ℂ) (c : ℂ) :
    stdInner (c • u) v = star c * stdInner u v := by
  simp only [stdInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

lemma stdInner_self_re {d : ℕ} (v : Fin d → ℂ) :
    (stdInner v v).re = ∑ k : Fin d, ‖v k‖ ^ 2 := by
  simp only [stdInner, Complex.re_sum, Complex.star_def]
  apply Finset.sum_congr rfl; intro k _
  have : (starRingEnd ℂ) (v k) * v k = (‖v k‖ ^ 2 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  rw [this]; norm_cast

lemma stdInner_self_pos {d : ℕ} {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < (stdInner v v).re := by
  rw [stdInner_self_re]
  have hex : ∃ k : Fin d, v k ≠ 0 := by
    by_contra h0; push Not at h0; exact hv (funext h0)
  rcases hex with ⟨k₀, hk₀⟩
  have hpos : 0 < ‖v k₀‖ ^ 2 := by positivity
  have hle : ‖v k₀‖ ^ 2 ≤ ∑ k : Fin d, ‖v k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ k₀)
  linarith

def invForm {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ)) (u v : Fin d → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
    stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) u)
      (ρ (embT (Circle.exp x) (Circle.exp y)) v)

lemma continuous_stdInner_rep {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hcont : ∀ v, Continuous (fun g => ρ g v)) (u v : Fin d → ℂ) :
    Continuous (fun p : ℝ × ℝ =>
      stdInner (ρ (embT (Circle.exp p.1) (Circle.exp p.2)) u)
        (ρ (embT (Circle.exp p.1) (Circle.exp p.2)) v)) := by
  have hu : Continuous (fun p : ℝ × ℝ => ρ (embT (Circle.exp p.1) (Circle.exp p.2)) u) :=
    (hcont u).comp continuous_embT_exp
  have hv : Continuous (fun p : ℝ × ℝ => ρ (embT (Circle.exp p.1) (Circle.exp p.2)) v) :=
    (hcont v).comp continuous_embT_exp
  simp only [stdInner]
  apply continuous_finset_sum
  intro k _
  exact (continuous_star.comp ((continuous_apply k).comp hu)).mul ((continuous_apply k).comp hv)

lemma continuous_inner_int {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hcont : ∀ v, Continuous (fun g => ρ g v)) (u v : Fin d → ℂ) :
    Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..(2 * Real.pi),
      stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) u)
        (ρ (embT (Circle.exp x) (Circle.exp y)) v)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_stdInner_rep ρ hcont u v) 0 (2 * Real.pi)

lemma invForm_add_right {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hcont : ∀ v, Continuous (fun g => ρ g v)) (u v₁ v₂ : Fin d → ℂ) :
    invForm ρ u (v₁ + v₂) = invForm ρ u v₁ + invForm ρ u v₂ := by
  have h1 : ∀ x : ℝ, (∫ y in (0 : ℝ)..(2 * Real.pi),
      stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) u)
        (ρ (embT (Circle.exp x) (Circle.exp y)) (v₁ + v₂))) =
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) u)
          (ρ (embT (Circle.exp x) (Circle.exp y)) v₁)) +
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) u)
          (ρ (embT (Circle.exp x) (Circle.exp y)) v₂)) := by
    intro x
    have hpair : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
    have hi1 : IntervalIntegrable
        (fun y : ℝ => stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) u)
          (ρ (embT (Circle.exp x) (Circle.exp y)) v₁))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((continuous_stdInner_rep ρ hcont u v₁).comp hpair).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable
        (fun y : ℝ => stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) u)
          (ρ (embT (Circle.exp x) (Circle.exp y)) v₂))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((continuous_stdInner_rep ρ hcont u v₂).comp hpair).intervalIntegrable 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_add hi1 hi2]
    apply intervalIntegral.integral_congr; intro y _
    dsimp only
    rw [map_add, stdInner_add_right]
  simp only [invForm, h1]
  exact intervalIntegral.integral_add
    ((continuous_inner_int ρ hcont u v₁).intervalIntegrable 0 (2 * Real.pi))
    ((continuous_inner_int ρ hcont u v₂).intervalIntegrable 0 (2 * Real.pi))

lemma invForm_smul_right {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (u v : Fin d → ℂ) (c : ℂ) :
    invForm ρ u (c • v) = c * invForm ρ u v := by
  simp only [invForm, map_smul, stdInner_smul_right, intervalIntegral.integral_const_mul]

lemma invForm_smul_left {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (u v : Fin d → ℂ) (c : ℂ) :
    invForm ρ (c • u) v = star c * invForm ρ u v := by
  simp only [invForm, map_smul, stdInner_smul_left, intervalIntegral.integral_const_mul]

lemma invForm_torus_inv {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hcont : ∀ v, Continuous (fun g => ρ g v)) (u v : Fin d → ℂ) (t₀ t₁ : Circle) :
    invForm ρ (ρ (embT t₀ t₁) u) (ρ (embT t₀ t₁) v) = invForm ρ u v := by
  obtain ⟨α, rfl⟩ := circle_exp_surjective t₀
  obtain ⟨β, rfl⟩ := circle_exp_surjective t₁
  have hmul_eq : ∀ x y : ℝ,
      embT (Circle.exp x) (Circle.exp y) * embT (Circle.exp α) (Circle.exp β) =
      embT (Circle.exp (x + α)) (Circle.exp (y + β)) := by
    intro x y; rw [embT_mul, Circle.exp_add, Circle.exp_add]
  have hstep1 : ∀ x : ℝ, (∫ y in (0 : ℝ)..(2 * Real.pi),
      stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) (ρ (embT (Circle.exp α) (Circle.exp β)) u))
        (ρ (embT (Circle.exp x) (Circle.exp y)) (ρ (embT (Circle.exp α) (Circle.exp β)) v))) =
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        stdInner (ρ (embT (Circle.exp (x + α)) (Circle.exp y)) u)
          (ρ (embT (Circle.exp (x + α)) (Circle.exp y)) v) := by
    intro x
    have hcongr : ∀ y : ℝ,
        stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) (ρ (embT (Circle.exp α) (Circle.exp β)) u))
          (ρ (embT (Circle.exp x) (Circle.exp y)) (ρ (embT (Circle.exp α) (Circle.exp β)) v)) =
        stdInner (ρ (embT (Circle.exp (x + α)) (Circle.exp (y + β))) u)
          (ρ (embT (Circle.exp (x + α)) (Circle.exp (y + β))) v) := by
      intro y
      rw [← Module.End.mul_apply, ← map_mul, hmul_eq, ← Module.End.mul_apply, ← map_mul, hmul_eq]
    simp only [hcongr]
    apply periodic_intervalIntegral_shift
      ((continuous_stdInner_rep ρ hcont u v).comp (continuous_const.prodMk continuous_id))
    intro y
    simp only [Function.comp_def, id_eq, Circle.exp_add, Circle.exp_two_pi, mul_one]
  simp only [invForm, hstep1]
  apply periodic_intervalIntegral_shift (continuous_inner_int ρ hcont u v)
  intro x
  simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]

lemma invForm_self_ne_zero {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hcont : ∀ v, Continuous (fun g => ρ g v)) {v : Fin d → ℂ} (hv : v ≠ 0) :
    invForm ρ v v ≠ 0 := by
  let g : ℝ × ℝ → ℝ := fun p =>
    (stdInner (ρ (embT (Circle.exp p.1) (Circle.exp p.2)) v)
      (ρ (embT (Circle.exp p.1) (Circle.exp p.2)) v)).re
  have hg_cont : Continuous g := Complex.continuous_re.comp (continuous_stdInner_rep ρ hcont v v)
  have hg_nn : ∀ x y : ℝ, 0 ≤ g (x, y) := by
    intro x y; simp only [g, stdInner_self_re]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hg0_pos : 0 < g (0, 0) := by
    have : embT (Circle.exp 0) (Circle.exp 0) = 1 := by simp [Circle.exp_zero, embT_one]
    simp only [g, this, map_one, Module.End.one_apply]
    exact stdInner_self_pos hv
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := (0, 0))) (g (0, 0) / 2) (by linarith)
  let η : ℝ := min (δ / 2) (2 * Real.pi)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le : η ≤ 2 * Real.pi := min_le_right _ _
  have hη_lt : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hg_ge : ∀ x ∈ Set.Icc (0 : ℝ) η, ∀ y ∈ Set.Icc (0 : ℝ) η, g (0, 0) / 2 ≤ g (x, y) := by
    intro x hx y hy
    have hdist : dist (x, y) (0, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hx.1, abs_of_nonneg hy.1]
      exact max_lt (lt_of_le_of_lt hx.2 hη_lt) (lt_of_le_of_lt hy.2 hη_lt)
    have hlt := hδ_ball hdist
    rw [Real.dist_eq] at hlt
    linarith [abs_le.mp hlt.le]
  let H : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), g (x, y)
  have hH_eq : ∀ x : ℝ, H x = (∫ y in (0 : ℝ)..(2 * Real.pi),
      stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) v)
        (ρ (embT (Circle.exp x) (Circle.exp y)) v)).re := by
    intro x
    have hpair : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
    have hi := ((continuous_stdInner_rep ρ hcont v v).comp hpair).intervalIntegrable
      (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    exact Complex.reCLM.intervalIntegral_comp_comm hi
  have hH_cont : Continuous H := by
    have : H = fun x => (∫ y in (0 : ℝ)..(2 * Real.pi),
        stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) v)
          (ρ (embT (Circle.exp x) (Circle.exp y)) v)).re := funext hH_eq
    rw [this]
    exact Complex.continuous_re.comp (continuous_inner_int ρ hcont v v)
  have hH_nn : ∀ x : ℝ, 0 ≤ H x := by
    intro x
    exact intervalIntegral.integral_nonneg (by positivity) fun y _ => hg_nn x y
  have hH_ge : ∀ x ∈ Set.Icc (0 : ℝ) η, η * (g (0, 0) / 2) ≤ H x := by
    intro x hx
    have hgc : Continuous (fun y : ℝ => g (x, y)) := hg_cont.comp (continuous_const.prodMk continuous_id)
    have hsplit : (∫ y in (0 : ℝ)..η, g (x, y)) + (∫ y in η..(2 * Real.pi), g (x, y)) = H x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable 0 η) (hgc.intervalIntegrable η (2 * Real.pi))
    have hp1 : η * (g (0, 0) / 2) ≤ ∫ y in (0 : ℝ)..η, g (x, y) := by
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hη_pos.le
        intervalIntegrable_const (hgc.intervalIntegrable 0 η) (fun y hy => hg_ge x hx y hy)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      exact hm
    have hp2 : 0 ≤ ∫ y in η..(2 * Real.pi), g (x, y) :=
      intervalIntegral.integral_nonneg hη_le fun y _ => hg_nn x y
    linarith
  have hre_total : (invForm ρ v v).re = ∫ x in (0 : ℝ)..(2 * Real.pi), H x := by
    have h1 := Complex.reCLM.intervalIntegral_comp_comm
      ((continuous_inner_int ρ hcont v v).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    have h2 : (fun x => (∫ y in (0 : ℝ)..(2 * Real.pi),
        stdInner (ρ (embT (Circle.exp x) (Circle.exp y)) v)
          (ρ (embT (Circle.exp x) (Circle.exp y)) v)).re) = H := funext fun x => (hH_eq x).symm
    simpa [invForm, h2] using h1.symm
  have hsplit_out : (∫ x in (0 : ℝ)..η, H x) + (∫ x in η..(2 * Real.pi), H x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), H x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable 0 η) (hH_cont.intervalIntegrable η (2 * Real.pi))
  have ho1 : η * (η * (g (0, 0) / 2)) ≤ ∫ x in (0 : ℝ)..η, H x := by
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hη_pos.le
      intervalIntegrable_const (hH_cont.intervalIntegrable 0 η) hH_ge
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm
  have ho2 : 0 ≤ ∫ x in η..(2 * Real.pi), H x :=
    intervalIntegral.integral_nonneg hη_le fun x _ => hH_nn x
  have hpos_tot : 0 < η * (η * (g (0, 0) / 2)) := by positivity
  intro h0
  rw [h0, Complex.zero_re] at hre_total
  linarith

abbrev IsTorusFixedVec {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (weight : Fin 2 → ℤ) (v : Fin d → ℂ) : Prop :=
  ∀ t₀ t₁ : Circle, ρ (embT t₀ t₁) v = ((t₀ : ℂ) ^ weight 0 * (t₁ : ℂ) ^ weight 1) • v

lemma isTorusWeight_of_fixedVec {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    {weight : Fin 2 → ℤ} {v : Fin d → ℂ} (hv : v ≠ 0) (hfix : IsTorusFixedVec ρ weight v) :
    IsTorusWeight ρ weight := by
  refine ⟨v, hv, fun t g hg => ?_⟩
  have hteq : t = ![t 0, t 1] := by ext i; fin_cases i <;> rfl
  have hgeq : g = embT (t 0) (t 1) := by
    apply ext_matrixOf; rw [hg, hteq]; rfl
  rw [hgeq, hfix (t 0) (t 1), Fin.prod_univ_two]

lemma isTorusFixedVec_of_isTorusWeight {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    {weight : Fin 2 → ℤ} (hw : IsTorusWeight ρ weight) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ IsTorusFixedVec ρ weight v := by
  rcases hw with ⟨v, hv, hact⟩
  refine ⟨v, hv, fun t₀ t₁ => ?_⟩
  have h1 := hact ![t₀, t₁] (embT t₀ t₁) rfl
  simpa [Fin.prod_univ_two] using h1

lemma exists_torus_fixed_of_ne_bot {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hcont : ∀ v, Continuous (fun g => ρ g v))
    (W : Submodule ℂ (Fin d → ℂ)) (hWne : W ≠ ⊥)
    (hWinv : ∀ t₀ t₁ : Circle, ∀ x ∈ W, ρ (embT t₀ t₁) x ∈ W) :
    ∃ w₀ ∈ W, w₀ ≠ 0 ∧ ∃ m₀ m₁ : ℤ, IsTorusFixedVec ρ ![m₀, m₁] w₀ := by
  classical
  -- Pick a minimal nonzero T²-invariant submodule W₀ ≤ W
  have hex_k : ∃ k : ℕ, ∃ U : Submodule ℂ (Fin d → ℂ),
      U ≤ W ∧ U ≠ ⊥ ∧ (∀ t₀ t₁ x, x ∈ U → ρ (embT t₀ t₁) x ∈ U) ∧ Module.finrank ℂ U = k :=
    ⟨Module.finrank ℂ W, W, le_refl W, hWne, hWinv, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨W₀, hW0_le, hW0_ne, hW0_inv, hW0_dim⟩ := Nat.find_spec hex_k
  have hW0_min : ∀ U : Submodule ℂ (Fin d → ℂ),
      U ≤ W₀ → U ≠ ⊥ → (∀ t₀ t₁ x, x ∈ U → ρ (embT t₀ t₁) x ∈ U) → U = W₀ := by
    intro U hUle hUne hUinv
    have hle1 : Module.finrank ℂ U ≤ Module.finrank ℂ W₀ := Submodule.finrank_mono hUle
    have hge1 : k₀ ≤ Module.finrank ℂ U :=
      Nat.find_min' hex_k ⟨U, le_trans hUle hW0_le, hUne, hUinv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hUle (by omega)
  -- Every embT t₀ t₁ acts by a scalar on W₀
  have hscalar : ∀ t₀ t₁ : Circle, ∃ c : ℂ, ∀ x ∈ W₀, ρ (embT t₀ t₁) x = c • x := by
    intro t₀ t₁
    have hnt : Nontrivial W₀ := Submodule.nontrivial_iff_ne_bot.mpr hW0_ne
    let T : Module.End ℂ W₀ :=
      { toFun := fun x => ⟨ρ (embT t₀ t₁) x.val, hW0_inv t₀ t₁ x.val x.property⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x.val) }
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
    obtain ⟨x0, hx0_mem, hx0_ne⟩ := hc.exists_hasEigenvector
    have hx0_eq : ρ (embT t₀ t₁) x0.val = c • x0.val :=
      congrArg Subtype.val ((Module.End.mem_eigenspace_iff).mp hx0_mem)
    let E : Submodule ℂ (Fin d → ℂ) :=
      { carrier := {y | y ∈ W₀ ∧ ρ (embT t₀ t₁) y = c • y}
        add_mem' := fun {a b} ha hb => ⟨W₀.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, smul_add]⟩
        zero_mem' := ⟨W₀.zero_mem, by simp⟩
        smul_mem' := fun a {b} hb => ⟨W₀.smul_mem a hb.1, by rw [map_smul, hb.2, smul_comm]⟩ }
    have hE_le : E ≤ W₀ := fun y hy => hy.1
    have hE_ne : E ≠ ⊥ := by
      intro hbot
      have : x0.val ∈ E := ⟨x0.property, hx0_eq⟩
      rw [hbot, Submodule.mem_bot] at this
      exact hx0_ne (Subtype.ext this)
    have hE_inv : ∀ s₀ s₁ y, y ∈ E → ρ (embT s₀ s₁) y ∈ E := by
      intro s₀ s₁ y hy
      refine ⟨hW0_inv s₀ s₁ y hy.1, ?_⟩
      have hcomm : embT t₀ t₁ * embT s₀ s₁ = embT s₀ s₁ * embT t₀ t₁ := by
        rw [embT_mul, embT_mul, mul_comm t₀ s₀, mul_comm t₁ s₁]
      calc ρ (embT t₀ t₁) (ρ (embT s₀ s₁) y)
          = ρ (embT t₀ t₁ * embT s₀ s₁) y := by rw [map_mul]; rfl
        _ = ρ (embT s₀ s₁ * embT t₀ t₁) y := by rw [hcomm]
        _ = ρ (embT s₀ s₁) (ρ (embT t₀ t₁) y) := by rw [map_mul]; rfl
        _ = ρ (embT s₀ s₁) (c • y) := by rw [hy.2]
        _ = c • ρ (embT s₀ s₁) y := map_smul _ _ _
    have hE_eq : E = W₀ := hW0_min E hE_le hE_ne hE_inv
    refine ⟨c, fun y hy => ?_⟩
    have : y ∈ E := hE_eq ▸ hy
    exact this.2
  -- Pick nonzero w₀ ∈ W₀ and extract continuous character via stdInner
  obtain ⟨w₀, hw0_mem, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0_ne
  have hnn0 : stdInner w₀ w₀ ≠ 0 := by
    intro h0; have := stdInner_self_pos hw0_ne; rw [h0, Complex.zero_re] at this; linarith
  obtain ⟨χ, hχ_def⟩ : ∃ χ : Circle → Circle → ℂ,
      χ = fun t₀ t₁ => stdInner w₀ (ρ (embT t₀ t₁) w₀) / stdInner w₀ w₀ := ⟨_, rfl⟩
  have hχ_act : ∀ t₀ t₁ : Circle, ρ (embT t₀ t₁) w₀ = χ t₀ t₁ • w₀ := by
    intro t₀ t₁
    obtain ⟨c, hc⟩ := hscalar t₀ t₁
    have hw := hc w₀ hw0_mem
    have hceq : χ t₀ t₁ = c := by
      rw [hχ_def]
      simp only [hw, stdInner_smul_right, mul_div_cancel_right₀ c hnn0]
    rw [hceq, hw]
  have hχ_mul : ∀ s₀ s₁ t₀ t₁ : Circle, χ (s₀ * t₀) (s₁ * t₁) = χ s₀ s₁ * χ t₀ t₁ := by
    intro s₀ s₁ t₀ t₁
    have h1 : (χ (s₀ * t₀) (s₁ * t₁) : ℂ) • w₀ = (χ s₀ s₁ * χ t₀ t₁) • w₀ := by
      calc χ (s₀ * t₀) (s₁ * t₁) • w₀ = ρ (embT (s₀ * t₀) (s₁ * t₁)) w₀ := (hχ_act _ _).symm
        _ = ρ (embT s₀ s₁ * embT t₀ t₁) w₀ := by rw [embT_mul]
        _ = ρ (embT s₀ s₁) (ρ (embT t₀ t₁) w₀) := by rw [map_mul]; rfl
        _ = ρ (embT s₀ s₁) (χ t₀ t₁ • w₀) := by rw [hχ_act]
        _ = χ t₀ t₁ • (χ s₀ s₁ • w₀) := by rw [map_smul, hχ_act]
        _ = (χ s₀ s₁ * χ t₀ t₁) • w₀ := by rw [smul_smul, mul_comm]
    exact smul_left_injective ℂ hw0_ne h1
  have hχ_one : χ 1 1 = 1 := by
    rw [hχ_def]
    simp only [embT_one, map_one, Module.End.one_apply, div_self hnn0]
  have hχ_ne : ∀ t₀ t₁ : Circle, χ t₀ t₁ ≠ 0 := by
    intro t₀ t₁ h0
    have h1 := hχ_mul t₀ t₁ t₀⁻¹ t₁⁻¹
    rw [mul_inv_cancel, mul_inv_cancel, hχ_one, h0, zero_mul] at h1
    exact one_ne_zero h1
  let φ₀ : Circle →* ℂˣ :=
    { toFun := fun t => Units.mk0 (χ t 1) (hχ_ne t 1)
      map_one' := Units.ext hχ_one
      map_mul' := fun s t => Units.ext (by simpa using hχ_mul s 1 t 1) }
  let φ₁ : Circle →* ℂˣ :=
    { toFun := fun t => Units.mk0 (χ 1 t) (hχ_ne 1 t)
      map_one' := Units.ext hχ_one
      map_mul' := fun s t => Units.ext (by simpa using hχ_mul 1 s 1 t) }
  have hcont_χ : Continuous (fun p : Circle × Circle => χ p.1 p.2) := by
    rw [hχ_def]
    simp only [stdInner]
    apply Continuous.div_const
    apply continuous_finsetSum; intro k _
    exact continuous_const.mul ((continuous_apply k).comp ((hcont w₀).comp continuous_embT_pair))
  have hpair0 : Continuous (fun t : Circle => (t, (1 : Circle))) := continuous_id.prodMk continuous_const
  have hpair1 : Continuous (fun t : Circle => ((1 : Circle), t)) := continuous_const.prodMk continuous_id
  have hcont0 : Continuous (fun t : Circle => (φ₀ t : ℂ)) := by
    change Continuous (fun t : Circle => χ t 1)
    exact hcont_χ.comp hpair0
  have hcont1 : Continuous (fun t : Circle => (φ₁ t : ℂ)) := by
    change Continuous (fun t : Circle => χ 1 t)
    exact hcont_χ.comp hpair1
  obtain ⟨m₀, hm0_eq⟩ := continuous_hom_circle_eq_zpow φ₀ hcont0
  obtain ⟨m₁, hm1_eq⟩ := continuous_hom_circle_eq_zpow φ₁ hcont1
  refine ⟨w₀, hW0_le hw0_mem, hw0_ne, m₀, m₁, fun t₀ t₁ => ?_⟩
  have hprod : χ t₀ t₁ = (t₀ : ℂ) ^ m₀ * (t₁ : ℂ) ^ m₁ := by
    have := hχ_mul t₀ 1 1 t₁
    simp only [mul_one, one_mul] at this
    rw [this]
    have h0 : χ t₀ 1 = (t₀ : ℂ) ^ m₀ := by simpa [φ₀] using hm0_eq t₀
    have h1 : χ 1 t₁ = (t₁ : ℂ) ^ m₁ := by simpa [φ₁] using hm1_eq t₁
    rw [h0, h1]
  simpa [hprod] using hχ_act t₀ t₁

lemma torus_weight_span {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hcont : ∀ v, Continuous (fun g => ρ g v)) :
    let S : Submodule ℂ (Fin d → ℂ) :=
      Submodule.span ℂ {v : Fin d → ℂ | ∃ w : Fin 2 → ℤ, IsTorusFixedVec ρ w v}
    ∀ (W : Submodule ℂ (Fin d → ℂ)),
      (∀ t₀ t₁ : Circle, ∀ x ∈ W, ρ (embT t₀ t₁) x ∈ W) → W ≤ S := by
  intro S
  have hmain : ∀ m : ℕ, ∀ W : Submodule ℂ (Fin d → ℂ),
      Module.finrank ℂ W = m →
      (∀ t₀ t₁ : Circle, ∀ x ∈ W, ρ (embT t₀ t₁) x ∈ W) → W ≤ S := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro W hdim hWinv
      by_cases hm0 : m = 0
      · subst hm0
        have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim
        rw [hbot]; exact bot_le
      · have hWne : W ≠ ⊥ := fun h => hm0 (by rw [← hdim, h, Submodule.finrank_eq_zero.mpr rfl])
        obtain ⟨w₀, hw0_mem, hw0_ne, m₀, m₁, hw0_fixed⟩ :=
          exists_torus_fixed_of_ne_bot ρ hcont W hWne hWinv
        have hw0_in_S : w₀ ∈ S := Submodule.subset_span ⟨![m₀, m₁], hw0_fixed⟩
        -- Orthogonal complement W' in W wrt invForm
        let W' : Submodule ℂ (Fin d → ℂ) :=
          { carrier := {x | x ∈ W ∧ invForm ρ w₀ x = 0}
            add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, by rw [invForm_add_right ρ hcont, ha.2, hb.2, add_zero]⟩
            zero_mem' := ⟨W.zero_mem, by simpa using invForm_smul_right ρ w₀ 0 0⟩
            smul_mem' := fun c {a} ha => ⟨W.smul_mem c ha.1, by rw [invForm_smul_right, ha.2, mul_zero]⟩ }
        have hW'_le : W' ≤ W := fun x hx => hx.1
        have hW'_lt : W' < W := by
          refine lt_of_le_of_ne hW'_le fun heq => ?_
          have hmem : w₀ ∈ W' := heq ▸ hw0_mem
          exact invForm_self_ne_zero ρ hcont hw0_ne hmem.2
        have hW'_inv : ∀ t₀ t₁ : Circle, ∀ x ∈ W', ρ (embT t₀ t₁) x ∈ W' := by
          intro t₀ t₁ x hx
          refine ⟨hWinv t₀ t₁ x hx.1, ?_⟩
          have h1 := invForm_torus_inv ρ hcont w₀ x t₀ t₁
          rw [hw0_fixed t₀ t₁, invForm_smul_left, hx.2] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
          have hχ_ne : (t₀ : ℂ) ^ m₀ * (t₁ : ℂ) ^ m₁ ≠ 0 :=
            mul_ne_zero (zpow_ne_zero m₀ (by exact_mod_cast Circle.coe_ne_zero t₀))
              (zpow_ne_zero m₁ (by exact_mod_cast Circle.coe_ne_zero t₁))
          have hne : star ((t₀ : ℂ) ^ m₀ * (t₁ : ℂ) ^ m₁) ≠ 0 := star_ne_zero.mpr hχ_ne
          exact (mul_eq_zero.mp h1).resolve_left hne
        have hW'_dim_lt : Module.finrank ℂ W' < m := by
          rw [← hdim]; exact Submodule.finrank_lt_finrank_of_lt hW'_lt
        have hW'_le_S : W' ≤ S := ih (Module.finrank ℂ W') hW'_dim_lt W' rfl hW'_inv
        have hI_ne : invForm ρ w₀ w₀ ≠ 0 := invForm_self_ne_zero ρ hcont hw0_ne
        intro x hx
        let a : ℂ := invForm ρ w₀ x / invForm ρ w₀ w₀
        have hrem_mem : x - a • w₀ ∈ W' := by
          refine ⟨W.sub_mem hx (W.smul_mem a hw0_mem), ?_⟩
          have hsub : x - a • w₀ = x + (-a) • w₀ := by simp [sub_eq_add_neg]
          rw [hsub, invForm_add_right ρ hcont, invForm_smul_right]
          simp only [a]; field_simp [hI_ne]; ring
        have hxeq : x = a • w₀ + (x - a • w₀) := by abel
        rw [hxeq]
        exact S.add_mem (S.smul_mem a hw0_in_S) (hW'_le_S hrem_mem)
  intro W hWinv
  exact hmain (Module.finrank ℂ W) W rfl hWinv

/-! ### Section 3: Weyl group + quadratic identities -> std ~= rho -> HasFixedVector K std -/

lemma weight_conj_w0 {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    {w : Fin 2 → ℤ} {v : Fin d → ℂ} (hv : IsTorusFixedVec ρ w v) :
    IsTorusFixedVec ρ ![-w 0, w 1] (ρ w0 v) := by
  intro t₀ t₁
  have h1 : embT t₀ t₁ * w0 = w0 * embT t₀⁻¹ t₁ := by
    have := w0_conj_embT t₀⁻¹ t₁
    rw [inv_inv] at this
    calc embT t₀ t₁ * w0 = (w0 * embT t₀⁻¹ t₁ * w0⁻¹) * w0 := by rw [this]
      _ = w0 * embT t₀⁻¹ t₁ := by group
  calc ρ (embT t₀ t₁) (ρ w0 v) = ρ (embT t₀ t₁ * w0) v := by rw [map_mul]; rfl
    _ = ρ (w0 * embT t₀⁻¹ t₁) v := by rw [h1]
    _ = ρ w0 (ρ (embT t₀⁻¹ t₁) v) := by rw [map_mul]; rfl
    _ = ρ w0 ((((t₀⁻¹ : Circle) : ℂ) ^ w 0 * (t₁ : ℂ) ^ w 1) • v) := by rw [hv]
    _ = (((t₀ : ℂ) ^ (-w 0) * (t₁ : ℂ) ^ w 1)) • ρ w0 v := by
          rw [map_smul]; congr 1
          simp [zpow_neg]

lemma weight_conj_w1 {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    {w : Fin 2 → ℤ} {v : Fin d → ℂ} (hv : IsTorusFixedVec ρ w v) :
    IsTorusFixedVec ρ ![w 0, -w 1] (ρ w1 v) := by
  intro t₀ t₁
  have h1 : embT t₀ t₁ * w1 = w1 * embT t₀ t₁⁻¹ := by
    have := w1_conj_embT t₀ t₁⁻¹
    rw [inv_inv] at this
    calc embT t₀ t₁ * w1 = (w1 * embT t₀ t₁⁻¹ * w1⁻¹) * w1 := by rw [this]
      _ = w1 * embT t₀ t₁⁻¹ := by group
  have hinv : ((t₁⁻¹ : Circle) : ℂ) = (t₁ : ℂ)⁻¹ := by
    have h2 : (t₁ : ℂ) * ((t₁⁻¹ : Circle) : ℂ) = 1 := by
      exact_mod_cast congrArg Subtype.val (mul_inv_cancel t₁)
    exact eq_inv_of_mul_eq_one_right h2
  calc ρ (embT t₀ t₁) (ρ w1 v) = ρ (embT t₀ t₁ * w1) v := by rw [map_mul]; rfl
    _ = ρ (w1 * embT t₀ t₁⁻¹) v := by rw [h1]
    _ = ρ w1 (ρ (embT t₀ t₁⁻¹) v) := by rw [map_mul]; rfl
    _ = ρ w1 (((t₀ : ℂ) ^ w 0 * ((t₁⁻¹ : Circle) : ℂ) ^ w 1) • v) := by rw [hv]
    _ = ((t₀ : ℂ) ^ w 0 * (t₁ : ℂ) ^ (-w 1)) • ρ w1 v := by
          rw [map_smul, hinv, inv_zpow, zpow_neg]

lemma weight_conj_s1 {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    {w : Fin 2 → ℤ} {v : Fin d → ℂ} (hv : IsTorusFixedVec ρ w v) :
    IsTorusFixedVec ρ ![w 1, w 0] (ρ s1 v) := by
  intro t₀ t₁
  have h1 : embT t₀ t₁ * s1 = s1 * embT t₁ t₀ := by
    have := s1_conj_embT t₁ t₀
    calc embT t₀ t₁ * s1 = (s1 * embT t₁ t₀ * s1⁻¹) * s1 := by rw [this]
      _ = s1 * embT t₁ t₀ := by group
  calc ρ (embT t₀ t₁) (ρ s1 v) = ρ (embT t₀ t₁ * s1) v := by rw [map_mul]; rfl
    _ = ρ (s1 * embT t₁ t₀) v := by rw [h1]
    _ = ρ s1 (ρ (embT t₁ t₀) v) := by rw [map_mul]; rfl
    _ = ρ s1 (((t₁ : ℂ) ^ w 0 * (t₀ : ℂ) ^ w 1) • v) := by rw [hv]
    _ = ((t₀ : ℂ) ^ w 1 * (t₁ : ℂ) ^ w 0) • ρ s1 v := by rw [map_smul, mul_comm]

lemma rep_apply_ne_zero {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (g : CompactSp 2) {v : Fin d → ℂ} (hv : v ≠ 0) : ρ g v ≠ 0 := by
  intro h0
  apply hv
  calc v = ρ 1 v := by simp
    _ = ρ (g⁻¹ * g) v := by rw [inv_mul_cancel]
    _ = ρ g⁻¹ (ρ g v) := by rw [map_mul]; rfl
    _ = 0 := by rw [h0, map_zero]

lemma weights_of_highest_eps0 {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hhw : IsHighestWeight ρ (epsilon (⟨0, by decide⟩ : Fin 2)))
    {w : Fin 2 → ℤ} (hw : IsTorusWeight ρ w) :
    w = ![1, 0] ∨ w = ![-1, 0] ∨ w = ![0, 1] ∨ w = ![0, -1] := by
  obtain ⟨v, hv, hfix⟩ := isTorusFixedVec_of_isTorusWeight ρ hw
  have hflip0 : ∀ (u : Fin 2 → ℤ), IsTorusWeight ρ u → IsTorusWeight ρ ![-u 0, u 1] := by
    intro u hu
    obtain ⟨x, hx, hxf⟩ := isTorusFixedVec_of_isTorusWeight ρ hu
    exact isTorusWeight_of_fixedVec ρ (rep_apply_ne_zero ρ w0 hx) (weight_conj_w0 ρ hxf)
  have hflip1 : ∀ (u : Fin 2 → ℤ), IsTorusWeight ρ u → IsTorusWeight ρ ![u 0, -u 1] := by
    intro u hu
    obtain ⟨x, hx, hxf⟩ := isTorusFixedVec_of_isTorusWeight ρ hu
    exact isTorusWeight_of_fixedVec ρ (rep_apply_ne_zero ρ w1 hx) (weight_conj_w1 ρ hxf)
  have hdom : ∀ u : Fin 2 → ℤ, IsTorusWeight ρ u → u 0 + u 1 ≤ 1 ∧ ∃ k : ℕ, 1 - (u 0 + u 1) = 2 * (k : ℤ) := by
    intro u hu
    obtain ⟨coeff, hc⟩ := hhw.2 u hu
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [epsilon, simpleRoot, Fin.sum_univ_two] at h0 h1
    refine ⟨by omega, coeff 1, by omega⟩
  -- Flip signs to get ![|w 0|, |w 1|]
  have hw_abs0 : IsTorusWeight ρ ![|w 0|, w 1] := by
    by_cases h0 : 0 ≤ w 0
    · convert hw using 1; ext i; fin_cases i <;> simp [abs_of_nonneg h0]
    · convert hflip0 w hw using 1; ext i; fin_cases i <;> simp [abs_of_neg (lt_of_not_ge h0)]
  have hw_abs : IsTorusWeight ρ ![|w 0|, |w 1|] := by
    by_cases h1 : 0 ≤ w 1
    · convert hw_abs0 using 1; ext i; fin_cases i <;> simp [abs_of_nonneg h1]
    · convert hflip1 ![|w 0|, w 1] hw_abs0 using 1; ext i; fin_cases i <;> simp [abs_of_neg (lt_of_not_ge h1)]
  obtain ⟨hle, k, hk⟩ := hdom ![|w 0|, |w 1|] hw_abs
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle hk
  have hnn0 : 0 ≤ |w 0| := abs_nonneg (w 0)
  have hnn1 : 0 ≤ |w 1| := abs_nonneg (w 1)
  have habs_sum : |w 0| + |w 1| = 1 := by omega
  have hcases : (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = -1 ∧ w 1 = 0) ∨
      (w 0 = 0 ∧ w 1 = 1) ∨ (w 0 = 0 ∧ w 1 = -1) := by
    rcases abs_cases (w 0) with ⟨h0a, _⟩ | ⟨h0a, _⟩ <;>
    rcases abs_cases (w 1) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;> omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]

lemma decomp_four_of_highest_eps0 {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hcont : ∀ v, Continuous (fun g => ρ g v))
    (hhw : IsHighestWeight ρ (epsilon (⟨0, by decide⟩ : Fin 2))) :
    ∀ v : Fin d → ℂ, ∃ v1 v2 v3 v4 : Fin d → ℂ,
      v = v1 + v2 + v3 + v4 ∧
      IsTorusFixedVec ρ ![1, 0] v1 ∧
      IsTorusFixedVec ρ ![-1, 0] v2 ∧
      IsTorusFixedVec ρ ![0, 1] v3 ∧
      IsTorusFixedVec ρ ![0, -1] v4 := by
  let D : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∃ v1 v2 v3 v4 : Fin d → ℂ,
        v = v1 + v2 + v3 + v4 ∧
        IsTorusFixedVec ρ ![1, 0] v1 ∧ IsTorusFixedVec ρ ![-1, 0] v2 ∧
        IsTorusFixedVec ρ ![0, 1] v3 ∧ IsTorusFixedVec ρ ![0, -1] v4}
      zero_mem' := ⟨0, 0, 0, 0, by simp,
        fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
      add_mem' := by
        rintro a b ⟨a1, a2, a3, a4, rfl, ha1, ha2, ha3, ha4⟩ ⟨b1, b2, b3, b4, rfl, hb1, hb2, hb3, hb4⟩
        refine ⟨a1 + b1, a2 + b2, a3 + b3, a4 + b4, by abel, ?_, ?_, ?_, ?_⟩
        · intro t₀ t₁; rw [map_add, ha1, hb1, smul_add]
        · intro t₀ t₁; rw [map_add, ha2, hb2, smul_add]
        · intro t₀ t₁; rw [map_add, ha3, hb3, smul_add]
        · intro t₀ t₁; rw [map_add, ha4, hb4, smul_add]
      smul_mem' := by
        rintro c a ⟨a1, a2, a3, a4, rfl, ha1, ha2, ha3, ha4⟩
        refine ⟨c • a1, c • a2, c • a3, c • a4, by simp [smul_add], ?_, ?_, ?_, ?_⟩
        · intro t₀ t₁; rw [map_smul, ha1, smul_comm]
        · intro t₀ t₁; rw [map_smul, ha2, smul_comm]
        · intro t₀ t₁; rw [map_smul, ha3, smul_comm]
        · intro t₀ t₁; rw [map_smul, ha4, smul_comm] }
  have hspan_le : Submodule.span ℂ {v : Fin d → ℂ | ∃ w : Fin 2 → ℤ, IsTorusFixedVec ρ w v} ≤ D := by
    rw [Submodule.span_le]
    rintro v ⟨w, hw⟩
    by_cases hv : v = 0
    · rw [hv]; exact D.zero_mem
    · rcases weights_of_highest_eps0 ρ hhw (isTorusWeight_of_fixedVec ρ hv hw) with rfl | rfl | rfl | rfl
      · exact ⟨v, 0, 0, 0, by simp, hw, fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
      · exact ⟨0, v, 0, 0, by simp, fun _ _ => by simp, hw, fun _ _ => by simp, fun _ _ => by simp⟩
      · exact ⟨0, 0, v, 0, by simp, fun _ _ => by simp, fun _ _ => by simp, hw, fun _ _ => by simp⟩
      · exact ⟨0, 0, 0, v, by simp, fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp, hw⟩
  have htop : (⊤ : Submodule ℂ (Fin d → ℂ)) ≤ D :=
    le_trans (torus_weight_span ρ hcont ⊤ (fun _ _ _ _ => trivial)) hspan_le
  intro v
  exact htop (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ (Fin d → ℂ)))

lemma circle_exp_add_inv (φ : ℝ) :
    (Circle.exp φ : ℂ) + ((Circle.exp φ : ℂ))⁻¹ = (2 * Real.cos φ : ℂ) := by
  rw [← circle_coe_inv, Circle.coe_inv_eq_conj, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma rep_std_iso_of_highest_eps0 {d : ℕ} (ρ : Representation ℂ (CompactSp 2) (Fin d → ℂ))
    (hcont : ∀ v, Continuous (fun g => ρ g v))
    (hsimple : IsSimpleModule (MonoidAlgebra ℂ (CompactSp 2)) ρ.asModule)
    (hhw : IsHighestWeight ρ (epsilon (⟨0, by decide⟩ : Fin 2))) :
    ∃ Φ : (Idx2 → ℂ) ≃ₗ[ℂ] (Fin d → ℂ),
      ∀ (g : CompactSp 2) (z : Idx2 → ℂ), Φ ((matrixOf g).mulVec z) = ρ g (Φ z) := by
  have hdec := decomp_four_of_highest_eps0 ρ hcont hhw
  -- Characterize W1 = V_{1,0} + V_{-1,0} and W2 = V_{0,1} + V_{0,-1} via embT 1 (-1) and embT (-1) 1
  have hneg_t1 : ∀ v : Fin d → ℂ,
      (ρ (embT 1 (-1)) v = v ↔ ∃ v1 v2, v = v1 + v2 ∧ IsTorusFixedVec ρ ![1, 0] v1 ∧ IsTorusFixedVec ρ ![-1, 0] v2) := by
    intro v
    constructor
    · intro hv
      obtain ⟨v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩ := hdec v
      have hev : ρ (embT 1 (-1)) (v1 + v2 + v3 + v4) = v1 + v2 - v3 - v4 := by
        simp only [map_add, h1, h2, h3, h4, Matrix.cons_val_zero, Matrix.cons_val_one,
          Circle.coe_one, zpow_one, zpow_neg, zpow_zero, one_mul, mul_one,
          Circle.coe_neg, inv_neg, inv_one, one_smul, neg_smul]
        abel
      rw [hev] at hv
      have h34 : v3 + v4 = 0 := by
        have h2x : (2 : ℂ) • (v3 + v4) = 0 := by
          have := congrArg (fun x => (v1 + v2 + v3 + v4) - x) hv
          simp only [sub_self] at this
          calc (2 : ℂ) • (v3 + v4) = (v1 + v2 + v3 + v4) - (v1 + v2 - v3 - v4) := by
                rw [two_smul]; abel
            _ = 0 := this
        exact (smul_eq_zero.mp h2x).resolve_left (by norm_num)
      refine ⟨v1, v2, ?_, h1, h2⟩
      calc v1 + v2 + v3 + v4 = v1 + v2 + (v3 + v4) := by abel
        _ = v1 + v2 := by rw [h34, add_zero]
    · rintro ⟨v1, v2, rfl, h1, h2⟩
      simp [map_add, h1, h2]
  have hneg_t0 : ∀ v : Fin d → ℂ,
      (ρ (embT (-1) 1) v = v ↔ ∃ v3 v4, v = v3 + v4 ∧ IsTorusFixedVec ρ ![0, 1] v3 ∧ IsTorusFixedVec ρ ![0, -1] v4) := by
    intro v
    constructor
    · intro hv
      obtain ⟨v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩ := hdec v
      have hev : ρ (embT (-1) 1) (v1 + v2 + v3 + v4) = -v1 - v2 + v3 + v4 := by
        simp only [map_add, h1, h2, h3, h4, Matrix.cons_val_zero, Matrix.cons_val_one,
          Circle.coe_one, zpow_one, zpow_neg, zpow_zero, one_mul, mul_one,
          Circle.coe_neg, inv_neg, inv_one, one_smul, neg_smul]
        abel
      rw [hev] at hv
      have h12 : v1 + v2 = 0 := by
        have h2x : (2 : ℂ) • (v1 + v2) = 0 := by
          have := congrArg (fun x => (v1 + v2 + v3 + v4) - x) hv
          simp only [sub_self] at this
          calc (2 : ℂ) • (v1 + v2) = (v1 + v2 + v3 + v4) - (-v1 - v2 + v3 + v4) := by
                rw [two_smul]; abel
            _ = 0 := this
        exact (smul_eq_zero.mp h2x).resolve_left (by norm_num)
      refine ⟨v3, v4, ?_, h3, h4⟩
      calc v1 + v2 + v3 + v4 = (v1 + v2) + (v3 + v4) := by abel
        _ = v3 + v4 := by rw [h12, zero_add]
    · rintro ⟨v3, v4, rfl, h3, h4⟩
      simp [map_add, h3, h4]
  have hneg_both : ∀ v : Fin d → ℂ, ρ (embT (-1) (-1)) v = -v := by
    intro v
    obtain ⟨v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩ := hdec v
    simp only [map_add, h1, h2, h3, h4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Circle.coe_neg, Circle.coe_one, zpow_one, zpow_neg, zpow_zero, one_mul, mul_one,
      inv_neg, inv_one, neg_smul, one_smul]
    abel
  -- Action of R1 θ on W2 (trivial) and on W1 (cos θ • v + sin θ • ρ w0 v)
  have hR1_on_W2 : ∀ (θ : ℝ) (v : Fin d → ℂ), ρ (embT (-1) 1) v = v → ρ (R1 θ) v = v := by
    intro θ v hv
    have hv_t1 : ρ (embT 1 (-1)) v = -v := by
      obtain ⟨v3, v4, rfl, h3, h4⟩ := (hneg_t0 v).mp hv
      simp [map_add, h3, h4]; abel
    have hCinv : ρ (embT 1 (-1)) (ρ C1⁻¹ v) = -(ρ C1⁻¹ v) := by
      have hcomm : embT 1 (-1) * C1⁻¹ = C1⁻¹ * embT 1 (-1) := by
        have := C1_comm_embT (-1)
        calc embT 1 (-1) * C1⁻¹ = C1⁻¹ * (C1 * embT 1 (-1)) * C1⁻¹ := by group
          _ = C1⁻¹ * (embT 1 (-1) * C1) * C1⁻¹ := by rw [this]
          _ = C1⁻¹ * embT 1 (-1) := by group
      calc ρ (embT 1 (-1)) (ρ C1⁻¹ v) = ρ (embT 1 (-1) * C1⁻¹) v := by rw [map_mul]; rfl
        _ = ρ (C1⁻¹ * embT 1 (-1)) v := by rw [hcomm]
        _ = ρ C1⁻¹ (ρ (embT 1 (-1)) v) := by rw [map_mul]; rfl
        _ = -(ρ C1⁻¹ v) := by rw [hv_t1, map_neg]
    have hCinv_W2 : ρ (embT (-1) 1) (ρ C1⁻¹ v) = ρ C1⁻¹ v := by
      have h1 : ρ (embT (-1) 1) (ρ C1⁻¹ v) = ρ (embT (-1) (-1) * embT 1 (-1)) (ρ C1⁻¹ v) := by
        rw [embT_mul]; simp
      rw [h1, map_mul, Module.End.mul_apply, hCinv, map_neg, hneg_both, neg_neg]
    obtain ⟨a3, a4, ha, h3, h4⟩ := (hneg_t0 (ρ C1⁻¹ v)).mp hCinv_W2
    have hdiag : ρ (embT (Circle.exp θ) 1) (ρ C1⁻¹ v) = ρ C1⁻¹ v := by
      rw [ha]; simp [map_add, h3, h4]
    calc ρ (R1 θ) v = ρ (C1 * embT (Circle.exp θ) 1 * C1⁻¹) v := by rw [C1_conj_diag]
      _ = ρ C1 (ρ (embT (Circle.exp θ) 1) (ρ C1⁻¹ v)) := by rw [map_mul, map_mul]; rfl
      _ = ρ C1 (ρ C1⁻¹ v) := by rw [hdiag]
      _ = v := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hR1_on_W1 : ∀ (θ : ℝ) (v : Fin d → ℂ), ρ (embT 1 (-1)) v = v →
      ρ (R1 θ) v = (Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • ρ w0 v := by
    have hsum : ∀ (φ : ℝ) (x : Fin d → ℂ), ρ (embT 1 (-1)) x = x →
        ρ (R1 φ) x + ρ (R1 (-φ)) x = (2 * Real.cos φ : ℂ) • x := by
      intro φ x hx
      have hCinv : ρ (embT 1 (-1)) (ρ C1⁻¹ x) = ρ C1⁻¹ x := by
        have hcomm : embT 1 (-1) * C1⁻¹ = C1⁻¹ * embT 1 (-1) := by
          have := C1_comm_embT (-1)
          calc embT 1 (-1) * C1⁻¹ = C1⁻¹ * (C1 * embT 1 (-1)) * C1⁻¹ := by group
            _ = C1⁻¹ * (embT 1 (-1) * C1) * C1⁻¹ := by rw [this]
            _ = C1⁻¹ * embT 1 (-1) := by group
        calc ρ (embT 1 (-1)) (ρ C1⁻¹ x) = ρ (embT 1 (-1) * C1⁻¹) x := by rw [map_mul]; rfl
          _ = ρ (C1⁻¹ * embT 1 (-1)) x := by rw [hcomm]
          _ = ρ C1⁻¹ (ρ (embT 1 (-1)) x) := by rw [map_mul]; rfl
          _ = ρ C1⁻¹ x := by rw [hx]
      obtain ⟨a1, a2, ha, h1, h2⟩ := (hneg_t1 (ρ C1⁻¹ x)).mp hCinv
      have hdiag_sum : ρ (embT (Circle.exp φ) 1) (ρ C1⁻¹ x) +
          ρ (embT (Circle.exp (-φ)) 1) (ρ C1⁻¹ x) = (2 * Real.cos φ : ℂ) • ρ C1⁻¹ x := by
        rw [ha, Circle.exp_neg]
        simp only [map_add, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
          zpow_one, zpow_neg, zpow_zero, mul_one, circle_coe_inv, inv_inv]
        have hcs := circle_exp_add_inv φ
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (a1 k + a2 k) * hcs
      have hC := congrArg (ρ C1) hdiag_sum
      simp only [map_add, map_smul] at hC
      have hL1 : ρ C1 (ρ (embT (Circle.exp φ) 1) (ρ C1⁻¹ x)) = ρ (R1 φ) x := by
        rw [← C1_conj_diag φ, map_mul, map_mul]; rfl
      have hL2 : ρ C1 (ρ (embT (Circle.exp (-φ)) 1) (ρ C1⁻¹ x)) = ρ (R1 (-φ)) x := by
        rw [← C1_conj_diag (-φ), map_mul, map_mul]; rfl
      have hR : ρ C1 (ρ C1⁻¹ x) = x := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hL1, hL2, hR] at hC
      exact hC
    intro θ v hv
    have hw0_W1 : ρ (embT 1 (-1)) (ρ w0 v) = ρ w0 v := by
      have hcomm : embT 1 (-1) * w0 = w0 * embT 1 (-1) := by
        have := w0_conj_embT 1 (-1)
        simp only [inv_one] at this
        calc embT 1 (-1) * w0 = (w0 * embT 1 (-1) * w0⁻¹) * w0 := by rw [this]
          _ = w0 * embT 1 (-1) := by group
      calc ρ (embT 1 (-1)) (ρ w0 v) = ρ (embT 1 (-1) * w0) v := by rw [map_mul]; rfl
        _ = ρ (w0 * embT 1 (-1)) v := by rw [hcomm]
        _ = ρ w0 (ρ (embT 1 (-1)) v) := by rw [map_mul]; rfl
        _ = ρ w0 v := by rw [hv]
    have hA := hsum θ v hv
    have hB := hsum (θ - Real.pi / 2) (ρ w0 v) hw0_W1
    have hB1 : ρ (R1 (θ - Real.pi / 2)) (ρ w0 v) = ρ (R1 θ) v := by
      rw [← Module.End.mul_apply, ← map_mul, w0, ← R1_add, sub_add_cancel]
    have hB2 : ρ (R1 (-(θ - Real.pi / 2))) (ρ w0 v) = -ρ (R1 (-θ)) v := by
      have h1 : R1 (-(θ - Real.pi / 2)) * w0 = R1 (-θ) * embT (-1) 1 := by
        rw [w0, ← R1_add, show -(θ - Real.pi / 2) + Real.pi / 2 = -θ + Real.pi by ring,
          R1_add, R1_pi]
      have hv_neg : ρ (embT (-1) 1) v = -v := by
        obtain ⟨v1, v2, rfl, h1, h2⟩ := (hneg_t1 v).mp hv
        simp [map_add, h1, h2]; abel
      rw [← Module.End.mul_apply, ← map_mul, h1, map_mul, Module.End.mul_apply, hv_neg, map_neg]
    rw [hB1, hB2, Real.cos_sub_pi_div_two] at hB
    have hadd : (2 : ℂ) • ρ (R1 θ) v = (2 : ℂ) • ((Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • ρ w0 v) := by
      calc (2 : ℂ) • ρ (R1 θ) v
          = (ρ (R1 θ) v + ρ (R1 (-θ)) v) + (ρ (R1 θ) v + -ρ (R1 (-θ)) v) := by
              rw [two_smul]; abel
        _ = (2 * Real.cos θ : ℂ) • v + (2 * Real.sin θ : ℂ) • ρ w0 v := by rw [hA, hB]
        _ = (2 : ℂ) • ((Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • ρ w0 v) := by
              ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact smul_right_injective (Fin d → ℂ) (by norm_num : (2 : ℂ) ≠ 0) hadd
  -- Action of R2 θ on W1 (trivial) and on W2 (cos θ • v + sin θ • ρ w1 v)
  have hR2_on_W1 : ∀ (θ : ℝ) (v : Fin d → ℂ), ρ (embT 1 (-1)) v = v → ρ (R2 θ) v = v := by
    intro θ v hv
    have hv_t0 : ρ (embT (-1) 1) v = -v := by
      obtain ⟨v1, v2, rfl, h1, h2⟩ := (hneg_t1 v).mp hv
      simp [map_add, h1, h2]; abel
    have hCinv : ρ (embT (-1) 1) (ρ C2⁻¹ v) = -(ρ C2⁻¹ v) := by
      have hcomm : embT (-1) 1 * C2⁻¹ = C2⁻¹ * embT (-1) 1 := by
        have := C2_comm_embT (-1)
        calc embT (-1) 1 * C2⁻¹ = C2⁻¹ * (C2 * embT (-1) 1) * C2⁻¹ := by group
          _ = C2⁻¹ * (embT (-1) 1 * C2) * C2⁻¹ := by rw [this]
          _ = C2⁻¹ * embT (-1) 1 := by group
      calc ρ (embT (-1) 1) (ρ C2⁻¹ v) = ρ (embT (-1) 1 * C2⁻¹) v := by rw [map_mul]; rfl
        _ = ρ (C2⁻¹ * embT (-1) 1) v := by rw [hcomm]
        _ = ρ C2⁻¹ (ρ (embT (-1) 1) v) := by rw [map_mul]; rfl
        _ = -(ρ C2⁻¹ v) := by rw [hv_t0, map_neg]
    have hCinv_W1 : ρ (embT 1 (-1)) (ρ C2⁻¹ v) = ρ C2⁻¹ v := by
      have h1 : ρ (embT 1 (-1)) (ρ C2⁻¹ v) = ρ (embT (-1) (-1) * embT (-1) 1) (ρ C2⁻¹ v) := by
        rw [embT_mul]; simp
      rw [h1, map_mul, Module.End.mul_apply, hCinv, map_neg, hneg_both, neg_neg]
    obtain ⟨a1, a2, ha, h1, h2⟩ := (hneg_t1 (ρ C2⁻¹ v)).mp hCinv_W1
    have hdiag : ρ (embT 1 (Circle.exp θ)) (ρ C2⁻¹ v) = ρ C2⁻¹ v := by
      rw [ha]; simp [map_add, h1, h2]
    calc ρ (R2 θ) v = ρ (C2 * embT 1 (Circle.exp θ) * C2⁻¹) v := by rw [C2_conj_diag]
      _ = ρ C2 (ρ (embT 1 (Circle.exp θ)) (ρ C2⁻¹ v)) := by rw [map_mul, map_mul]; rfl
      _ = ρ C2 (ρ C2⁻¹ v) := by rw [hdiag]
      _ = v := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hR2_on_W2 : ∀ (θ : ℝ) (v : Fin d → ℂ), ρ (embT (-1) 1) v = v →
      ρ (R2 θ) v = (Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • ρ w1 v := by
    have hsum : ∀ (φ : ℝ) (x : Fin d → ℂ), ρ (embT (-1) 1) x = x →
        ρ (R2 φ) x + ρ (R2 (-φ)) x = (2 * Real.cos φ : ℂ) • x := by
      intro φ x hx
      have hCinv : ρ (embT (-1) 1) (ρ C2⁻¹ x) = ρ C2⁻¹ x := by
        have hcomm : embT (-1) 1 * C2⁻¹ = C2⁻¹ * embT (-1) 1 := by
          have := C2_comm_embT (-1)
          calc embT (-1) 1 * C2⁻¹ = C2⁻¹ * (C2 * embT (-1) 1) * C2⁻¹ := by group
            _ = C2⁻¹ * (embT (-1) 1 * C2) * C2⁻¹ := by rw [this]
            _ = C2⁻¹ * embT (-1) 1 := by group
        calc ρ (embT (-1) 1) (ρ C2⁻¹ x) = ρ (embT (-1) 1 * C2⁻¹) x := by rw [map_mul]; rfl
          _ = ρ (C2⁻¹ * embT (-1) 1) x := by rw [hcomm]
          _ = ρ C2⁻¹ (ρ (embT (-1) 1) x) := by rw [map_mul]; rfl
          _ = ρ C2⁻¹ x := by rw [hx]
      obtain ⟨a3, a4, ha, h3, h4⟩ := (hneg_t0 (ρ C2⁻¹ x)).mp hCinv
      have hdiag_sum : ρ (embT 1 (Circle.exp φ)) (ρ C2⁻¹ x) +
          ρ (embT 1 (Circle.exp (-φ))) (ρ C2⁻¹ x) = (2 * Real.cos φ : ℂ) • ρ C2⁻¹ x := by
        rw [ha, Circle.exp_neg]
        simp only [map_add, h3, h4, Matrix.cons_val_zero, Matrix.cons_val_one,
          zpow_one, zpow_neg, zpow_zero, one_mul, circle_coe_inv, inv_inv]
        have hcs := circle_exp_add_inv φ
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (a3 k + a4 k) * hcs
      have hC := congrArg (ρ C2) hdiag_sum
      simp only [map_add, map_smul] at hC
      have hL1 : ρ C2 (ρ (embT 1 (Circle.exp φ)) (ρ C2⁻¹ x)) = ρ (R2 φ) x := by
        rw [← C2_conj_diag φ, map_mul, map_mul]; rfl
      have hL2 : ρ C2 (ρ (embT 1 (Circle.exp (-φ))) (ρ C2⁻¹ x)) = ρ (R2 (-φ)) x := by
        rw [← C2_conj_diag (-φ), map_mul, map_mul]; rfl
      have hR : ρ C2 (ρ C2⁻¹ x) = x := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hL1, hL2, hR] at hC
      exact hC
    intro θ v hv
    have hw1_W2 : ρ (embT (-1) 1) (ρ w1 v) = ρ w1 v := by
      have hcomm : embT (-1) 1 * w1 = w1 * embT (-1) 1 := by
        have := w1_conj_embT (-1) 1
        simp only [inv_one] at this
        calc embT (-1) 1 * w1 = (w1 * embT (-1) 1 * w1⁻¹) * w1 := by rw [this]
          _ = w1 * embT (-1) 1 := by group
      calc ρ (embT (-1) 1) (ρ w1 v) = ρ (embT (-1) 1 * w1) v := by rw [map_mul]; rfl
        _ = ρ (w1 * embT (-1) 1) v := by rw [hcomm]
        _ = ρ w1 (ρ (embT (-1) 1) v) := by rw [map_mul]; rfl
        _ = ρ w1 v := by rw [hv]
    have hA := hsum θ v hv
    have hB := hsum (θ - Real.pi / 2) (ρ w1 v) hw1_W2
    have hB1 : ρ (R2 (θ - Real.pi / 2)) (ρ w1 v) = ρ (R2 θ) v := by
      rw [← Module.End.mul_apply, ← map_mul, w1, ← R2_add, sub_add_cancel]
    have hB2 : ρ (R2 (-(θ - Real.pi / 2))) (ρ w1 v) = -ρ (R2 (-θ)) v := by
      have h1 : R2 (-(θ - Real.pi / 2)) * w1 = R2 (-θ) * embT 1 (-1) := by
        rw [w1, ← R2_add, show -(θ - Real.pi / 2) + Real.pi / 2 = -θ + Real.pi by ring,
          R2_add, R2_pi]
      have hv_neg : ρ (embT 1 (-1)) v = -v := by
        obtain ⟨v3, v4, rfl, h3, h4⟩ := (hneg_t0 v).mp hv
        simp [map_add, h3, h4]; abel
      rw [← Module.End.mul_apply, ← map_mul, h1, map_mul, Module.End.mul_apply, hv_neg, map_neg]
    rw [hB1, hB2, Real.cos_sub_pi_div_two] at hB
    have hadd : (2 : ℂ) • ρ (R2 θ) v = (2 : ℂ) • ((Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • ρ w1 v) := by
      calc (2 : ℂ) • ρ (R2 θ) v
          = (ρ (R2 θ) v + ρ (R2 (-θ)) v) + (ρ (R2 θ) v + -ρ (R2 (-θ)) v) := by
              rw [two_smul]; abel
        _ = (2 * Real.cos θ : ℂ) • v + (2 * Real.sin θ : ℂ) • ρ w1 v := by rw [hA, hB]
        _ = (2 : ℂ) • ((Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • ρ w1 v) := by
              ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact smul_right_injective (Fin d → ℂ) (by norm_num : (2 : ℂ) ≠ 0) hadd
  -- Action of embSO2 θ on ALL vectors
  have hSO2_all : ∀ (θ : ℝ) (v : Fin d → ℂ),
      ρ (embSO2 θ) v = (Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • ρ s1 v := by
    have hsum : ∀ (φ : ℝ) (x : Fin d → ℂ),
        ρ (embSO2 φ) x + ρ (embSO2 (-φ)) x = (2 * Real.cos φ : ℂ) • x := by
      intro φ x
      obtain ⟨a1, a2, a3, a4, ha, h1, h2, h3, h4⟩ := hdec (ρ CU⁻¹ x)
      have hdiag_sum : ρ (embT (Circle.exp φ) (Circle.exp φ)⁻¹) (ρ CU⁻¹ x) +
          ρ (embT (Circle.exp (-φ)) (Circle.exp (-φ))⁻¹) (ρ CU⁻¹ x) = (2 * Real.cos φ : ℂ) • ρ CU⁻¹ x := by
        rw [ha, Circle.exp_neg, inv_inv]
        simp only [map_add, h1, h2, h3, h4, Matrix.cons_val_zero, Matrix.cons_val_one,
          zpow_one, zpow_neg, zpow_zero, one_mul, mul_one, circle_coe_inv, inv_inv]
        have hcs := circle_exp_add_inv φ
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (a1 k + a2 k + a3 k + a4 k) * hcs
      have hC := congrArg (ρ CU) hdiag_sum
      simp only [map_add, map_smul] at hC
      have hL1 : ρ CU (ρ (embT (Circle.exp φ) (Circle.exp φ)⁻¹) (ρ CU⁻¹ x)) = ρ (embSO2 φ) x := by
        rw [← CU_conj_diag φ, map_mul, map_mul]; rfl
      have hL2 : ρ CU (ρ (embT (Circle.exp (-φ)) (Circle.exp (-φ))⁻¹) (ρ CU⁻¹ x)) = ρ (embSO2 (-φ)) x := by
        rw [← CU_conj_diag (-φ), map_mul, map_mul]; rfl
      have hR : ρ CU (ρ CU⁻¹ x) = x := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hL1, hL2, hR] at hC
      exact hC
    intro θ v
    have hA := hsum θ v
    have hB := hsum (θ - Real.pi / 2) (ρ s1 v)
    have hB1 : ρ (embSO2 (θ - Real.pi / 2)) (ρ s1 v) = ρ (embSO2 θ) v := by
      rw [← Module.End.mul_apply, ← map_mul, s1, ← embSO2_add, sub_add_cancel]
    have hB2 : ρ (embSO2 (-(θ - Real.pi / 2))) (ρ s1 v) = -ρ (embSO2 (-θ)) v := by
      have h1 : embSO2 (-(θ - Real.pi / 2)) * s1 = embSO2 (-θ) * embT (-1) (-1) := by
        rw [s1, ← embSO2_add, show -(θ - Real.pi / 2) + Real.pi / 2 = -θ + Real.pi by ring,
          embSO2_add, embSO2_pi]
      rw [← Module.End.mul_apply, ← map_mul, h1, map_mul, Module.End.mul_apply, hneg_both, map_neg]
    rw [hB1, hB2, Real.cos_sub_pi_div_two] at hB
    have hadd : (2 : ℂ) • ρ (embSO2 θ) v = (2 : ℂ) • ((Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • ρ s1 v) := by
      calc (2 : ℂ) • ρ (embSO2 θ) v
          = (ρ (embSO2 θ) v + ρ (embSO2 (-θ)) v) + (ρ (embSO2 θ) v + -ρ (embSO2 (-θ)) v) := by
              rw [two_smul]; abel
        _ = (2 * Real.cos θ : ℂ) • v + (2 * Real.sin θ : ℂ) • ρ s1 v := by rw [hA, hB]
        _ = (2 : ℂ) • ((Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • ρ s1 v) := by
              ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact smul_right_injective (Fin d → ℂ) (by norm_num : (2 : ℂ) ≠ 0) hadd
  -- Build the 4D equivariant isomorphism Φ : (Idx2 → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)
  obtain ⟨u, hu_ne, hu_fix⟩ := isTorusFixedVec_of_isTorusWeight ρ hhw.1
  have hu_fix' : IsTorusFixedVec ρ ![1, 0] u := by
    intro t₀ t₁
    have := hu_fix t₀ t₁
    simpa [epsilon] using this
  let e0 : Fin d → ℂ := u
  let e1 : Fin d → ℂ := ρ s1 u
  let e2 : Fin d → ℂ := ρ w0 u
  let e3 : Fin d → ℂ := ρ w1 (ρ s1 u)
  have he0_w : IsTorusFixedVec ρ ![1, 0] e0 := hu_fix'
  have he1_w : IsTorusFixedVec ρ ![0, 1] e1 := by
    simpa using weight_conj_s1 ρ hu_fix'
  have he2_w : IsTorusFixedVec ρ ![-1, 0] e2 := by
    simpa using weight_conj_w0 ρ hu_fix'
  have he3_w : IsTorusFixedVec ρ ![0, -1] e3 := by
    simpa using weight_conj_w1 ρ he1_w
  have hw0_e0 : ρ w0 e0 = e2 := rfl
  have hw0_e2 : ρ w0 e2 = -e0 := by
    calc ρ w0 e2 = ρ (w0 * w0) e0 := by rw [map_mul]; rfl
      _ = ρ (embT (-1) 1) e0 := by rw [w0_sq]
      _ = -e0 := by rw [he0_w (-1) 1]; simp
  have hw1_e1 : ρ w1 e1 = e3 := rfl
  have hw1_e3 : ρ w1 e3 = -e1 := by
    calc ρ w1 e3 = ρ (w1 * w1) e1 := by rw [map_mul]; rfl
      _ = ρ (embT 1 (-1)) e1 := by rw [w1_sq]
      _ = -e1 := by rw [he1_w 1 (-1)]; simp
  have hs1_e0 : ρ s1 e0 = e1 := rfl
  have hs1_e1 : ρ s1 e1 = -e0 := by
    calc ρ s1 e1 = ρ (s1 * s1) e0 := by rw [map_mul]; rfl
      _ = ρ (embT (-1) (-1)) e0 := by rw [s1_sq]
      _ = -e0 := hneg_both e0
  have hs1_e2 : ρ s1 e2 = e3 := by
    calc ρ s1 e2 = ρ (s1 * w0) e0 := by rw [map_mul]; rfl
      _ = ρ (w1 * s1) e0 := by rw [s1_mul_w0]
      _ = e3 := by rw [map_mul]; rfl
  have hs1_e3 : ρ s1 e3 = -e2 := by
    calc ρ s1 e3 = ρ s1 (ρ s1 e2) := by rw [hs1_e2]
      _ = ρ (s1 * s1) e2 := by rw [map_mul]; rfl
      _ = ρ (embT (-1) (-1)) e2 := by rw [s1_sq]
      _ = -e2 := hneg_both e2
  let Φlin : (Idx2 → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun z => z (Sum.inl 0) • e0 + z (Sum.inl 1) • e1 + z (Sum.inr 0) • e2 + z (Sum.inr 1) • e3
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  let hEqSub : Subgroup (CompactSp 2) :=
    { carrier := {g | ∀ z : Idx2 → ℂ, Φlin ((matrixOf g).mulVec z) = ρ g (Φlin z)}
      one_mem' := fun z => by simp [matrixOf_one]
      mul_mem' := by
        intro g₁ g₂ h1 h2 z
        rw [matrixOf_mul, ← Matrix.mulVec_mulVec, h1, h2, map_mul]; rfl
      inv_mem' := by
        intro g hg z
        have h1 := congrArg (ρ g⁻¹) (hg ((matrixOf g⁻¹).mulVec z))
        rw [Matrix.mulVec_mulVec, ← matrixOf_mul, mul_inv_cancel, matrixOf_one, Matrix.one_mulVec] at h1
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
        exact h1.symm }
  have hequiv : ∀ (g : CompactSp 2) (z : Idx2 → ℂ), Φlin ((matrixOf g).mulVec z) = ρ g (Φlin z) := by
    have hle : Ggen ≤ hEqSub := by
      rw [Ggen, Subgroup.closure_le]
      rintro g (((⟨⟨t₀, t₁⟩, rfl⟩ | ⟨θ, rfl⟩) | ⟨θ, rfl⟩) | ⟨θ, rfl⟩) z
      · -- embT t₀ t₁
        simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
          he0_w, he1_w, he2_w, he3_w, Matrix.cons_val_zero, Matrix.cons_val_one,
          zpow_one, zpow_neg, zpow_zero, mul_one, one_mul,
          matrixOf_embT, torusDiagonal, Matrix.mulVec_diagonal,
          Sum.elim_inl, Sum.elim_inr, circle_coe_inv]
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · -- R1 θ
        have h0 : ρ (R1 θ) e0 = (Real.cos θ : ℂ) • e0 + (Real.sin θ : ℂ) • e2 := by
          rw [hR1_on_W1 θ e0 (by rw [he0_w 1 (-1)]; simp), hw0_e0]
        have h1 : ρ (R1 θ) e1 = e1 := hR1_on_W2 θ e1 (by rw [he1_w (-1) 1]; simp)
        have h2 : ρ (R1 θ) e2 = (Real.cos θ : ℂ) • e2 + (Real.sin θ : ℂ) • (-e0) := by
          rw [hR1_on_W1 θ e2 (by rw [he2_w 1 (-1)]; simp), hw0_e2]
        have h3 : ρ (R1 θ) e3 = e3 := hR1_on_W2 θ e3 (by rw [he3_w (-1) 1]; simp)
        simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, h0, h1, h2, h3]
        simp only [R1, embSU1, matSU1, matrixOf_mkSp2,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.of_apply,
          Complex.star_def, Complex.conj_ofReal]
        ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      · -- R2 θ
        have h0 : ρ (R2 θ) e0 = e0 := hR2_on_W1 θ e0 (by rw [he0_w 1 (-1)]; simp)
        have h1 : ρ (R2 θ) e1 = (Real.cos θ : ℂ) • e1 + (Real.sin θ : ℂ) • e3 := by
          rw [hR2_on_W2 θ e1 (by rw [he1_w (-1) 1]; simp), hw1_e1]
        have h2 : ρ (R2 θ) e2 = e2 := hR2_on_W1 θ e2 (by rw [he2_w 1 (-1)]; simp)
        have h3 : ρ (R2 θ) e3 = (Real.cos θ : ℂ) • e3 + (Real.sin θ : ℂ) • (-e1) := by
          rw [hR2_on_W2 θ e3 (by rw [he3_w (-1) 1]; simp), hw1_e3]
        simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, h0, h1, h2, h3]
        simp only [R2, embSU2, matSU2, matrixOf_mkSp2,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.of_apply,
          Complex.star_def, Complex.conj_ofReal]
        ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      · -- embSO2 θ
        have h0 : ρ (embSO2 θ) e0 = (Real.cos θ : ℂ) • e0 + (Real.sin θ : ℂ) • e1 := by
          rw [hSO2_all θ e0, hs1_e0]
        have h1 : ρ (embSO2 θ) e1 = (Real.cos θ : ℂ) • e1 + (Real.sin θ : ℂ) • (-e0) := by
          rw [hSO2_all θ e1, hs1_e1]
        have h2 : ρ (embSO2 θ) e2 = (Real.cos θ : ℂ) • e2 + (Real.sin θ : ℂ) • e3 := by
          rw [hSO2_all θ e2, hs1_e2]
        have h3 : ρ (embSO2 θ) e3 = (Real.cos θ : ℂ) • e3 + (Real.sin θ : ℂ) • (-e2) := by
          rw [hSO2_all θ e3, hs1_e3]
        simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, h0, h1, h2, h3]
        simp only [embSO2, matSO2, matrixOf_mkSp2,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.of_apply]
        ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    intro g z
    exact hle (sp2_mem_Ggen g) z
  -- Injectivity of Φlin (4 distinct torus weights)
  have hΦ_inj : Function.Injective Φlin := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hne0 : e0 ≠ 0 := hu_ne
    have hne1 : e1 ≠ 0 := rep_apply_ne_zero ρ s1 hu_ne
    have hne2 : e2 ≠ 0 := rep_apply_ne_zero ρ w0 hu_ne
    have hne3 : e3 ≠ 0 := rep_apply_ne_zero ρ w1 hne1
    have hact : ∀ t₀ t₁ : Circle,
        ((t₀ : ℂ) * z (Sum.inl 0)) • e0 + ((t₁ : ℂ) * z (Sum.inl 1)) • e1 +
        ((t₀ : ℂ)⁻¹ * z (Sum.inr 0)) • e2 + ((t₁ : ℂ)⁻¹ * z (Sum.inr 1)) • e3 = 0 := by
      intro t₀ t₁
      have h1 := congrArg (ρ (embT t₀ t₁)) hz
      simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_zero,
        he0_w, he1_w, he2_w, he3_w, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_one, zpow_neg, zpow_zero, mul_one, one_mul, smul_smul] at h1
      simpa [mul_comm] using h1
    have h11 := hact 1 1
    have hm1 := hact (-1) 1
    have hI1 := hact (Circle.exp (Real.pi / 2)) 1
    have h1I := hact 1 (Circle.exp (Real.pi / 2))
    have hI_val : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hI_inv : (Complex.I : ℂ)⁻¹ = -Complex.I := by simp
    simp only [Circle.coe_one, Circle.coe_neg, inv_one, inv_neg, one_mul, neg_mul,
      hI_val, hI_inv] at h11 hm1 hI1 h1I
    have h02 : z (Sum.inl 0) • e0 + z (Sum.inr 0) • e2 = 0 := by
      have h2x : (2 : ℂ) • (z (Sum.inl 0) • e0 + z (Sum.inr 0) • e2) = 0 := by
        calc (2 : ℂ) • (z (Sum.inl 0) • e0 + z (Sum.inr 0) • e2)
            = (z (Sum.inl 0) • e0 + z (Sum.inl 1) • e1 + z (Sum.inr 0) • e2 + z (Sum.inr 1) • e3) -
              ((-z (Sum.inl 0)) • e0 + z (Sum.inl 1) • e1 + (-z (Sum.inr 0)) • e2 + z (Sum.inr 1) • e3) := by
                simp only [two_smul, neg_smul]; abel
          _ = 0 := by rw [h11, hm1, sub_self]
      exact (smul_eq_zero.mp h2x).resolve_left (by norm_num)
    have h13 : z (Sum.inl 1) • e1 + z (Sum.inr 1) • e3 = 0 := by
      calc z (Sum.inl 1) • e1 + z (Sum.inr 1) • e3
          = (z (Sum.inl 0) • e0 + z (Sum.inl 1) • e1 + z (Sum.inr 0) • e2 + z (Sum.inr 1) • e3) -
            (z (Sum.inl 0) • e0 + z (Sum.inr 0) • e2) := by abel
        _ = 0 := by rw [h11, h02, sub_self]
    have h02I : (Complex.I * z (Sum.inl 0)) • e0 + -(Complex.I * z (Sum.inr 0)) • e2 = 0 := by
      calc (Complex.I * z (Sum.inl 0)) • e0 + -(Complex.I * z (Sum.inr 0)) • e2
          = ((Complex.I * z (Sum.inl 0)) • e0 + z (Sum.inl 1) • e1 +
              -(Complex.I * z (Sum.inr 0)) • e2 + z (Sum.inr 1) • e3) -
            (z (Sum.inl 1) • e1 + z (Sum.inr 1) • e3) := by abel
        _ = 0 := by rw [hI1, h13, sub_self]
    have h13I : (Complex.I * z (Sum.inl 1)) • e1 + -(Complex.I * z (Sum.inr 1)) • e3 = 0 := by
      calc (Complex.I * z (Sum.inl 1)) • e1 + -(Complex.I * z (Sum.inr 1)) • e3
          = (z (Sum.inl 0) • e0 + (Complex.I * z (Sum.inl 1)) • e1 +
              z (Sum.inr 0) • e2 + -(Complex.I * z (Sum.inr 1)) • e3) -
            (z (Sum.inl 0) • e0 + z (Sum.inr 0) • e2) := by abel
        _ = 0 := by rw [h1I, h02, sub_self]
    have hz0 : z (Sum.inl 0) = 0 := by
      have hcomb : (2 * Complex.I * z (Sum.inl 0)) • e0 = 0 := by
        calc (2 * Complex.I * z (Sum.inl 0)) • e0
            = Complex.I • (z (Sum.inl 0) • e0 + z (Sum.inr 0) • e2) +
              ((Complex.I * z (Sum.inl 0)) • e0 + -(Complex.I * z (Sum.inr 0)) • e2) := by
                ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
          _ = 0 := by rw [h02, h02I, smul_zero, add_zero]
      have hmul0 := (smul_eq_zero.mp hcomb).resolve_right hne0
      exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hz2 : z (Sum.inr 0) = 0 := by
      rw [hz0, zero_smul, zero_add] at h02
      exact (smul_eq_zero.mp h02).resolve_right hne2
    have hz1 : z (Sum.inl 1) = 0 := by
      have hcomb : (2 * Complex.I * z (Sum.inl 1)) • e1 = 0 := by
        calc (2 * Complex.I * z (Sum.inl 1)) • e1
            = Complex.I • (z (Sum.inl 1) • e1 + z (Sum.inr 1) • e3) +
              ((Complex.I * z (Sum.inl 1)) • e1 + -(Complex.I * z (Sum.inr 1)) • e3) := by
                ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
          _ = 0 := by rw [h13, h13I, smul_zero, add_zero]
      have hmul0 := (smul_eq_zero.mp hcomb).resolve_right hne1
      exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hz3 : z (Sum.inr 1) = 0 := by
      rw [hz1, zero_smul, zero_add] at h13
      exact (smul_eq_zero.mp h13).resolve_right hne3
    ext r; rcases r with i | i <;> fin_cases i <;> simp [hz0, hz1, hz2, hz3]
  -- Surjectivity of Φlin via IsSimpleModule
  have hΦ_surj : Function.Surjective Φlin := by
    let M : Submodule (MonoidAlgebra ℂ (CompactSp 2)) ρ.asModule :=
      { carrier := {x | ∃ z : Idx2 → ℂ, Φlin z = ρ.asModuleEquiv x}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro x y ⟨zx, hzx⟩ ⟨zy, hzy⟩
          exact ⟨zx + zy, by rw [map_add, hzx, hzy, map_add]⟩
        smul_mem' := by
          rintro r x ⟨zx, hzx⟩
          change ∃ z : Idx2 → ℂ, Φlin z = ρ.asModuleEquiv (r • x)
          refine MonoidAlgebra.induction_on
            (motive := fun r => ∃ z : Idx2 → ℂ, Φlin z = ρ.asModuleEquiv (r • x)) r ?_ ?_ ?_
          · intro g
            refine ⟨(matrixOf g).mulVec zx, ?_⟩
            rw [hequiv g zx, hzx]
            have h1 := Representation.asModuleEquiv_symm_map_rho ρ g (ρ.asModuleEquiv x)
            simp only [LinearEquiv.symm_apply_apply] at h1
            have h2 := congrArg ρ.asModuleEquiv h1
            simp only [LinearEquiv.apply_symm_apply] at h2
            exact h2
          · intro r₁ r₂ ih₁ ih₂
            rw [add_smul]
            rcases ih₁ with ⟨z₁, hz₁⟩
            rcases ih₂ with ⟨z₂, hz₂⟩
            exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, map_add]⟩
          · intro c r₁ ⟨z₁, hz₁⟩
            exact ⟨c • z₁, by rw [map_smul, hz₁, smul_assoc, LinearEquiv.map_smul]⟩ }
    have hM_ne : M ≠ ⊥ := by
      intro hbot
      have hmem : ρ.asModuleEquiv.symm e0 ∈ M := by
        refine ⟨Pi.single (Sum.inl 0) 1, ?_⟩
        simp [Φlin, Pi.single_apply]
      rw [hbot, Submodule.mem_bot] at hmem
      have := congrArg ρ.asModuleEquiv hmem
      simp at this
      exact hu_ne this
    have hM_top : M = ⊤ := (eq_bot_or_eq_top M).resolve_left hM_ne
    intro y
    have hmem : ρ.asModuleEquiv.symm y ∈ M := hM_top ▸ Submodule.mem_top
    rcases hmem with ⟨z, hz⟩
    exact ⟨z, by simpa using hz⟩
  exact ⟨LinearEquiv.ofBijective Φlin ⟨hΦ_inj, hΦ_surj⟩, hequiv⟩

/-! ### Section 4: Explicit 5D irreducible representation rho5 (highest weight eps0 + eps1) -/

def matOf5 : (Fin 5 → ℂ) →ₗ[ℂ] Mat4 where
  toFun x := Matrix.of fun r c =>
    match r, c with
    | Sum.inl 0, Sum.inl 1 => x 0
    | Sum.inl 1, Sum.inl 0 => -x 0
    | Sum.inl 0, Sum.inr 1 => x 1
    | Sum.inr 1, Sum.inl 0 => -x 1
    | Sum.inr 0, Sum.inl 1 => x 2
    | Sum.inl 1, Sum.inr 0 => -x 2
    | Sum.inr 0, Sum.inr 1 => x 3
    | Sum.inr 1, Sum.inr 0 => -x 3
    | Sum.inl 0, Sum.inr 0 => x 4
    | Sum.inr 0, Sum.inl 0 => -x 4
    | Sum.inl 1, Sum.inr 1 => -x 4
    | Sum.inr 1, Sum.inl 1 => x 4
    | _, _ => 0
  map_add' x y := by
    ext r c
    rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
      simp <;> ring
  map_smul' c x := by
    ext r c'
    rcases r with i | i <;> rcases c' with j | j <;> fin_cases i <;> fin_cases j <;>
      simp

def coordOf5 : Mat4 →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun A := ![A (Sum.inl 0) (Sum.inl 1), A (Sum.inl 0) (Sum.inr 1),
    A (Sum.inr 0) (Sum.inl 1), A (Sum.inr 0) (Sum.inr 1), A (Sum.inl 0) (Sum.inr 0)]
  map_add' A B := by ext k; fin_cases k <;> simp
  map_smul' c A := by ext k; fin_cases k <;> simp

lemma coordOf5_matOf5 (x : Fin 5 → ℂ) : coordOf5 (matOf5 x) = x := by
  ext k; fin_cases k <;> simp [coordOf5, matOf5]

lemma matOf5_skew (x : Fin 5 → ℂ) : (matOf5 x)ᵀ = -matOf5 x := by
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matOf5]

lemma matOf5_trace_zero (x : Fin 5 → ℂ) :
    matOf5 x (Sum.inl 0) (Sum.inr 0) + matOf5 x (Sum.inl 1) (Sum.inr 1) = 0 := by
  simp [matOf5]

lemma matOf5_coordOf5_of_skew_trace {A : Mat4} (hskew : Aᵀ = -A)
    (htr : A (Sum.inl 0) (Sum.inr 0) + A (Sum.inl 1) (Sum.inr 1) = 0) :
    matOf5 (coordOf5 A) = A := by
  have hanti : ∀ r c, A c r = -A r c := fun r c => by
    have := congrFun (congrFun hskew r) c
    simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ r, A r r = 0 := fun r => by
    have h1 := hanti r r
    have h2 : (2 : ℂ) * A r r = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h13 : A (Sum.inl 1) (Sum.inr 1) = -A (Sum.inl 0) (Sum.inr 0) := by linear_combination htr
  have h31 : A (Sum.inr 1) (Sum.inl 1) = A (Sum.inl 0) (Sum.inr 0) := by
    rw [hanti (Sum.inl 1) (Sum.inr 1), h13]; ring
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matOf5, coordOf5, hdiag, h13, h31]
  all_goals (try rw [hanti])
  all_goals rw [neg_neg]

lemma trace_J4T_mul_of_skew {A : Mat4} (hskew : Aᵀ = -A) :
    Matrix.trace (J4ᵀ * A) = -2 * (A (Sum.inl 0) (Sum.inr 0) + A (Sum.inl 1) (Sum.inr 1)) := by
  have hanti : ∀ r c, A c r = -A r c := fun r c => by
    have := congrFun (congrFun hskew r) c
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.transpose_apply, J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul,
    neg_mul, add_zero, zero_add]
  rw [hanti (Sum.inl 0) (Sum.inr 0), hanti (Sum.inl 1) (Sum.inr 1)]
  ring

lemma conj_preserves_skew_trace (g : CompactSp 2) {A : Mat4} (hskew : Aᵀ = -A)
    (htr : A (Sum.inl 0) (Sum.inr 0) + A (Sum.inl 1) (Sum.inr 1) = 0) :
    (matrixOf g * A * (matrixOf g)ᵀ)ᵀ = -(matrixOf g * A * (matrixOf g)ᵀ) ∧
    (matrixOf g * A * (matrixOf g)ᵀ) (Sum.inl 0) (Sum.inr 0) +
      (matrixOf g * A * (matrixOf g)ᵀ) (Sum.inl 1) (Sum.inr 1) = 0 := by
  have hsk : (matrixOf g * A * (matrixOf g)ᵀ)ᵀ = -(matrixOf g * A * (matrixOf g)ᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hskew]
    simp [Matrix.mul_assoc]
  refine ⟨hsk, ?_⟩
  have htr_eq : Matrix.trace (J4ᵀ * (matrixOf g * A * (matrixOf g)ᵀ)) = Matrix.trace (J4ᵀ * A) := by
    have hgt : (matrixOf g)ᵀ * J4ᵀ * matrixOf g = J4ᵀ := by
      rw [J4_transpose]
      have := transpose_mem_symplectic (matrixOf_symplectic g)
      calc (matrixOf g)ᵀ * -J4 * matrixOf g = -((matrixOf g)ᵀ * J4 * matrixOf g) := by simp
        _ = -J4 := by rw [this]
    calc Matrix.trace (J4ᵀ * (matrixOf g * A * (matrixOf g)ᵀ))
        = Matrix.trace ((J4ᵀ * matrixOf g * A) * (matrixOf g)ᵀ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((matrixOf g)ᵀ * (J4ᵀ * matrixOf g * A)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((matrixOf g)ᵀ * J4ᵀ * matrixOf g) * A) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (J4ᵀ * A) := by rw [hgt]
  rw [trace_J4T_mul_of_skew hsk, trace_J4T_mul_of_skew hskew, htr] at htr_eq
  have hmul0 : (-2 : ℂ) * ((matrixOf g * A * (matrixOf g)ᵀ) (Sum.inl 0) (Sum.inr 0) +
      (matrixOf g * A * (matrixOf g)ᵀ) (Sum.inl 1) (Sum.inr 1)) = 0 := by
    simpa using htr_eq
  exact (mul_eq_zero.mp hmul0).resolve_left (by norm_num)

def rho5 : Representation ℂ (CompactSp 2) (Fin 5 → ℂ) where
  toFun g :=
    { toFun := fun x => coordOf5 (matrixOf g * matOf5 x * (matrixOf g)ᵀ)
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by simp }
  map_one' := by
    apply LinearMap.ext; intro x
    simp [matrixOf_one, coordOf5_matOf5]
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro x
    change coordOf5 (matrixOf (g₁ * g₂) * matOf5 x * (matrixOf (g₁ * g₂))ᵀ) =
      coordOf5 (matrixOf g₁ * matOf5 (coordOf5 (matrixOf g₂ * matOf5 x * (matrixOf g₂)ᵀ)) * (matrixOf g₁)ᵀ)
    have hpres := conj_preserves_skew_trace g₂ (matOf5_skew x) (matOf5_trace_zero x)
    rw [matOf5_coordOf5_of_skew_trace hpres.1 hpres.2, matrixOf_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

lemma rho5_continuous (v : Fin 5 → ℂ) : Continuous (fun g : CompactSp 2 => rho5 g v) := by
  apply continuous_pi; intro k
  have hm : Continuous (fun g : CompactSp 2 => matrixOf g) := continuous_induced_dom
  have hent : ∀ r c : Idx2, Continuous (fun g : CompactSp 2 => matrixOf g r c) := fun r c =>
    (continuous_apply c).comp ((continuous_apply r).comp hm)
  have hprod : ∀ r c : Idx2, Continuous (fun g : CompactSp 2 => (matrixOf g * matOf5 v * (matrixOf g)ᵀ) r c) := by
    intro r c
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply continuous_finset_sum; intro i _
    apply Continuous.mul _ (hent c i)
    apply continuous_finset_sum; intro j _
    exact (hent r j).mul continuous_const
  fin_cases k <;> simp only [rho5, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, coordOf5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact hprod (Sum.inl 0) (Sum.inl 1)
  · exact hprod (Sum.inl 0) (Sum.inr 1)
  · exact hprod (Sum.inr 0) (Sum.inl 1)
  · exact hprod (Sum.inr 0) (Sum.inr 1)
  · exact hprod (Sum.inl 0) (Sum.inr 0)

def w5 : Fin 5 → (Fin 2 → ℤ) :=
  ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1], ![0, 0]]

lemma rho5_embT_apply (t₀ t₁ : Circle) (x : Fin 5 → ℂ) (k : Fin 5) :
    rho5 (embT t₀ t₁) x k = ((t₀ : ℂ) ^ w5 k 0 * (t₁ : ℂ) ^ w5 k 1) * x k := by
  have hmul0 : (t₀ : ℂ) * (t₀ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast Circle.coe_ne_zero t₀)
  change coordOf5 (matrixOf (embT t₀ t₁) * matOf5 x * (matrixOf (embT t₀ t₁))ᵀ) k = _
  rw [matrixOf_embT]
  fin_cases k <;>
    simp [coordOf5, matOf5, torusDiagonal, w5, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two, circle_coe_inv, hmul0]
  all_goals (try rw [mul_right_comm, hmul0, one_mul])
  all_goals ring

lemma rho5_highestWeight :
    IsHighestWeight rho5 (epsilon (⟨0, by decide⟩ : Fin 2) + epsilon (⟨1, by decide⟩ : Fin 2)) := by
  have hw_eq : epsilon (⟨0, by decide⟩ : Fin 2) + epsilon (⟨1, by decide⟩ : Fin 2) = ![1, 1] := by
    ext i; fin_cases i <;> simp [epsilon]
  rw [hw_eq]
  constructor
  · refine ⟨Pi.single 0 1, by intro h; simpa using congrFun h 0, fun t g hg => ?_⟩
    have hteq : t = ![t 0, t 1] := by ext i; fin_cases i <;> rfl
    have hgeq : g = embT (t 0) (t 1) := by apply ext_matrixOf; rw [hg, hteq]; rfl
    rw [hgeq]
    ext k
    rw [rho5_embT_apply]
    fin_cases k <;> simp [w5, Fin.prod_univ_two, Pi.single_apply]
  · intro other ⟨v, hv_ne, hact⟩
    obtain ⟨k₀, hk0⟩ : ∃ k : Fin 5, v k ≠ 0 := by
      by_contra h0; push Not at h0; exact hv_ne (funext h0)
    have hchar : ∀ t₀ t₁ : Circle,
        (t₀ : ℂ) ^ other 0 * (t₁ : ℂ) ^ other 1 = (t₀ : ℂ) ^ w5 k₀ 0 * (t₁ : ℂ) ^ w5 k₀ 1 := by
      intro t₀ t₁
      have h1 := congrFun (hact ![t₀, t₁] (embT t₀ t₁) rfl) k₀
      rw [rho5_embT_apply, Fin.prod_univ_two] at h1
      exact mul_right_cancel₀ hk0 (by simpa using h1.symm)
    have h0_eq : other 0 = w5 k₀ 0 := by
      have hα : ∀ x : ℝ, Complex.exp ((other 0 : ℂ) * (x * Complex.I)) =
          Complex.exp ((w5 k₀ 0 : ℂ) * (x * Complex.I)) := by
        intro x
        have := hchar (Circle.exp x) 1
        simp only [Circle.coe_one, one_zpow, mul_one, Circle.coe_exp, ← Complex.exp_int_mul] at this
        exact this
      have hdiff : ∀ x : ℝ, Complex.exp (((other 0 - w5 k₀ 0 : ℤ) : ℂ) * (x * Complex.I)) = 1 := by
        intro x
        have h1 := hα x
        have hne : Complex.exp ((w5 k₀ 0 : ℂ) * (x * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
        have h2 : Complex.exp ((other 0 : ℂ) * (x * Complex.I)) /
            Complex.exp ((w5 k₀ 0 : ℂ) * (x * Complex.I)) = 1 := div_eq_one_iff_eq hne |>.mpr h1
        rw [← Complex.exp_sub] at h2
        convert h2 using 2; push_cast; ring
      by_contra hne_int
      have hne_z : (other 0 - w5 k₀ 0 : ℤ) ≠ 0 := sub_ne_zero.mpr hne_int
      let x₀ : ℝ := Real.pi / ((other 0 - w5 k₀ 0 : ℤ) : ℝ)
      have hval := hdiff x₀
      have hcast_ne : ((other 0 - w5 k₀ 0 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hne_z
      have harg : ((other 0 - w5 k₀ 0 : ℤ) : ℂ) * ((x₀ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
        simp only [x₀, Complex.ofReal_div, Complex.ofReal_intCast]
        field_simp [hcast_ne]
      rw [harg, Complex.exp_pi_mul_I] at hval
      norm_num at hval
    have h1_eq : other 1 = w5 k₀ 1 := by
      have hα : ∀ x : ℝ, Complex.exp ((other 1 : ℂ) * (x * Complex.I)) =
          Complex.exp ((w5 k₀ 1 : ℂ) * (x * Complex.I)) := by
        intro x
        have := hchar 1 (Circle.exp x)
        simp only [Circle.coe_one, one_zpow, one_mul, Circle.coe_exp, ← Complex.exp_int_mul] at this
        exact this
      have hdiff : ∀ x : ℝ, Complex.exp (((other 1 - w5 k₀ 1 : ℤ) : ℂ) * (x * Complex.I)) = 1 := by
        intro x
        have h1 := hα x
        have hne : Complex.exp ((w5 k₀ 1 : ℂ) * (x * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
        have h2 : Complex.exp ((other 1 : ℂ) * (x * Complex.I)) /
            Complex.exp ((w5 k₀ 1 : ℂ) * (x * Complex.I)) = 1 := div_eq_one_iff_eq hne |>.mpr h1
        rw [← Complex.exp_sub] at h2
        convert h2 using 2; push_cast; ring
      by_contra hne_int
      have hne_z : (other 1 - w5 k₀ 1 : ℤ) ≠ 0 := sub_ne_zero.mpr hne_int
      let x₀ : ℝ := Real.pi / ((other 1 - w5 k₀ 1 : ℤ) : ℝ)
      have hval := hdiff x₀
      have hcast_ne : ((other 1 - w5 k₀ 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hne_z
      have harg : ((other 1 - w5 k₀ 1 : ℤ) : ℂ) * ((x₀ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
        simp only [x₀, Complex.ofReal_div, Complex.ofReal_intCast]
        field_simp [hcast_ne]
      rw [harg, Complex.exp_pi_mul_I] at hval
      norm_num at hval
    have hother_eq : other = w5 k₀ := by ext i; fin_cases i <;> simp [h0_eq, h1_eq]
    rw [hother_eq]
    fin_cases k₀
    · exact ⟨![0, 0], by ext i; fin_cases i <;> simp [w5, simpleRoot, epsilon]⟩
    · exact ⟨![0, 1], by ext i; fin_cases i <;> simp [w5, simpleRoot, epsilon]⟩
    · exact ⟨![2, 1], by ext i; fin_cases i <;> simp [w5, simpleRoot, epsilon]⟩
    · exact ⟨![2, 2], by ext i; fin_cases i <;> simp [w5, simpleRoot, epsilon]⟩
    · exact ⟨![1, 1], by ext i; fin_cases i <;> simp [w5, simpleRoot, epsilon]⟩

lemma matrixOf_w0 : matrixOf w0 = matSU1 0 1 := by
  change matSU1 (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2)) = matSU1 0 1
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

lemma matrixOf_w1 : matrixOf w1 = matSU2 0 1 := by
  change matSU2 (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2)) = matSU2 0 1
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

lemma rho5_w0_e0_2_ne : rho5 w0 (Pi.single 0 (1 : ℂ)) 2 ≠ 0 := by
  change coordOf5 (matrixOf w0 * matOf5 (Pi.single 0 1) * (matrixOf w0)ᵀ) 2 ≠ 0
  rw [matrixOf_w0]
  simp [coordOf5, matOf5, matSU1, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply]

lemma rho5_w0_e2_0_ne : rho5 w0 (Pi.single 2 (1 : ℂ)) 0 ≠ 0 := by
  change coordOf5 (matrixOf w0 * matOf5 (Pi.single 2 1) * (matrixOf w0)ᵀ) 0 ≠ 0
  rw [matrixOf_w0]
  simp [coordOf5, matOf5, matSU1, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply]

lemma rho5_w1_e0_1_ne : rho5 w1 (Pi.single 0 (1 : ℂ)) 1 ≠ 0 := by
  change coordOf5 (matrixOf w1 * matOf5 (Pi.single 0 1) * (matrixOf w1)ᵀ) 1 ≠ 0
  rw [matrixOf_w1]
  simp [coordOf5, matOf5, matSU2, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply]

lemma rho5_w1_e1_0_ne : rho5 w1 (Pi.single 1 (1 : ℂ)) 0 ≠ 0 := by
  change coordOf5 (matrixOf w1 * matOf5 (Pi.single 1 1) * (matrixOf w1)ᵀ) 0 ≠ 0
  rw [matrixOf_w1]
  simp [coordOf5, matOf5, matSU2, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply]

lemma rho5_w1_e2_3_ne : rho5 w1 (Pi.single 2 (1 : ℂ)) 3 ≠ 0 := by
  change coordOf5 (matrixOf w1 * matOf5 (Pi.single 2 1) * (matrixOf w1)ᵀ) 3 ≠ 0
  rw [matrixOf_w1]
  simp [coordOf5, matOf5, matSU2, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply]

lemma rho5_w1_e3_2_ne : rho5 w1 (Pi.single 3 (1 : ℂ)) 2 ≠ 0 := by
  change coordOf5 (matrixOf w1 * matOf5 (Pi.single 3 1) * (matrixOf w1)ᵀ) 2 ≠ 0
  rw [matrixOf_w1]
  simp [coordOf5, matOf5, matSU2, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply]

lemma rho5_so2_e1_4_ne : rho5 (embSO2 (Real.pi / 4)) (Pi.single 1 (1 : ℂ)) 4 ≠ 0 := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  change coordOf5 (matrixOf (embSO2 (Real.pi / 4)) * matOf5 (Pi.single 1 1) * (matrixOf (embSO2 (Real.pi / 4)))ᵀ) 4 ≠ 0
  have hmat : matrixOf (embSO2 (Real.pi / 4)) = matSO2 (Real.pi / 4) := rfl
  rw [hmat]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, coordOf5, matOf5, matSO2, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply,
    Real.cos_pi_div_four, Real.sin_pi_div_four, div_mul_div_comm, hsq]

lemma rho5_so2_e4_1_ne : rho5 (embSO2 (Real.pi / 4)) (Pi.single 4 (1 : ℂ)) 1 ≠ 0 := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  change coordOf5 (matrixOf (embSO2 (Real.pi / 4)) * matOf5 (Pi.single 4 1) * (matrixOf (embSO2 (Real.pi / 4)))ᵀ) 1 ≠ 0
  have hmat : matrixOf (embSO2 (Real.pi / 4)) = matSO2 (Real.pi / 4) := rfl
  rw [hmat]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, coordOf5, matOf5, matSO2, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply,
    Real.cos_pi_div_four, Real.sin_pi_div_four, div_mul_div_comm, hsq]

lemma rho5_isSimple : IsSimpleModule (MonoidAlgebra ℂ (CompactSp 2)) rho5.asModule := by
  have hne_bot_top : (⊥ : Submodule (MonoidAlgebra ℂ (CompactSp 2)) rho5.asModule) ≠ ⊤ := by
    intro h
    have hmem : rho5.asModuleEquiv.symm (Pi.single 0 (1 : ℂ)) ∈
        (⊥ : Submodule (MonoidAlgebra ℂ (CompactSp 2)) rho5.asModule) := h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have := congrFun (congrArg rho5.asModuleEquiv hmem) 0
    simp at this
  have : Nontrivial (Submodule (MonoidAlgebra ℂ (CompactSp 2)) rho5.asModule) :=
    ⟨⟨⊥, ⊤, hne_bot_top⟩⟩
  rw [isSimpleModule_iff]
  refine ⟨fun M => ?_⟩
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  · right
    -- Helper: if v is in M (via asModuleEquiv), then for any g, rho5 g v is in M, and C-linear combs stay in M
    let memM : (Fin 5 → ℂ) → Prop := fun v => rho5.asModuleEquiv.symm v ∈ M
    have hM_add : ∀ u v, memM u → memM v → memM (u + v) := fun u v hu hv => by
      simp only [memM, map_add]; exact M.add_mem hu hv
    have hM_smul : ∀ (c : ℂ) v, memM v → memM (c • v) := fun c v hv => by
      have h1 : rho5.asModuleEquiv.symm (c • v) =
          (c • (1 : MonoidAlgebra ℂ (CompactSp 2))) • rho5.asModuleEquiv.symm v := by
        rw [map_smul, smul_assoc, one_smul]
      simp only [memM, h1]
      exact M.smul_mem _ hv
    have hM_act : ∀ (g : CompactSp 2) v, memM v → memM (rho5 g v) := fun g v hv => by
      have h1 : rho5.asModuleEquiv.symm (rho5 g v) =
          (MonoidAlgebra.of ℂ (CompactSp 2) g) • rho5.asModuleEquiv.symm v :=
        Representation.asModuleEquiv_symm_map_rho rho5 g v
      simp only [memM, h1]
      exact M.smul_mem _ hv
    -- Coordinate projection via torus averaging on the 5 distinct weights
    have hproj_all : ∀ v : Fin 5 → ℂ, memM v → ∀ k : Fin 5, v k ≠ 0 → memM (Pi.single k (1 : ℂ)) := by
      intro v hv
      have hdiag : ∀ t₀ t₁ : Circle, memM (rho5 (embT t₀ t₁) v) := fun t₀ t₁ => hM_act (embT t₀ t₁) v hv
      let tI : Circle := Circle.exp (Real.pi / 2)
      have htI : (tI : ℂ) = Complex.I := by
        simp only [tI]
        rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      -- Split into {0,1,2,3} (parity -1 under embT (-1) 1) vs {4} (+1 under embT (-1) 1)
      have h4_mem : memM (v 4 • Pi.single 4 (1 : ℂ)) := by
        have hcomb : v 4 • Pi.single 4 (1 : ℂ) = (1 / 2 : ℂ) • (v + rho5 (embT (-1) 1) v) := by
          ext k; fin_cases k <;> simp [rho5_embT_apply, w5, Pi.single_apply] <;> ring
        rw [hcomb]
        exact hM_smul _ _ (hM_add _ _ hv (hdiag (-1) 1))
      have h0123_mem : memM (v - v 4 • Pi.single 4 (1 : ℂ)) := by
        have hsub : v - v 4 • Pi.single 4 (1 : ℂ) = v + (-1 : ℂ) • (v 4 • Pi.single 4 (1 : ℂ)) := by
          simp [sub_eq_add_neg]
        rw [hsub]
        exact hM_add _ _ hv (hM_smul _ _ h4_mem)
      let u : Fin 5 → ℂ := v - v 4 • Pi.single 4 (1 : ℂ)
      have hu_mem : memM u := h0123_mem
      have hu0 : u 0 = v 0 := by simp [u, Pi.single_apply]
      have hu1 : u 1 = v 1 := by simp [u, Pi.single_apply]
      have hu2 : u 2 = v 2 := by simp [u, Pi.single_apply]
      have hu3 : u 3 = v 3 := by simp [u, Pi.single_apply]
      have hu4 : u 4 = 0 := by simp [u, Pi.single_apply]
      -- On u (u 4 = 0): (tI, 1) scales 0,1 by I and 2,3 by -I; (1, tI) scales 0,2 by I and 1,3 by -I
      have h01_mem : memM (v 0 • Pi.single 0 (1 : ℂ) + v 1 • Pi.single 1 (1 : ℂ)) := by
        have hcomb : v 0 • Pi.single 0 (1 : ℂ) + v 1 • Pi.single 1 (1 : ℂ) =
            (1 / 2 : ℂ) • (u + (-Complex.I) • rho5 (embT tI 1) u) := by
          ext k; fin_cases k <;>
            simp [rho5_embT_apply, w5, Pi.single_apply, htI, hu0, hu1, hu2, hu3, hu4,
              ← mul_assoc, Complex.I_mul_I] <;> ring
        rw [hcomb]
        exact hM_smul _ _ (hM_add _ _ hu_mem (hM_smul _ _ (hM_act _ _ hu_mem)))
      have h23_mem : memM (v 2 • Pi.single 2 (1 : ℂ) + v 3 • Pi.single 3 (1 : ℂ)) := by
        have hcomb : v 2 • Pi.single 2 (1 : ℂ) + v 3 • Pi.single 3 (1 : ℂ) =
            (1 / 2 : ℂ) • (u + Complex.I • rho5 (embT tI 1) u) := by
          ext k; fin_cases k <;>
            simp [rho5_embT_apply, w5, Pi.single_apply, htI, hu0, hu1, hu2, hu3, hu4,
              ← mul_assoc, Complex.I_mul_I] <;> ring
        rw [hcomb]
        exact hM_smul _ _ (hM_add _ _ hu_mem (hM_smul _ _ (hM_act _ _ hu_mem)))
      let u01 : Fin 5 → ℂ := v 0 • Pi.single 0 (1 : ℂ) + v 1 • Pi.single 1 (1 : ℂ)
      let u23 : Fin 5 → ℂ := v 2 • Pi.single 2 (1 : ℂ) + v 3 • Pi.single 3 (1 : ℂ)
      have h0_mem : memM (v 0 • Pi.single 0 (1 : ℂ)) := by
        have hcomb : v 0 • Pi.single 0 (1 : ℂ) = (1 / 2 : ℂ) • (u01 + (-Complex.I) • rho5 (embT 1 tI) u01) := by
          ext k; fin_cases k <;>
            simp [u01, rho5_embT_apply, w5, Pi.single_apply, htI]
          all_goals (ring_nf; simp only [Complex.I_sq]; ring)
        rw [hcomb]
        exact hM_smul _ _ (hM_add _ _ h01_mem (hM_smul _ _ (hM_act _ _ h01_mem)))
      have h1_mem : memM (v 1 • Pi.single 1 (1 : ℂ)) := by
        have hcomb : v 1 • Pi.single 1 (1 : ℂ) = (1 / 2 : ℂ) • (u01 + Complex.I • rho5 (embT 1 tI) u01) := by
          ext k; fin_cases k <;>
            simp [u01, rho5_embT_apply, w5, Pi.single_apply, htI]
          all_goals (ring_nf; simp only [Complex.I_sq]; ring)
        rw [hcomb]
        exact hM_smul _ _ (hM_add _ _ h01_mem (hM_smul _ _ (hM_act _ _ h01_mem)))
      have h2_mem : memM (v 2 • Pi.single 2 (1 : ℂ)) := by
        have hcomb : v 2 • Pi.single 2 (1 : ℂ) = (1 / 2 : ℂ) • (u23 + (-Complex.I) • rho5 (embT 1 tI) u23) := by
          ext k; fin_cases k <;>
            simp [u23, rho5_embT_apply, w5, Pi.single_apply, htI]
          all_goals (ring_nf; simp only [Complex.I_sq]; ring)
        rw [hcomb]
        exact hM_smul _ _ (hM_add _ _ h23_mem (hM_smul _ _ (hM_act _ _ h23_mem)))
      have h3_mem : memM (v 3 • Pi.single 3 (1 : ℂ)) := by
        have hcomb : v 3 • Pi.single 3 (1 : ℂ) = (1 / 2 : ℂ) • (u23 + Complex.I • rho5 (embT 1 tI) u23) := by
          ext k; fin_cases k <;>
            simp [u23, rho5_embT_apply, w5, Pi.single_apply, htI]
          all_goals (ring_nf; simp only [Complex.I_sq]; ring)
        rw [hcomb]
        exact hM_smul _ _ (hM_add _ _ h23_mem (hM_smul _ _ (hM_act _ _ h23_mem)))
      intro k hk
      have hscale : ∀ m : Fin 5, memM (v m • Pi.single m (1 : ℂ)) → v m ≠ 0 → memM (Pi.single m (1 : ℂ)) := by
        intro m hm hne
        have := hM_smul (v m)⁻¹ _ hm
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      fin_cases k
      · exact hscale 0 h0_mem hk
      · exact hscale 1 h1_mem hk
      · exact hscale 2 h2_mem hk
      · exact hscale 3 h3_mem hk
      · exact hscale 4 h4_mem hk
    -- Transitions between basis vectors under w0, w1, embSO2 (π/4)
    have h_e0_to_e2 : memM (Pi.single 0 (1 : ℂ)) → memM (Pi.single 2 (1 : ℂ)) := fun h0 =>
      hproj_all _ (hM_act w0 _ h0) 2 rho5_w0_e0_2_ne
    have h_e2_to_e0 : memM (Pi.single 2 (1 : ℂ)) → memM (Pi.single 0 (1 : ℂ)) := fun h2 =>
      hproj_all _ (hM_act w0 _ h2) 0 rho5_w0_e2_0_ne
    have h_e0_to_e1 : memM (Pi.single 0 (1 : ℂ)) → memM (Pi.single 1 (1 : ℂ)) := fun h0 =>
      hproj_all _ (hM_act w1 _ h0) 1 rho5_w1_e0_1_ne
    have h_e1_to_e0 : memM (Pi.single 1 (1 : ℂ)) → memM (Pi.single 0 (1 : ℂ)) := fun h1 =>
      hproj_all _ (hM_act w1 _ h1) 0 rho5_w1_e1_0_ne
    have h_e2_to_e3 : memM (Pi.single 2 (1 : ℂ)) → memM (Pi.single 3 (1 : ℂ)) := fun h2 =>
      hproj_all _ (hM_act w1 _ h2) 3 rho5_w1_e2_3_ne
    have h_e3_to_e2 : memM (Pi.single 3 (1 : ℂ)) → memM (Pi.single 2 (1 : ℂ)) := fun h3 =>
      hproj_all _ (hM_act w1 _ h3) 2 rho5_w1_e3_2_ne
    have h_e1_to_e4 : memM (Pi.single 1 (1 : ℂ)) → memM (Pi.single 4 (1 : ℂ)) := fun h1 =>
      hproj_all _ (hM_act (embSO2 (Real.pi / 4)) _ h1) 4 rho5_so2_e1_4_ne
    have h_e4_to_e1 : memM (Pi.single 4 (1 : ℂ)) → memM (Pi.single 1 (1 : ℂ)) := fun h4 =>
      hproj_all _ (hM_act (embSO2 (Real.pi / 4)) _ h4) 1 rho5_so2_e4_1_ne
    -- Get some nonzero vector in M, hence e0 ∈ M, hence ALL basis vectors ∈ M!
    obtain ⟨m0, hm0_mem, hm0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let v0 : Fin 5 → ℂ := rho5.asModuleEquiv m0
    have hv0_mem : memM v0 := by simpa [memM, v0] using hm0_mem
    have hv0_ne : v0 ≠ 0 := fun h0 => hm0_ne (by
      have := congrArg rho5.asModuleEquiv.symm h0; simpa [v0] using this)
    obtain ⟨k0, hk0⟩ : ∃ k : Fin 5, v0 k ≠ 0 := by
      by_contra h; push Not at h; exact hv0_ne (funext h)
    have he_k0 : memM (Pi.single k0 (1 : ℂ)) := hproj_all v0 hv0_mem k0 hk0
    have he0 : memM (Pi.single 0 (1 : ℂ)) := by
      fin_cases k0
      · exact he_k0
      · exact h_e1_to_e0 he_k0
      · exact h_e2_to_e0 he_k0
      · exact h_e2_to_e0 (h_e3_to_e2 he_k0)
      · exact h_e1_to_e0 (h_e4_to_e1 he_k0)
    have he1 : memM (Pi.single 1 (1 : ℂ)) := h_e0_to_e1 he0
    have he2 : memM (Pi.single 2 (1 : ℂ)) := h_e0_to_e2 he0
    have he3 : memM (Pi.single 3 (1 : ℂ)) := h_e2_to_e3 he2
    have he4 : memM (Pi.single 4 (1 : ℂ)) := h_e1_to_e4 he1
    rw [eq_top_iff]
    intro x _
    let vx : Fin 5 → ℂ := rho5.asModuleEquiv x
    have hvx : vx = vx 0 • Pi.single 0 1 + vx 1 • Pi.single 1 1 + vx 2 • Pi.single 2 1 +
        vx 3 • Pi.single 3 1 + vx 4 • Pi.single 4 1 := by
      ext k; fin_cases k <;> simp [Pi.single_apply]
    have hvx_mem : memM vx := by
      rw [hvx]
      exact hM_add _ _ (hM_add _ _ (hM_add _ _ (hM_add _ _
        (hM_smul _ _ he0) (hM_smul _ _ he1)) (hM_smul _ _ he2)) (hM_smul _ _ he3)) (hM_smul _ _ he4)
    simpa [memM, vx] using hvx_mem

lemma hasFixedVector_rho5_of_std_fixed (K : Subgroup (CompactSp 2))
    {v : Idx2 → ℂ} (hv_ne : v ≠ 0) (hv_fix : ∀ g ∈ K, (matrixOf g).mulVec v = v) :
    HasFixedVector K rho5 := by
  let Jv : Idx2 → ℂ := J4.mulVec (star v)
  have hJv_fix : ∀ g ∈ K, (matrixOf g).mulVec Jv = Jv := by
    intro g hg
    have h1 : ((matrixOf g).map star).mulVec (star v) = star ((matrixOf g).mulVec v) := by
      ext r
      simp [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
    calc (matrixOf g).mulVec Jv = (matrixOf g * J4).mulVec (star v) := by
          rw [Matrix.mulVec_mulVec]
      _ = (J4 * (matrixOf g).map star).mulVec (star v) := by rw [matrixOf_comm_J4_star g]
      _ = J4.mulVec (((matrixOf g).map star).mulVec (star v)) := by rw [← Matrix.mulVec_mulVec]
      _ = J4.mulVec (star ((matrixOf g).mulVec v)) := by rw [h1]
      _ = Jv := by rw [hv_fix g hg]
  let A0 : Mat4 := Matrix.of fun r c => v r * Jv c - Jv r * v c
  have hA0_skew : A0ᵀ = -A0 := by
    ext r c; simp [A0]; ring
  have hA0_fix : ∀ g ∈ K, matrixOf g * A0 * (matrixOf g)ᵀ = A0 := by
    intro g hg
    ext r c
    have hv_r : ∑ j : Idx2, matrixOf g r j * v j = v r := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (hv_fix g hg) r
    have hv_c : ∑ j : Idx2, matrixOf g c j * v j = v c := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (hv_fix g hg) c
    have hJv_r : ∑ j : Idx2, matrixOf g r j * Jv j = Jv r := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (hJv_fix g hg) r
    have hJv_c : ∑ j : Idx2, matrixOf g c j * Jv j = Jv c := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (hJv_fix g hg) c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A0, Matrix.of_apply]
    calc ∑ j : Idx2, (∑ i : Idx2, matrixOf g r i * (v i * Jv j - Jv i * v j)) * matrixOf g c j
        = (∑ i : Idx2, matrixOf g r i * v i) * (∑ j : Idx2, matrixOf g c j * Jv j) -
          (∑ i : Idx2, matrixOf g r i * Jv i) * (∑ j : Idx2, matrixOf g c j * v j) := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
            congr 1 <;> (apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring)
      _ = v r * Jv c - Jv r * v c := by rw [hv_r, hv_c, hJv_r, hJv_c]
  let c0 : ℂ := (A0 (Sum.inl 0) (Sum.inr 0) + A0 (Sum.inl 1) (Sum.inr 1)) / (-2)
  let B0 : Mat4 := A0 - c0 • J4
  have hB0_skew : B0ᵀ = -B0 := by
    simp only [B0, Matrix.transpose_sub, Matrix.transpose_smul, hA0_skew, J4_transpose]
    ext r c; simp; ring
  have hB0_tr : B0 (Sum.inl 0) (Sum.inr 0) + B0 (Sum.inl 1) (Sum.inr 1) = 0 := by
    simp only [B0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J4_apply_inl_inr, ↓reduceIte,
      c0]
    ring
  have hB0_fix : ∀ g ∈ K, matrixOf g * B0 * (matrixOf g)ᵀ = B0 := by
    intro g hg
    simp only [B0, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hA0_fix g hg, matrixOf_symplectic g]
  -- Pfaffian proves B0 ≠ 0!
  have hc0_ne : c0 ≠ 0 := by
    have hsum_val : A0 (Sum.inl 0) (Sum.inr 0) + A0 (Sum.inl 1) (Sum.inr 1) =
        ∑ k : Idx2, v k * star (v k) := by
      simp only [A0, Matrix.of_apply, Jv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, J4_apply_inl_inl, J4_apply_inr_inr, J4_apply_inl_inr, J4_apply_inr_inl,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.star_apply]
      ring
    have hsum_re : (∑ k : Idx2, v k * star (v k)).re = ∑ k : Idx2, ‖v k‖ ^ 2 := by
      simp only [Complex.re_sum, Complex.star_def]
      apply Finset.sum_congr rfl; intro k _
      have : v k * (starRingEnd ℂ) (v k) = (‖v k‖ ^ 2 : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      rw [this]; norm_cast
    have hex : ∃ k : Idx2, v k ≠ 0 := by
      by_contra h0; push Not at h0; exact hv_ne (funext h0)
    rcases hex with ⟨k₀, hk0⟩
    have hpos : 0 < (∑ k : Idx2, v k * star (v k)).re := by
      rw [hsum_re]
      have h1 : 0 < ‖v k₀‖ ^ 2 := by positivity
      have h2 : ‖v k₀‖ ^ 2 ≤ ∑ k : Idx2, ‖v k‖ ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ k₀)
      linarith
    intro h0
    have hA0_zero : A0 (Sum.inl 0) (Sum.inr 0) + A0 (Sum.inl 1) (Sum.inr 1) = 0 := by
      have := congrArg (· * (-2 : ℂ)) h0
      simp only [c0, zero_mul] at this
      rwa [div_mul_cancel₀ _ (by norm_num : (-2 : ℂ) ≠ 0)] at this
    rw [hsum_val] at hA0_zero
    rw [hA0_zero, Complex.zero_re] at hpos
    linarith
  have hB0_ne : B0 ≠ 0 := by
    intro h0
    have hA_eq : A0 = c0 • J4 := sub_eq_zero.mp h0
    have hpf : A0 (Sum.inl 0) (Sum.inl 1) * A0 (Sum.inr 0) (Sum.inr 1) -
        A0 (Sum.inl 0) (Sum.inr 0) * A0 (Sum.inl 1) (Sum.inr 1) +
        A0 (Sum.inl 0) (Sum.inr 1) * A0 (Sum.inl 1) (Sum.inr 0) = 0 := by
      simp only [A0, Matrix.of_apply]; ring
    rw [hA_eq] at hpf
    simp only [Matrix.smul_apply, smul_eq_mul, J4_apply_inl_inl, J4_apply_inr_inr,
      J4_apply_inl_inr, J4_apply_inr_inl, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add] at hpf
    have hsq : c0 * c0 = 0 := by linear_combination -hpf
    exact hc0_ne (mul_self_eq_zero.mp hsq)
  refine ⟨coordOf5 B0, ?_, ?_⟩
  · intro h0
    apply hB0_ne
    rw [← matOf5_coordOf5_of_skew_trace hB0_skew hB0_tr, h0, map_zero]
  · intro g hg
    simp only [rho5, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [matOf5_coordOf5_of_skew_trace hB0_skew hB0_tr, hB0_fix g hg]

end

end OMA_mo_200917_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200917.main) := by
  intro hmain
  obtain ⟨K, _hK_closed, hK_spec⟩ := hmain 2 (le_refl 2)
  have h1 := (hK_spec (OMA.S_mo_200917.epsilon (⟨0, by decide⟩ : Fin 2))).mpr ⟨1, by simp⟩
  rcases h1 with ⟨d, ρ, hcont, hsimple, ⟨v0, hv0_ne, hv0_fix⟩, hhw⟩
  obtain ⟨Φ, hΦ_equiv⟩ := OMA_mo_200917_Proof.rep_std_iso_of_highest_eps0 ρ hcont hsimple hhw
  let v := Φ.symm v0
  have hv_ne : v ≠ 0 := fun h => hv0_ne (by simpa [v] using congrArg Φ h)
  have hv_fix : ∀ g ∈ K, (OMA.S_mo_200917.matrixOf g).mulVec v = v := by
    intro g hg
    apply Φ.injective
    rw [hΦ_equiv g v]
    simp only [v, LinearEquiv.apply_symm_apply]
    exact hv0_fix g hg
  have hfix5 := OMA_mo_200917_Proof.hasFixedVector_rho5_of_std_fixed K hv_ne hv_fix
  have h5_spec := (hK_spec (OMA.S_mo_200917.epsilon (⟨0, by decide⟩ : Fin 2) +
      OMA.S_mo_200917.epsilon (⟨1, by decide⟩ : Fin 2))).mp
    ⟨5, OMA_mo_200917_Proof.rho5, OMA_mo_200917_Proof.rho5_continuous,
      OMA_mo_200917_Proof.rho5_isSimple, hfix5, OMA_mo_200917_Proof.rho5_highestWeight⟩
  rcases h5_spec with ⟨k, hk⟩
  have hcoord1 := congrFun hk (⟨1, by decide⟩ : Fin 2)
  simp [OMA.S_mo_200917.epsilon] at hcoord1

