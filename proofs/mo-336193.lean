import OMAStatements.S_mo_336193
import Mathlib

open scoped ContDiff Matrix Matrix.Norms.Elementwise in
theorem OMA.aux_deriv_336193 {d n : ℕ} (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (f : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin d → ℝ) (hx : x ∈ U)
    (hf : DifferentiableAt ℝ f x) (v : Fin d → ℝ) (s : ℝ) :
    fderivWithin ℝ (fun y => (1 / 2 : ℝ) • (f y + s • (f y)ᴴ)) U x v =
      (1 / 2 : ℝ) • (fderivWithin ℝ f U x v + s • (fderivWithin ℝ f U x v)ᴴ) := by
  rw [fderivWithin_of_isOpen hU hx, fderivWithin_of_isOpen hU hx]
  have h1 : HasFDerivAt (fun y => (f y)ᴴ)
      (((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ).comp (fderiv ℝ f x)) x :=
    hf.hasFDerivAt.star
  have h2 := (hf.hasFDerivAt.add (h1.const_smul s)).const_smul (1 / 2 : ℝ)
  have h3 : HasFDerivAt (fun y => (1 / 2 : ℝ) • (f y + s • (f y)ᴴ)) _ x := h2
  rw [h3.fderiv]
  rfl

open scoped Matrix in
theorem OMA.aux_alg_336193 {n : ℕ} (D a b : Matrix (Fin n) (Fin n) ℂ) :
    ((1 / 2 : ℝ) • (D - Dᴴ) +
      ((1 / 2 : ℝ) • (a - aᴴ) * ((1 / 2 : ℝ) • (b - bᴴ)) -
        (1 / 2 : ℝ) • (b - bᴴ) * ((1 / 2 : ℝ) • (a - aᴴ))) +
      ((1 / 2 : ℝ) • (a + aᴴ) * ((1 / 2 : ℝ) • (b + bᴴ)) -
        (1 / 2 : ℝ) • (b + bᴴ) * ((1 / 2 : ℝ) • (a + aᴴ))) =
      (1 / 2 : ℝ) • ((D + (a * b - b * a)) - (D + (a * b - b * a))ᴴ)) ∧
    ((1 / 2 : ℝ) • (D + Dᴴ) +
      ((1 / 2 : ℝ) • (a - aᴴ) * ((1 / 2 : ℝ) • (b + bᴴ)) -
        (1 / 2 : ℝ) • (b + bᴴ) * ((1 / 2 : ℝ) • (a - aᴴ))) +
      ((1 / 2 : ℝ) • (a + aᴴ) * ((1 / 2 : ℝ) • (b - bᴴ)) -
        (1 / 2 : ℝ) • (b - bᴴ) * ((1 / 2 : ℝ) • (a + aᴴ))) =
      (1 / 2 : ℝ) • ((D + (a * b - b * a)) + (D + (a * b - b * a))ᴴ)) := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  constructor <;> module

open scoped ContDiff Matrix Matrix.Norms.Elementwise in
open OMA.S_mo_336193 in
theorem OMA.solution : type_of% @OMA.S_mo_336193.main := by
  intro d n U hU A hA B φ
  have hd : ∀ i, ∀ x ∈ U, DifferentiableAt ℝ (A i) x := fun i x hx =>
    ((hA i).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have e1 : ∀ k, B k = fun y => (1 / 2 : ℝ) • (A k y + (-1 : ℝ) • (A k y)ᴴ) := by
    intro k
    funext y
    simp [B, unitaryPart, sub_eq_add_neg]
  have e2 : ∀ k, φ k = fun y => (1 / 2 : ℝ) • (A k y + (1 : ℝ) • (A k y)ᴴ) := by
    intro k
    funext y
    simp [φ, hermitianPart]
  have hB : ∀ x ∈ U, ∀ i j, exteriorDerivative U B x i j =
      (1 / 2 : ℝ) • (exteriorDerivative U A x i j - (exteriorDerivative U A x i j)ᴴ) := by
    intro x hx i j
    rw [show exteriorDerivative U B x i j = fderivWithin ℝ (B j) U x (Pi.single i 1) -
      fderivWithin ℝ (B i) U x (Pi.single j 1) from rfl, e1 j, e1 i,
      OMA.aux_deriv_336193 U hU _ x hx (hd j x hx), OMA.aux_deriv_336193 U hU _ x hx (hd i x hx)]
    simp only [exteriorDerivative, Matrix.conjTranspose_sub]
    module
  have hφ : ∀ x ∈ U, ∀ i j, exteriorDerivative U φ x i j =
      (1 / 2 : ℝ) • (exteriorDerivative U A x i j + (exteriorDerivative U A x i j)ᴴ) := by
    intro x hx i j
    rw [show exteriorDerivative U φ x i j = fderivWithin ℝ (φ j) U x (Pi.single i 1) -
      fderivWithin ℝ (φ i) U x (Pi.single j 1) from rfl, e2 j, e2 i,
      OMA.aux_deriv_336193 U hU _ x hx (hd j x hx), OMA.aux_deriv_336193 U hU _ x hx (hd i x hx)]
    simp only [exteriorDerivative, Matrix.conjTranspose_sub]
    module
  have key : ∀ x ∈ U, ∀ i j, (curvature U A x i j = 0 ↔
      (curvature U B x i j + matrixCommutator (φ i x) (φ j x) = 0 ∧
        covariantExteriorDerivative U B φ x i j = 0)) := by
    intro x hx i j
    obtain ⟨h1, h2⟩ := OMA.aux_alg_336193 (exteriorDerivative U A x i j) (A i x) (A j x)
    set Z := exteriorDerivative U A x i j + (A i x * A j x - A j x * A i x) with hZ
    have eX : curvature U B x i j + matrixCommutator (φ i x) (φ j x) =
        (1 / 2 : ℝ) • (Z - Zᴴ) := by
      rw [← h1]
      simp only [curvature, matrixCommutator]
      rw [hB x hx i j]
      simp only [B, φ, unitaryPart, hermitianPart]
    have eY : covariantExteriorDerivative U B φ x i j = (1 / 2 : ℝ) • (Z + Zᴴ) := by
      rw [← h2]
      simp only [covariantExteriorDerivative, matrixCommutator]
      rw [hφ x hx i j]
      simp only [B, φ, unitaryPart, hermitianPart]
    have eZ : curvature U A x i j = Z := rfl
    rw [eX, eY, eZ]
    constructor
    · intro h
      rw [h]
      simp
    · rintro ⟨h3, h4⟩
      have h5 : Z = (1 / 2 : ℝ) • (Z - Zᴴ) + (1 / 2 : ℝ) • (Z + Zᴴ) := by module
      rw [h5, h3, h4, add_zero]
  constructor
  · intro h
    exact ⟨fun x hx i j => ((key x hx i j).1 (h x hx i j)).1,
      fun x hx i j => ((key x hx i j).1 (h x hx i j)).2⟩
  · rintro ⟨h1, h2⟩ x hx i j
    exact (key x hx i j).2 ⟨h1 x hx i j, h2 x hx i j⟩
