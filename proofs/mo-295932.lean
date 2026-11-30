import OMAStatements.S_mo_295932

namespace OMA.S_mo_295932

open scoped TensorProduct

private abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

variable {K : Type} [Field K]

private def unit (i j : Fin 2) : Mat K :=
  Matrix.single i j 1

/-- The two tensor actions are linear in the matrix, so it suffices to compare them
on the four matrix units. -/
private theorem matrixCentralizes (a : Mat K) :
    (∑ i : Fin 2, (a * unit i 0) ⊗ₜ[K] unit 0 i) =
      ∑ i : Fin 2, unit i 0 ⊗ₜ[K] (unit 0 i * a) := by
  let left : Mat K →ₗ[K] Mat K ⊗[K] Mat K :=
    ∑ i : Fin 2, ((TensorProduct.mk K (Mat K) (Mat K)).flip (unit 0 i)).comp
      (LinearMap.mulRight K (unit i 0))
  let right : Mat K →ₗ[K] Mat K ⊗[K] Mat K :=
    ∑ i : Fin 2, (TensorProduct.mk K (Mat K) (Mat K) (unit i 0)).comp
      (LinearMap.mulLeft K (unit 0 i))
  have eq : left = right := by
    apply (Matrix.stdBasis K (Fin 2) (Fin 2)).ext
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [left, right, Matrix.stdBasis_eq_single, Fin.sum_univ_two, unit,
        Matrix.single_mul_single_of_ne]
  simpa [left, right] using LinearMap.congr_fun eq a

private theorem matrixNormalized : (∑ i : Fin 2, (unit i 0 : Mat K) * unit 0 i) = 1 := by
  simp [unit, Matrix.sum_single_one]

private theorem matrixSumMemCenter (x : Mat K) :
    (∑ i : Fin 2, unit i 0 * x * unit 0 i) ∈ Subalgebra.center K (Mat K) := by
  apply (Subalgebra.mem_center_iff (R := K)).mpr
  intro a
  let insert : Mat K ⊗[K] Mat K →ₗ[K] Mat K := TensorProduct.lift
    ((LinearMap.mul K (Mat K)).compl₁₂ (LinearMap.mulRight K x) LinearMap.id)
  have h := congrArg (fun z ↦ insert z) (matrixCentralizes a)
  simpa [insert, mul_add, add_mul, mul_assoc] using h

/-- The center consists of scalar matrices, so its algebra trace is the scalar. -/
private theorem matrixCenterTrace (c : Subalgebra.center K (Mat K)) :
    Algebra.trace K (Subalgebra.center K (Mat K)) c = (c : Mat K) 0 0 := by
  let f : K →ₐ[K] Subalgebra.center K (Mat K) := Algebra.ofId K _
  have hf (q : K) : (f q : Mat K) = Matrix.scalar (Fin 2) q := by
    change Matrix.scalar (Fin 2) (algebraMap K K q) = Matrix.scalar (Fin 2) q
    simp
  have hcoord (q : K) : (f q : Mat K) 0 0 = q := by
    rw [hf]
    simp [Matrix.scalar_apply]
  have bij : Function.Bijective f := by
    refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
    · simpa only [hcoord] using congrArg (fun w : Subalgebra.center K (Mat K) ↦ (w : Mat K) 0 0) h
    · have hz : (z : Mat K) ∈ Set.center (Mat K) := z.property
      rw [Matrix.center_eq_range] at hz
      obtain ⟨q, hq⟩ := hz
      exact ⟨q, Subtype.ext ((hf q).trans hq)⟩
  let equiv := AlgEquiv.ofBijective f bij
  obtain ⟨q, rfl⟩ := bij.2 c
  calc
    Algebra.trace K (Subalgebra.center K (Mat K)) (f q) =
        Algebra.trace K K q := Algebra.trace_eq_of_algEquiv equiv q
    _ = (f q : Mat K) 0 0 := by simp [hcoord]

private theorem matrixFunctional (x : Mat K) :
    t K (Mat K) 2 (fun i ↦ unit i 0) (unit 0) x = x 0 0 := by
  unfold t
  rw [dif_pos (matrixSumMemCenter x), matrixCenterTrace]
  change ((∑ i : Fin 2, unit i 0 * x * unit 0 i) : Mat K) 0 0 = _
  simp only [unit, Matrix.single_mul_mul_single, one_mul, mul_one, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.single_apply_same,
    Matrix.single_apply_of_row_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero]

private theorem matrixFailures :
    (¬ ∀ x y : Mat K, t K (Mat K) 2 (fun i ↦ unit i 0) (unit 0) (x * y) =
      t K (Mat K) 2 (fun i ↦ unit i 0) (unit 0) (y * x)) ∧
    (¬ ∀ x : Mat K, (∀ y : Mat K, t K (Mat K) 2 (fun i ↦ unit i 0) (unit 0) (x * y) = 0) →
      x = 0) := by
  constructor
  · intro h
    have hxy := h (unit 0 1) (unit 1 0)
    rw [matrixFunctional, matrixFunctional] at hxy
    simp only [unit, Matrix.single_mul_single_same, one_mul, Matrix.single_apply_same,
      Matrix.single_apply_of_row_ne (show (1 : Fin 2) ≠ 0 by decide)] at hxy
    exact one_ne_zero hxy
  · intro h
    have hz : (unit 1 1 : Mat K) = 0 := h _ fun y ↦ by
      rw [matrixFunctional]
      exact Matrix.single_mul_apply_of_ne (c := (1 : K)) 1 1 0 0 (by decide) y
    have h11 := congrArg (fun m : Mat K ↦ m 1 1) hz
    simp [unit] at h11

end OMA.S_mo_295932

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295932.main) := by
  intro claim
  exact (OMA.S_mo_295932.matrixFailures (K := ℚ)).1
    (claim ℚ (OMA.S_mo_295932.Mat ℚ) 2
      (fun i ↦ OMA.S_mo_295932.unit i 0) (OMA.S_mo_295932.unit 0)
      OMA.S_mo_295932.matrixCentralizes OMA.S_mo_295932.matrixNormalized).1
