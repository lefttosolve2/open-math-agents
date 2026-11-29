import OMAStatements.S_mo_413334

open OMA.S_mo_413334

private theorem trivial_conjugation {A : Type} [Ring A] (h : HasProduct A)
    (u : Aˣ) (a : A) : (u : A) * a * (↑u⁻¹ : A) = a := by
  obtain ⟨M, monoidM, e, hmul⟩ := h
  letI := monoidM
  obtain ⟨w, hw, hconj⟩ := hmul a u
  obtain ⟨z, hz⟩ := hconj a (u : A)
  rw [← hw, mul_assoc (w : M) (w : M) (↑w⁻¹ : M), Units.mul_inv, mul_one, hw] at hz
  exact (congrArg Prod.fst (e.injective hz)).symm

private theorem product_of_trivial {A : Type} [Ring A]
    (h : ∀ (u : Aˣ) (a : A), (u : A) * a * (↑u⁻¹ : A) = a) : HasProduct A := by
  let e : A × A ≃ Multiplicative A × A := Multiplicative.ofAdd.prodCongr (Equiv.refl A)
  refine ⟨Multiplicative A × A, inferInstance, e, ?_⟩
  intro a u
  let w : (Multiplicative A × A)ˣ := {
    val := (Multiplicative.ofAdd a, u)
    inv := (Multiplicative.ofAdd (-a), ↑u⁻¹)
    val_inv := Prod.ext (by change a + -a = 0; simp) u.mul_inv
    inv_val := Prod.ext (by change -a + a = 0; simp) u.inv_mul }
  refine ⟨w, rfl, fun b v => ⟨(u : A) * v * (↑u⁻¹ : A), ?_⟩⟩
  rw [h u b]
  apply Prod.ext
  · change a + b + -a = b
    abel
  · rfl

private def flipMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private def firstProj : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

private theorem flipMatrix_sq : flipMatrix * flipMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private def flipUnit : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  ⟨flipMatrix, flipMatrix, flipMatrix_sq, flipMatrix_sq⟩

theorem OMA.solution : type_of% @OMA.S_mo_413334.main := by
  constructor
  · intro 𝕜 A _ _ _
    exact ⟨trivial_conjugation, product_of_trivial⟩
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0)
      (trivial_conjugation h flipUnit firstProj)
    change ((flipMatrix * firstProj) * flipMatrix) 0 0 = firstProj 0 0 at he
    norm_num [flipMatrix, firstProj, Matrix.mul_apply, Fin.sum_univ_two] at he