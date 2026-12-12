import OMAStatements.S_mo_373437
import Mathlib

/-!
Real symmetric curvature matrices with six positive and nine negative
eigenvalues give the required congruence by reordering and rescaling an
orthonormal eigenbasis. The hypotheses isolate the geometric metric
construction and symmetry of the chart-defined curvature form.
-/

namespace OMA.R_mo_373437_R1

open OMA.S_mo_373437 Matrix

private abbrev B := BivectorIndex
private abbrev I := Fin 6 ⊕ Fin 9

private def sign : I → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

private theorem rescale_eq (x : ℝ) (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹ = 1 := by
  have hz : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  calc
    _ = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
      rw [Real.mul_self_sqrt hx.le]
    _ = 1 := by field_simp

private theorem normalized_basis (A : Matrix B B ℝ) (hA : A.IsHermitian)
    (e : I ≃ B) (hpos : ∀ i, 0 < hA.eigenvalues (e (Sum.inl i)))
    (hneg : ∀ j, hA.eigenvalues (e (Sum.inr j)) < 0) : HasSignature A := by
  classical
  let U : Matrix B B ℝ := hA.eigenvectorUnitary
  let V : Matrix B I ℝ := U.submatrix id e
  let eig : I → ℝ := hA.eigenvalues ∘ e
  let s : I → ℝ := fun i => (Real.sqrt |eig i|)⁻¹
  let D := Matrix.diagonal s
  have heig (i : I) : eig i ≠ 0 := by
    cases i with
    | inl i => exact (hpos i).ne'
    | inr i => exact (hneg i).ne
  have hs (i : I) : s i ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr (heig i))).ne'
  have hU : Uᵀ * A * U = Matrix.diagonal hA.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hV : Vᵀ * A * V = Matrix.diagonal eig := by
    change (U.submatrix id e)ᵀ * A * U.submatrix id e = _
    rw [Matrix.transpose_submatrix]
    have h₁ := (Matrix.submatrix_mul Uᵀ A (e : I → B) id id Function.bijective_id).symm
    have h₂ := (Matrix.submatrix_mul (Uᵀ * A) U (e : I → B) id e Function.bijective_id).symm
    rw [show Uᵀ.submatrix e id * A = (Uᵀ * A).submatrix e id by
      simpa only [Matrix.submatrix_id_id] using h₁]
    rw [h₂, hU, Matrix.submatrix_diagonal_equiv]
  refine ⟨V * D, ?_, ?_⟩
  · have hbiU : Function.Bijective U.mulVec := by
      have hL : Function.LeftInverse Uᵀ.mulVec U.mulVec := by
        intro x
        rw [Matrix.mulVec_mulVec]
        have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
        have he : Uᵀ * U = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
        rw [he, Matrix.one_mulVec]
      have hR : Function.RightInverse Uᵀ.mulVec U.mulVec := by
        intro x
        rw [Matrix.mulVec_mulVec]
        have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
        have he : U * Uᵀ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
        rw [he, Matrix.one_mulVec]
      exact ⟨hL.injective, hR.surjective⟩
    have hVbij : Function.Bijective V.mulVec := by
      have hcomp : V.mulVec = U.mulVec ∘ (fun v : I → ℝ => v ∘ e.symm) := by
        funext v
        exact Matrix.submatrix_mulVec_equiv U v id e
      rw [hcomp]
      exact hbiU.comp (Equiv.arrowCongr e (Equiv.refl ℝ)).bijective
    have hD : Function.Bijective D.mulVec := by
      let inv (v : I → ℝ) (i : I) := (s i)⁻¹ * v i
      have hL : Function.LeftInverse inv D.mulVec := by
        intro v
        funext i
        simp only [inv, D, Matrix.mulVec_diagonal]
        rw [← mul_assoc, inv_mul_cancel₀ (hs i), one_mul]
      have hR : Function.RightInverse inv D.mulVec := by
        intro v
        funext i
        simp only [inv, D, Matrix.mulVec_diagonal]
        rw [← mul_assoc, mul_inv_cancel₀ (hs i), one_mul]
      exact ⟨hL.injective, hR.surjective⟩
    have hmul : (V * D).mulVec = V.mulVec ∘ D.mulVec := by
      funext v
      exact (Matrix.mulVec_mulVec v V D).symm
    rw [hmul]
    exact hVbij.comp hD
  · calc
      (V * D)ᵀ * A * (V * D) = D * (Vᵀ * A * V) * D := by
        rw [Matrix.transpose_mul, show Dᵀ = D by exact Matrix.diagonal_transpose _]
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal sign := by
        rw [hV]
        simp only [D, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        cases i with
        | inl i =>
          have h : 0 < eig (.inl i) := hpos i
          simpa [s, sign, abs_of_pos h] using rescale_eq (eig (.inl i)) h
        | inr i =>
          have h : eig (.inr i) < 0 := hneg i
          have he := congrArg Neg.neg (rescale_eq (-eig (.inr i)) (neg_pos.mpr h))
          simpa [s, sign, abs_of_neg h, mul_neg, neg_mul] using he

/-- Show that the coordinate construction gives real symmetric matrices. -/
def H1 : Prop :=
  ∀ (g : SmoothMetric 6 Sphere6) (p : Sphere6), (curvatureForm g p).IsHermitian

/-- Construct a metric whose symmetric curvature matrices have the required
positive and negative eigenvalue counts, with multiplicities. -/
def H2 : Prop :=
  ∃ g : SmoothMetric 6 Sphere6, ∀ (p : Sphere6) (h : (curvatureForm g p).IsHermitian),
    Nat.card {i : B // 0 < h.eigenvalues i} = 6 ∧
    Nat.card {i : B // h.eigenvalues i < 0} = 9 ∧ ∀ i, h.eigenvalues i ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_373437.main := by
  classical
  intro hs ⟨g, hg⟩
  refine ⟨g, fun p => ?_⟩
  let h := hs g p
  obtain ⟨hp, hn, hz⟩ := hg p h
  let P := {i : B // 0 < h.eigenvalues i}
  let N := {i : B // h.eigenvalues i < 0}
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype N := Fintype.ofFinite N
  let ep : Fin 6 ≃ P := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hp])
  let en : Fin 9 ≃ N := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hn])
  let negSide : N ≃ {i : B // ¬ 0 < h.eigenvalues i} :=
    Equiv.subtypeEquivRight fun i => ⟨fun hi => not_lt_of_ge hi.le,
      fun hi => lt_of_le_of_ne (le_of_not_gt hi) (hz i)⟩
  let e : I ≃ B := (Equiv.sumCongr ep (en.trans negSide)).trans
    (Equiv.sumCompl fun i => 0 < h.eigenvalues i)
  exact normalized_basis _ h e (fun i => (ep i).2) (fun i => (en i).2)

end OMA.R_mo_373437_R1
