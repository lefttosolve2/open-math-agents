import OMAStatements.S_mo_269372

namespace OMA.P_mo_269372

open OMA.S_mo_269372
open TensorProduct WithConv

private lemma conv_mul_eval (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    (f g : Module.Dual k H) (x : H) :
    ofConv (toConv f * toConv g) x = g (regularComponent k H f x) := by
  have h1 : ofConv (toConv f * toConv g) =
      (TensorProduct.lid k k).toLinearMap ∘ₗ
        TensorProduct.map f g ∘ₗ Coalgebra.comul (R := k) := by
    ext y
    rfl
  rw [h1]
  simp only [regularComponent, LinearMap.comp_apply]
  generalize Coalgebra.comul (R := k) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [TensorProduct.map_tmul, map_smul, smul_eq_mul]
  | add t1 t2 ih1 ih2 =>
    simp [map_add, ih1, ih2]

theorem solution : type_of% @OMA.S_mo_269372.main := by
  intro k H _ _ _ _ f
  constructor
  · constructor
    · intro h x
      have h1 : dualTensorHomEquiv k H H (dualCoaction k H f) =
          dualTensorHomEquiv k H H (f ⊗ₜ[k] (1 : H)) := congrArg _ h
      rw [dualCoaction, LinearEquiv.apply_symm_apply] at h1
      exact LinearMap.congr_fun h1 x
    · intro h
      unfold dualCoaction
      rw [LinearEquiv.symm_apply_eq]
      ext x
      exact h x
  · constructor
    · intro h g
      have hof : ofConv (toConv f * toConv g) = ofConv (g 1 • toConv f) := by
        ext x
        rw [conv_mul_eval k H f g x, h x, map_smul]
        simp [smul_eq_mul, mul_comm]
      have := congrArg toConv hof
      simpa using this
    · intro h x
      by_contra hne
      let b := Module.Basis.ofVectorSpace k H
      have hcoord : ∃ i, b.coord i (regularComponent k H f x) ≠ b.coord i (f x • (1 : H)) := by
        by_contra hall
        push Not at hall
        exact hne (b.ext_elem hall)
      rcases hcoord with ⟨i, hi⟩
      let g : Module.Dual k H := b.coord i
      have hconv := h g
      have heval : ofConv (toConv f * toConv g) x = ofConv (g 1 • toConv f) x :=
        congrArg (fun u : WithConv (Module.Dual k H) => ofConv u x) hconv
      rw [conv_mul_eval k H f g x] at heval
      change g (regularComponent k H f x) = (g 1 • f) x at heval
      apply hi
      change g (regularComponent k H f x) = g (f x • (1 : H))
      rw [map_smul, smul_eq_mul, heval, LinearMap.smul_apply, smul_eq_mul, mul_comm]

end OMA.P_mo_269372

theorem OMA.solution : type_of% @OMA.S_mo_269372.main :=
  OMA.P_mo_269372.solution
