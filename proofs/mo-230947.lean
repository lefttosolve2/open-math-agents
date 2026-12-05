import OMAStatements.S_mo_230947
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_230947.main := by
  rintro ⟨e⟩
  let f : TensorAlgebra ℤ ℤ →ₐ[ℤ] Polynomial ℤ := TensorAlgebra.lift ℤ
    (LinearMap.toSpanSingleton ℤ (Polynomial ℤ) X)
  let g : Polynomial ℤ →ₐ[ℤ] TensorAlgebra ℤ ℤ := aeval (TensorAlgebra.ι ℤ (1 : ℤ))
  have hgf : g.comp f = AlgHom.id ℤ _ := by
    ext
    simp [f, g, LinearMap.toSpanSingleton]
  have hu (n : ℤ) : IsUnit (AddMonoidAlgebra.single n (1 : ℤ) : AddMonoidAlgebra ℤ ℤ) := by
    apply isUnit_iff_exists_inv.mpr
    exact ⟨AddMonoidAlgebra.single (-n) 1, by
      rw [AddMonoidAlgebra.single_mul_single]
      simp⟩
  have hc (n : ℤ) : ∃ z : ℤ, f (e.symm (AddMonoidAlgebra.single n 1)) = C z := by
    have h := ((hu n).map e.symm.toMonoidHom).map f.toMonoidHom
    obtain ⟨r, _, hC⟩ := Polynomial.isUnit_iff.mp h
    exact ⟨r, hC.symm⟩
  obtain ⟨z, hz⟩ := hc 1
  have hh := DFunLike.congr_fun hgf (e.symm (AddMonoidAlgebra.single 1 1))
  simp only [AlgHom.comp_apply, AlgHom.id_apply, hz, g, aeval_C] at hh
  have hz' : (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) = (z : AddMonoidAlgebra ℤ ℤ) := by
    simpa using (congrArg e hh).symm
  rw [AddMonoidAlgebra.intCast_def] at hz'
  have h := congrArg (fun a : AddMonoidAlgebra ℤ ℤ => a.coeff (1 : ℤ)) hz'
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
  norm_num at h
