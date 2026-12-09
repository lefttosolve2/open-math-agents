import OMAStatements.S_mo_484483
import Mathlib

open OMA.S_mo_484483

theorem OMA.quad_iota {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (I : Ideal (TensorAlgebra k V)) (hI : Quadratic I) (v : V)
    (h : TensorAlgebra.ι k v ∈ I) : v = 0 := by
  let _ : Module kᵐᵒᵖ V := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  have _ : IsCentralScalar k V := ⟨fun r m => rfl⟩
  let φ := (TensorAlgebra.toTrivSqZeroExt : TensorAlgebra k V →ₐ[k] TrivSqZeroExt k V)
  have hq : quadrics k V ≤ LinearMap.ker φ.toLinearMap := by
    unfold quadrics
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    simp [φ]
  obtain ⟨S, hS, rfl⟩ := hI
  have hle : Ideal.span {x | ∃ q ∈ S, ∃ a : TensorAlgebra k V, x = q * a} ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨q, hqS, a, rfl⟩
    have h0 : φ q = 0 := hq (hS hqS)
    simp [RingHom.mem_ker, h0]
  have hz : φ (TensorAlgebra.ι k v) = 0 := hle h
  rw [show φ (TensorAlgebra.ι k v) = _ from TensorAlgebra.toTrivSqZeroExt_ι v] at hz
  exact congrArg TrivSqZeroExt.snd hz

theorem OMA.solution : type_of% @OMA.S_mo_484483.main := by
  intro k V _ _ _ I J _ _ hI hJ E jI jJ hrange
  have inj (L : Ideal (TensorAlgebra k V)) [L.IsTwoSided] (hL : Quadratic L) :
      Function.Injective ((Ideal.Quotient.mkₐ k L).toLinearMap.comp (TensorAlgebra.ι k)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => OMA.quad_iota L hL v (Ideal.Quotient.eq_zero_iff_mem.mp hv)
  let j := E.toLinearMap ∘ₗ jI
  have hj : j.range = jJ.range := by
    rw [show j = E.toLinearMap.comp jI from rfl, LinearMap.range_comp, hrange]
  let e : V ≃ₗ[k] V :=
    ((LinearEquiv.ofInjective j (E.injective.comp (inj I hI))).trans
      (LinearEquiv.ofEq _ _ hj)).trans (LinearEquiv.ofInjective jJ (inj J hJ)).symm
  have he : ∀ v, jJ (e v) = E (jI v) := fun v => by simp [e, j] <;> rfl
  let F : TensorAlgebra k V ≃ₐ[k] TensorAlgebra k V :=
    AlgEquiv.ofAlgHom (TensorAlgebra.lift k (TensorAlgebra.ι k ∘ₗ e.toLinearMap))
      (TensorAlgebra.lift k (TensorAlgebra.ι k ∘ₗ e.symm.toLinearMap))
      (by ext v; simp) (by ext v; simp)
  have hF : ∀ v, F (TensorAlgebra.ι k v) = TensorAlgebra.ι k (e v) := by
    intro v; simp [F]
  have hcomp : ∀ a, Ideal.Quotient.mkₐ k J (F a) = E (Ideal.Quotient.mkₐ k I a) := by
    have : (Ideal.Quotient.mkₐ k J).comp F.toAlgHom = E.toAlgHom.comp (Ideal.Quotient.mkₐ k I) := by
      ext v
      simpa [jI, jJ, hF] using he v
    intro a
    exact AlgHom.congr_fun this a
  refine ⟨e, F, hF, hcomp, ?_⟩
  change I.map F.toRingEquiv = J
  ext b
  obtain ⟨a, rfl⟩ := F.surjective b
  refine (Ideal.apply_mem_of_equiv_iff (f := F.toRingEquiv)).trans ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k,
    ← Ideal.Quotient.mkₐ_eq_mk k, hcomp]
  exact E.toRingEquiv.map_eq_zero_iff.symm
