import OMAStatements.S_mo_484483
import Mathlib

namespace P484483
open OMA.S_mo_484483 TensorAlgebra

theorem ι_mem {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (I : Ideal (TensorAlgebra k V)) (hI : Quadratic I) (v : V) (hv : ι k v ∈ I) : v = 0 := by
  letI : Module kᵐᵒᵖ V := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  haveI : IsCentralScalar k V := ⟨fun r m => rfl⟩
  let φ : TensorAlgebra k V →ₐ[k] TrivSqZeroExt k V := toTrivSqZeroExt
  have hq : ∀ q ∈ quadrics k V, φ q = 0 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      simp only [φ, map_mul, toTrivSqZeroExt_ι, TrivSqZeroExt.inr_mul_inr]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  obtain ⟨S, hS, rfl⟩ := hI
  have hI0 : ∀ x ∈ Ideal.span {x | ∃ q ∈ S, ∃ a : TensorAlgebra k V, x = q * a}, φ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hqS, a, rfl⟩ := hx
      rw [map_mul, hq q (hS hqS), zero_mul]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
  have h := hI0 _ hv
  simp only [φ, toTrivSqZeroExt_ι] at h
  exact TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero (R := k)).symm)

end P484483

open OMA.S_mo_484483 P484483 TensorAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_484483.main := by
  intro k V _ _ _ I J _ _ hI hJ E jI jJ hE
  have jIapp : ∀ v, jI v = Ideal.Quotient.mk I (ι k v) := fun v => rfl
  have jJapp : ∀ v, jJ v = Ideal.Quotient.mk J (ι k v) := fun v => rfl
  have injI : Function.Injective jI := by
    intro a b hab
    rw [jIapp, jIapp, ← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hab
    exact sub_eq_zero.1 (ι_mem I hI _ hab)
  have injJ : Function.Injective jJ := by
    intro a b hab
    rw [jJapp, jJapp, ← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hab
    exact sub_eq_zero.1 (ι_mem J hJ _ hab)
  have hmem : ∀ v, ∃ w, jJ w = E (jI v) := by
    intro v
    have : E (jI v) ∈ jI.range.map E.toLinearMap := ⟨jI v, ⟨v, rfl⟩, rfl⟩
    rw [hE] at this
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw⟩
  choose e0 he0 using hmem
  let el : V →ₗ[k] V :=
    { toFun := e0
      map_add' := fun a b => injJ (by rw [map_add, he0, he0, he0, map_add, map_add])
      map_smul' := fun c a => injJ (by
        rw [map_smul, he0, he0, map_smul, map_smul]
        rfl) }
  have hel : ∀ v, jJ (el v) = E (jI v) := fun v => he0 v
  have hsurj : Function.Surjective el := by
    intro w
    have : jJ w ∈ jI.range.map E.toLinearMap := by rw [hE]; exact ⟨w, rfl⟩
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := this
    refine ⟨v, injJ ?_⟩
    rw [hel]
    exact hv
  have hinj : Function.Injective el := by
    intro a b hab
    apply injI
    apply E.injective
    rw [← hel, ← hel, hab]
  let e : V ≃ₗ[k] V := LinearEquiv.ofBijective el ⟨hinj, hsurj⟩
  have he : ∀ v, e v = el v := fun v => rfl
  let Fh : TensorAlgebra k V →ₐ[k] TensorAlgebra k V := lift k ((ι k).comp e.toLinearMap)
  let Gh : TensorAlgebra k V →ₐ[k] TensorAlgebra k V := lift k ((ι k).comp e.symm.toLinearMap)
  have hFG : Fh.comp Gh = AlgHom.id k _ := by
    apply TensorAlgebra.hom_ext
    ext v
    simp [Fh, Gh]
  have hGF : Gh.comp Fh = AlgHom.id k _ := by
    apply TensorAlgebra.hom_ext
    ext v
    simp [Fh, Gh]
  let F : TensorAlgebra k V ≃ₐ[k] TensorAlgebra k V := AlgEquiv.ofAlgHom Fh Gh hFG hGF
  have hFι : ∀ v, F (ι k v) = ι k (e v) := fun v => by simp [F, Fh]
  have hcomm : ∀ a, Ideal.Quotient.mkₐ k J (F a) = E (Ideal.Quotient.mkₐ k I a) := by
    have h : (Ideal.Quotient.mkₐ k J).comp F.toAlgHom =
        E.toAlgHom.comp (Ideal.Quotient.mkₐ k I) := by
      apply TensorAlgebra.hom_ext
      ext v
      simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
      have h1 : ((F : TensorAlgebra k V →ₐ[k] TensorAlgebra k V)) (ι k v) = ι k (e v) := hFι v
      rw [h1, he]
      have := hel v
      simpa [jIapp, jJapp] using this
    intro a
    exact congrArg (fun φ => φ a) h
  refine ⟨e, F, hFι, hcomm, ?_⟩
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap]
    have h1 : Ideal.Quotient.mkₐ k I a = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact ha
    have h2 := hcomm a
    rw [h1, map_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  · intro x hx
    have hx' : F (F.symm x) = x := F.apply_symm_apply x
    rw [← hx']
    apply Ideal.mem_map_of_mem
    have h2 := hcomm (F.symm x)
    rw [hx', Ideal.Quotient.mkₐ_eq_mk, (Ideal.Quotient.eq_zero_iff_mem).2 hx] at h2
    have h3 : Ideal.Quotient.mkₐ k I (F.symm x) = 0 := by
      apply E.injective
      rw [← h2, map_zero]
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h3
    exact h3
