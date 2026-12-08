import OMAStatements.S_mo_312486
import Mathlib

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_312486.main := by
  intro k A _ _ _
  set S : Submodule k A := k ∙ (1 : A) with hS
  set φ : A ⊗[k] A →ₗ[k] A ⊗[k] (A ⧸ S) := S.mkQ.lTensor A with hφ
  have hex : Function.Exact (S.subtype.lTensor A) φ :=
    lTensor_exact A (LinearMap.exact_subtype_mkQ S) (Submodule.mkQ_surjective S)
  have hform : ∀ w : A ⊗[k] S, ∃ a : A, S.subtype.lTensor A w = a ⊗ₜ[k] (1 : A) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a v =>
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
      refine ⟨c • a, ?_⟩
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hc, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    | add w w' hw hw' =>
      obtain ⟨a, ha⟩ := hw
      obtain ⟨a', ha'⟩ := hw'
      exact ⟨a + a', by rw [map_add, ha, ha', TensorProduct.add_tmul]⟩
  have h1 : (1 : A) ∈ S := Submodule.mem_span_singleton_self 1
  have hφ1 : ∀ a : A, φ (a ⊗ₜ[k] (1 : A)) = 0 := by
    intro a
    rw [hφ, LinearMap.lTensor_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr h1,
      TensorProduct.tmul_zero]
  let F : LinearMap.ker (LinearMap.mul' k A) →ₗ[k] A ⊗[k] (A ⧸ S) :=
    φ.comp (LinearMap.ker (LinearMap.mul' k A)).subtype
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : φ x.val = 0 := hx
    obtain ⟨w, hw⟩ := (hex x.val).mp hx'
    obtain ⟨a, ha⟩ := hform w
    have hxa : x.val = a ⊗ₜ[k] (1 : A) := by rw [← hw, ha]
    have hmul : LinearMap.mul' k A x.val = 0 := x.2
    rw [hxa, LinearMap.mul'_apply, mul_one] at hmul
    apply Subtype.ext
    rw [hxa, hmul, TensorProduct.zero_tmul]
    rfl
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.lTensor_surjective A (Submodule.mkQ_surjective S) y
    refine ⟨⟨z - (LinearMap.mul' k A z) ⊗ₜ[k] (1 : A), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, LinearMap.mul'_apply, mul_one, sub_self]
    · show φ (z - (LinearMap.mul' k A z) ⊗ₜ[k] (1 : A)) = y
      rw [map_sub, hφ1, sub_zero]
      exact hz
  exact ⟨LinearEquiv.ofBijective F ⟨hinj, hsurj⟩, fun x => rfl⟩
