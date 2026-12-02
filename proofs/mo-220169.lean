import OMAStatements.S_mo_220169
import Mathlib

namespace OMA.S_mo_220169
open scoped commutatorElement

lemma comm_mem_left (i : Fin 3) {x : FreeGroup (Fin 3)} (y : FreeGroup (Fin 3)) (hx : x ∈ N i) :
    ⁅x, y⁆ ∈ N i := by
  have hn : (N i).Normal := Subgroup.normalClosure_normal
  have h1 := hn.conj_mem x⁻¹ ((N i).inv_mem hx) y
  have : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by
    rw [commutatorElement_def]; group
  rw [this]; exact (N i).mul_mem hx h1

lemma comm_mem_right (i : Fin 3) {x : FreeGroup (Fin 3)} (y : FreeGroup (Fin 3)) (hx : x ∈ N i) :
    ⁅y, x⁆ ∈ N i := by
  have h := comm_mem_left i y hx
  rw [← commutatorElement_inv] at h
  simpa using (N i).inv_mem h

lemma N_eq (i : Fin 3) : N i = (kill i).ker := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    · intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      simp [kill]
  · intro g hg
    have hn : (N i).Normal := Subgroup.normalClosure_normal
    have hgen : (QuotientGroup.mk' (N i)).comp (kill i) = QuotientGroup.mk' (N i) := by
      apply FreeGroup.ext_hom
      intro j
      by_cases h : j = i
      · subst h
        have : FreeGroup.of j ∈ N j := Subgroup.subset_normalClosure rfl
        simp [kill, (QuotientGroup.eq_one_iff _).2 this]
      · simp [kill, h]
    have := congrArg (fun f => f g) hgen
    simp only [MonoidHom.comp_apply] at this
    rw [MonoidHom.mem_ker] at hg
    rw [hg] at this
    simpa using ((QuotientGroup.eq_one_iff g).1 this.symm)

end OMA.S_mo_220169

theorem OMA.solution : type_of% @OMA.S_mo_220169.main := by
  refine ⟨OMA.S_mo_220169.N_eq, ?_⟩
  intro u hu v hv w hw
  have hvw0 := OMA.S_mo_220169.comm_mem_left 1 w hv
  have hvw1 := OMA.S_mo_220169.comm_mem_right 2 v hw
  refine ⟨⟨OMA.S_mo_220169.comm_mem_left 0 _ hu, OMA.S_mo_220169.comm_mem_right 1 _ hvw0⟩,
    OMA.S_mo_220169.comm_mem_right 2 _ hvw1⟩
