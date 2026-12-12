import OMAStatements.S_mo_412326
import Mathlib

open Submodule
theorem OMA.solution : type_of% @OMA.S_mo_412326.main := by
  constructor
  · intro R M _ _ _
    constructor
    · intro h x y
      have ht : x+y ∈ (R ∙ (x+y)) ⊓ ((R ∙ x) ⊔ (R ∙ y)) :=
        ⟨mem_span_singleton_self _,mem_sup.mpr
          ⟨x,mem_span_singleton_self _,y,mem_span_singleton_self _,rfl⟩⟩
      rw [h] at ht
      obtain ⟨u,hu,v,hv,he⟩ := mem_sup.mp ht
      obtain ⟨a,ha⟩ := mem_span_singleton.mp hu.1
      obtain ⟨b,hb⟩ := mem_span_singleton.mp hu.2
      obtain ⟨c,hc⟩ := mem_span_singleton.mp hv.2
      exact ⟨a,b,c,ha.trans hb.symm,by rw [sub_smul,one_smul,ha,hc,← he]; abel⟩
    · intro h U V W
      apply le_antisymm
      · intro z hz
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hz.2
        obtain ⟨a,b,c,ha,hc⟩ := h x y
        exact mem_sup.mpr ⟨_,⟨U.smul_mem a hz.1,by rw [ha];exact V.smul_mem _ hx⟩,
          _,⟨U.smul_mem (1-a) hz.1,by rw [hc];exact W.smul_mem _ hy⟩,
          by rw [← add_smul,add_sub_cancel,one_smul]⟩
      · exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  · intro D occurs good down bound
    refine ⟨fun h i _ => h i,?_⟩
    intro h i hi
    by_cases he : i ≤ D+1
    · exact h i he hi
    have ho := down (D+1) i (by omega) (by omega) hi
    have := bound _ ho (h _ le_rfl ho)
    omega
