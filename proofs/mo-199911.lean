import OMAStatements.S_mo_199911

open OMA.S_mo_199911

theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  let axis := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
  have he : ((1,0) : ℂ × ℂ) ∈ axis := rfl
  have hne : ((1,0) : ℂ × ℂ) ≠ 0 := by simp
  constructor
  · refine ⟨axis, ?_, ?_, ?_⟩
    · intro h
      exact hne ((Submodule.mem_bot ℂ).mp (h ▸ he))
    · intro h
      have ht : ((0,1) : ℂ × ℂ) ∈ axis := h ▸ Submodule.mem_top
      have : (1:ℂ) = 0 := ht
      exact one_ne_zero this
    · intro g x hx
      have hzero : x.2 = 0 := hx
      let H : Subgroup ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) := {
        carrier := fun f => f x = x
        one_mem' := rfl
        mul_mem' := by
          intro f g hf hg
          change f (g x) = x
          rw [show g x = x from hg,show f x=x from hf]
        inv_mem' := by
          intro f hf
          change f.symm x = x
          nth_rw 1 [← (show f x = x from hf)]
          exact f.symm_apply_apply x }
      have hs : shear ∈ H := by
        change (x.1+x.2,x.2)=x
        rw [hzero,add_zero]
        exact Prod.ext rfl hzero.symm
      have hg : g.1 ∈ H := (Subgroup.zpowers_le.2 hs) g.2
      change g.1 x = x at hg
      rw [hg]
      exact hx
  · have hcommon (U : Submodule ℂ (ℂ × ℂ)) (hU : U ≠ ⊥)
        (hs : stableUnderShear U) : ((1,0) : ℂ × ℂ) ∈ U := by
      obtain ⟨x,hx,hx0⟩ := U.ne_bot_iff.mp hU
      by_cases hy : x.2=0
      · have hxx : x.1 ≠ 0 := by
          intro he
          exact hx0 (Prod.ext he hy)
        have h := U.smul_mem x.1⁻¹ hx
        convert h using 1
        exact Prod.ext (by simp [hxx]) (by simp [hy])
      · have hd := U.sub_mem (hs x hx) hx
        have he : shear x - x = (x.2,0) := by ext <;> simp [shear]
        rw [he] at hd
        have h := U.smul_mem x.2⁻¹ hd
        convert h using 1
        exact Prod.ext (by simp [hy]) (by simp)
    intro U V hU hV hu hv hd
    exact hne (Submodule.disjoint_def.mp hd _ (hcommon U hU hu) (hcommon V hV hv))
