import OMAStatements.S_mo_96275

open OMA.S_mo_96275
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hinter r hr hmin
  have inter (x : F) : A (i x) = i (B x) := LinearMap.congr_fun hinter x
  have hR {x : E} (hx : x ∈ i.range) : A x ∈ i.range := by
    obtain ⟨z,rfl⟩ := hx
    exact ⟨B z,(inter z).symm⟩
  have hO {x : E} (hx : x ∈ i.rangeᗮ) : A x ∈ i.rangeᗮ := by
    intro y hy
    rw [← hA y x]
    exact hx (A y) (hR hy)
  constructor
  · intro h s x _ hx hxs
    exact h.2 s ⟨x,hx,hxs⟩
  · intro h
    refine ⟨?_,?_⟩
    · obtain ⟨x,hx,hxr⟩ := hr
      exact ⟨i x,fun e => hx (hi (e.trans (map_zero i).symm)),by rw [inter,hxr,map_smul]⟩
    · intro s ⟨x,hx,hxs⟩
      let y := i.range.starProjection x
      let z := x-y
      have hy : y ∈ i.range := i.range.starProjection_apply_mem x
      have hz : z ∈ i.rangeᗮ := i.range.sub_starProjection_mem_orthogonal x
      have hsum : y+z=x := by dsimp [z]; abel
      have e : A y-s•y = -(A z-s•z) := by
        have he := hxs
        rw [← hsum,map_add,smul_add] at he
        rw [eq_neg_iff_add_eq_zero]
        rw [sub_add_sub_comm,he,sub_self]
      have hv : A y-s•y = 0 := by
        have hm : A y-s•y ∈ i.range := i.range.sub_mem (hR hy) (i.range.smul_mem s hy)
        have hn : A y-s•y ∈ i.rangeᗮ := e ▸ i.rangeᗮ.neg_mem (i.rangeᗮ.sub_mem (hO hz) (i.rangeᗮ.smul_mem s hz))
        exact inner_self_eq_zero.mp (hn _ hm)
      by_cases hy0 : y = 0
      · have ex : x = z := by rw [hy0,zero_add] at hsum; exact hsum.symm
        exact h s x (ex.symm ▸ hz) hx hxs
      · obtain ⟨w,hw⟩ := hy
        apply hmin s
        refine ⟨w,?_,hi ?_⟩
        · intro hzero
          exact hy0 (hw.symm.trans (hzero ▸ map_zero i))
        · rw [map_smul,← inter,hw]
          exact sub_eq_zero.mp hv
