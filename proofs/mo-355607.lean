import OMAStatements.S_mo_355607

open OMA.S_mo_355607

theorem OMA.solution : type_of% @OMA.S_mo_355607.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f r s _ hs
    constructor
    · rintro rfl
      exact hs
    · rintro ⟨⟨y, hy⟩, hl⟩
      obtain ⟨ys, hys⟩ := hs.1
      obtain ⟨xr, hxr⟩ := hl ys
      obtain ⟨xs, hxs⟩ := hs.2 y
      exact le_antisymm (hxr.trans (hys xr)) (hxs.trans (hy xs))
  · intro X Y f e r hswap hr
    obtain ⟨x, hx⟩ := hr.1
    constructor
    · refine ⟨e x, fun x' => ?_⟩
      change f x' (e x) ≤ r
      rw [hswap, e.symm_apply_apply]
      exact hx (e x')
    · intro y
      obtain ⟨y', hy'⟩ := hr.2 (e.symm y)
      refine ⟨e.symm y', ?_⟩
      change r ≤ f (e.symm y') y
      rw [hswap, e.apply_symm_apply]
      exact hy'
  · refine ⟨fun p => Real.cos p.1, Real.contDiff_cos.comp contDiff_fst, ?_, ?_⟩
    · refine ⟨⟨Real.pi, fun _ => ?_⟩, fun x => ⟨0, Real.neg_one_le_cos x⟩⟩
      exact le_of_eq Real.cos_pi
    · refine ⟨⟨0, Real.cos_le_one⟩, fun _ => ⟨0, ?_⟩⟩
      exact le_of_eq Real.cos_zero.symm
