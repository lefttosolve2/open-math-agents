import OMAStatements.S_mo_41358

open OMA.S_mo_41358

theorem OMA.solution : type_of% @OMA.S_mo_41358.main := by
  have he : sumLattice.range = parityMap.ker := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      change ((w.1+w.2+(w.1-w.2):ℤ):ZMod 2)=0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2
      exact ⟨w.1,by ring⟩
    · intro h
      change ((v.1+v.2:ℤ):ZMod 2)=0 at h
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
      exact ⟨(k,v.1-k),Prod.ext (by dsimp [sumLattice]; omega) (by dsimp [sumLattice]; omega)⟩
  refine ⟨he,?_⟩
  have hs : Function.Surjective parityMap := by
    intro a
    refine ⟨(a.val,0),?_⟩
    change (((a.val:ℤ)+0:ℤ):ZMod 2)=a
    simp
  rw [he,AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs]
  simp