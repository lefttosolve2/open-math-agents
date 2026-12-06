import OMAStatements.S_mo_331164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331164.main := by
  intro V _ D br hbr hB hdR x y z F
  have hB' := hB x y z
  have hdR' := fun v => DFunLike.congr_fun (hdR x y z) v
  simp only [OMA.S_mo_331164.dR, OMA.S_mo_331164.R, OMA.S_mo_331164.barD, OMA.S_mo_331164.comm, hbr, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at hB' hdR' ⊢
  ext
  · simp only [Prod.fst_sub]
    exact eq_of_sub_eq_zero ((by abel : _ = _).trans hB')
  · rename_i v
    have h3 := congrArg (fun w => D w v) hB'
    simp only [map_sub, map_add, map_zero, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
      AddMonoidHom.zero_apply] at h3
    have h4 := congrArg₂ (fun a b => a + (2:ℤ) • b) (hdR' v) h3
    simp only [smul_zero, add_zero] at h4
    simp only [Prod.snd_sub, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
      AddMonoidHom.comp_apply, map_sub]
    exact eq_of_sub_eq_zero ((by abel : _ = _).trans h4)
