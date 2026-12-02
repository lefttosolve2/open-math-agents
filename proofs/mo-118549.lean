import OMAStatements.S_mo_118549
import Mathlib
open OMA.S_mo_118549

private def proj : R →ₗ[R] R := LinearMap.mulRight R (!![1,0;0,0] : R)
private def dbl : R →ₗ[R] R := (2 : ℕ) • LinearMap.id
private theorem dbl_apply (x : R) : dbl x = x + x := by simp [dbl, two_smul]
private theorem oddEntry : (proj 1) ∉ dbl.range := by
  rintro ⟨y,hy⟩
  have h := congrFun (congrFun hy 0) 0
  simp [dbl_apply, proj, LinearMap.mulRight_apply] at h
  omega

theorem OMA.solution : type_of% @OMA.S_mo_118549.main := by
  let I := proj.ker
  let f := I.liftQ proj (le_refl _)
  refine ⟨I, dbl, ?_, ?_, ?_, ⟨f, ?_⟩, ⟨dbl.range.mkQ.comp f, ?_⟩, ?_⟩
  · intro h
    let b : R := !![0,0;0,1]
    have hb : b ∈ I := by
      change (!![0,0;0,1] : R) * !![1,0;0,0] = 0
      decide
    rw [h] at hb
    have he : b = 0 := hb
    have := congrFun (congrFun he 1) 1
    norm_num [b] at this
  · intro h
    have h1 : (1 : R) ∈ I := h ▸ Submodule.mem_top
    exact oddEntry ((show proj 1 = 0 from h1) ▸ dbl.range.zero_mem)
  · intro x y h
    ext i j
    have := congrFun (congrFun h i) j
    simp only [dbl_apply, Matrix.add_apply] at this
    omega
  · intro h
    have he := DFunLike.congr_fun h (I.mkQ 1)
    exact oddEntry ((show proj 1 = 0 from he) ▸ dbl.range.zero_mem)
  · intro h
    have he := DFunLike.congr_fun h (I.mkQ 1)
    exact oddEntry ((Submodule.Quotient.mk_eq_zero _).mp he)
  · rintro ⟨s,hs⟩
    let z := dbl.range.mkQ (proj 1)
    have hz : z + z = 0 := by
      change dbl.range.mkQ (proj 1) + dbl.range.mkQ (proj 1) = 0
      rw [← map_add]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨_, dbl_apply _⟩
    have hs0 : s z = 0 := by
      have hh := congrArg s hz
      rw [map_add, map_zero] at hh
      ext i j
      have := congrFun (congrFun hh i) j
      simp only [Matrix.add_apply, Matrix.zero_apply] at this ⊢
      omega
    have he := DFunLike.congr_fun hs z
    change dbl.range.mkQ (s z) = z at he
    rw [hs0, map_zero] at he
    exact oddEntry ((Submodule.Quotient.mk_eq_zero _).mp he.symm)
