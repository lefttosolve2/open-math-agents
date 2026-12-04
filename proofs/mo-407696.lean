import OMAStatements.S_mo_407696

open OMA.S_mo_407696
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_407696.main := by
  let e : ℝ ≃ interval :=
    { toFun := fun x => ⟨Real.arctan x, Real.arctan_mem_Ioo x⟩
      invFun := fun x => Real.tan x.val
      left_inv := Real.tan_arctan
      right_inv := by
        intro x
        apply Subtype.ext
        have hx : x.val ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := x.property
        exact Real.arctan_tan hx.1 hx.2 }
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · intro x
    apply contMDiffAt_iff_target.mpr
    refine ⟨(Real.continuous_arctan.subtype_mk Real.arctan_mem_Ioo).continuousAt, ?_⟩
    change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.arctan x
    exact Real.contDiff_arctan.contDiffAt.contMDiffAt
  · intro x
    apply (contMDiffAt_subtype_iff (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
      (U := interval) (f := Real.tan) (x := x)).mpr
    apply ContDiffAt.contMDiffAt
    exact Real.contDiffAt_tan.mpr (ne_of_gt (Real.cos_pos_of_mem_Ioo x.property))
