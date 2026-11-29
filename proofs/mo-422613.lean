import OMAStatements.S_mo_422613

open OMA.S_mo_422613

theorem OMA.solution : type_of% @OMA.S_mo_422613.main := by
  classical
  intro D L _ _ _ j ρ hρ scal U V T W Z _ _ _ _ _ _ _ _ _ _
    up down incl inclT dW hi hiT hchain commute hfinite x hx a ha clears
  let boundary := up.codRestrict (LinearMap.ker down) (fun y => LinearMap.congr_fun hchain y)
  let cycleIncl := incl.comp (LinearMap.ker down).subtype
  have h₀ (b : Crossed D) : ∃ z : LinearMap.ker down, cycleIncl z = ρ (b * a) • x := by
    obtain ⟨v,hv⟩ := clears b
    have hd : down v = 0 := hiT (by rw [← commute, hv, map_smul, hx, smul_zero, map_zero])
    exact ⟨⟨v,hd⟩, hv⟩
  choose f hf using h₀
  have injC : Function.Injective cycleIncl := hi.comp Subtype.val_injective
  let orbit : Crossed D →ₗ[D] LinearMap.ker down := {
    toFun := f
    map_add' := by
      intro b c
      apply injC
      simp only [hf, map_add, add_mul, add_smul]
    map_smul' := by
      intro s b
      apply injC
      simp only [hf, map_smulₛₗ, smul_mul_assoc, scal, mul_smul, RingHom.id_apply]
      }
  let H := LinearMap.ker down ⧸ LinearMap.range boundary
  let proj := (LinearMap.range boundary).mkQ
  let toH := proj.comp orbit
  have hn : ¬ Function.Injective toH := by
    intro h
    letI : Module.Finite D H := hfinite
    haveI : Module.Finite D (Crossed D) := FiniteDimensional.of_injective toH h
    haveI := Module.Finite.finite_basis (SkewMonoidAlgebra.basisSingleOne (k := D) (G := Multiplicative ℤ))
    exact (not_finite (Multiplicative ℤ))
  obtain ⟨r,s, hrs, hne⟩ := Function.not_injective_iff.mp hn
  let b := r - s
  have hb : b ≠ 0 := sub_ne_zero.mpr hne
  have hz : toH b = 0 := by simpa [b, hrs]
  refine ⟨b,hb,?_⟩
  have hm : orbit b ∈ LinearMap.range boundary := by
    change proj (orbit b) = 0 at hz
    exact (Submodule.Quotient.mk_eq_zero _).mp hz
  obtain ⟨y,hy⟩ := hm
  exact ⟨y,(hf b).symm.trans (congrArg cycleIncl hy.symm)⟩
