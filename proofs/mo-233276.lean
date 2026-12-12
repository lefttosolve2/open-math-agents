import OMAStatements.S_mo_233276
import Mathlib

-- Problem: mo-233276
-- Upstream: https://mathoverflow.net/questions/233276
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_233276

open OMA.S_mo_233276
open scoped commutatorElement

private theorem short_exp (t : ℂ) (v : Column) :
    x t v = v + t • raiseShort v + (t^2 / 2) • raiseShort (raiseShort v) := by
  rcases v with ⟨a,b,c,d,e,f,g⟩
  simp only [x, Equiv.coe_fn_mk, shortStep, raiseShort, Prod.mk_add_mk,
    Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem long_exp (t : ℂ) (v : Column) :
    y t v = v + t • raiseLong v + (t^2 / 2) • raiseLong (raiseLong v) := by
  rcases v with ⟨a,b,c,d,e,f,g⟩
  simp [y, longStep, raiseLong, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]

private theorem range_eq_rootElements (u : ℂ → Equiv.Perm Column) (E : Column → Column)
    (hu : ∀ t v, u t v = v + t • E v + (t^2 / 2) • E (E v)) :
    Set.range u = rootElements E := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, hu t⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Equiv.ext fun v => (hu t v).trans (ht v).symm⟩

private def longHom : Multiplicative ℂ →* Equiv.Perm Column where
  toFun t := y t.toAdd
  map_one' := by
    apply Equiv.ext
    rintro ⟨a,b,c,d,e,f,g⟩
    change longStep 0 (a,b,c,d,e,f,g) = (a,b,c,d,e,f,g)
    simp [longStep]
  map_mul' s t := by
    apply Equiv.ext
    rintro ⟨a,b,c,d,e,f,g⟩
    change longStep (s.toAdd + t.toAdd) (a,b,c,d,e,f,g) =
      longStep s.toAdd (longStep t.toAdd (a,b,c,d,e,f,g))
    simp [longStep, add_mul, add_assoc]
    exact ⟨add_comm _ _, add_comm _ _⟩

private theorem longHom_range : longHom.range = radicalA1 := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    exact Subgroup.subset_closure ⟨t.toAdd, rfl⟩
  · apply (Subgroup.closure_le _).2
    rintro _ ⟨t, rfl⟩
    exact ⟨Multiplicative.ofAdd t, rfl⟩

private noncomputable def longEquiv : Multiplicative ℂ ≃* radicalA1 :=
  MulEquiv.ofBijective
    (longHom.codRestrict radicalA1 fun t => Subgroup.subset_closure ⟨t.toAdd, rfl⟩) (by
      constructor
      · intro s t h
        have hp : y s.toAdd = y t.toAdd := congrArg Subtype.val h
        have hc := congrArg (fun p : Equiv.Perm Column => (p (0,0,1,0,0,0,0)).2.1) hp
        change 0 + s.toAdd * 1 = 0 + t.toAdd * 1 at hc
        simpa using hc
      · intro z
        have hz : z.val ∈ longHom.range := longHom_range.symm ▸ z.property
        obtain ⟨t, ht⟩ := hz
        exact ⟨t, Subtype.ext ht⟩)

private theorem short_apply (t : ℂ) (v : Column) : x t v = shortStep t v := rfl
private theorem long_apply (t : ℂ) (v : Column) : y t v = longStep t v := rfl
private theorem short_inv_apply (t : ℂ) (v : Column) :
    (x t)⁻¹ v = shortStep (-t) v := rfl
private theorem long_inv_apply (t : ℂ) (v : Column) :
    (y t)⁻¹ v = longStep (-t) v := rfl

private theorem commutators_do_not_commute :
    let a := x 1
    let b := y 1
    let c := ⁅a, b⁆
    let d := ⁅a, c⁆
    c * d ≠ d * c := by
  dsimp only
  intro h
  have hc := congrArg (fun p : Equiv.Perm Column => (p (0,0,0,0,0,0,1)).2.1) h
  simp only [commutatorElement_def, mul_inv_rev, inv_inv] at hc
  norm_num [Equiv.Perm.mul_apply, short_apply, long_apply, short_inv_apply, long_inv_apply,
    shortStep, longStep] at hc

private theorem obstruction (A : Type) [CommGroup A] (φ : radicalA1 →* MulAut A) :
    ¬ Nonempty (radicalG2 ≃* SemidirectProduct A radicalA1 φ) := by
  rintro ⟨e⟩
  let a : radicalG2 := ⟨x 1, Subgroup.subset_closure (Or.inl ⟨1, rfl⟩)⟩
  let b : radicalG2 := ⟨y 1, Subgroup.subset_closure (Or.inr ⟨1, rfl⟩)⟩
  let c := ⁅a, b⁆
  let d := ⁅a, c⁆
  let projection : radicalG2 →* radicalA1 := SemidirectProduct.rightHom.comp e.toMonoidHom
  have hcomm (u v : radicalA1) : ⁅u, v⁆ = 1 := by
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    apply longEquiv.symm.injective
    simp only [map_mul, mul_comm]
  have hc : (e c).right = 1 := by
    change projection ⁅a, b⁆ = 1
    rw [map_commutatorElement, hcomm]
  have hd : (e d).right = 1 := by
    change projection ⁅a, c⁆ = 1
    rw [map_commutatorElement, hcomm]
  have he : e c * e d = e d * e c := by
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, hc, hd, map_one, MulAut.one_apply]
      exact mul_comm _ _
    · simp only [SemidirectProduct.mul_right, hc, hd]
  have hcd : c * d = d * c := e.injective (by simpa only [map_mul] using he)
  apply commutators_do_not_commute
  have hp := congrArg radicalG2.subtype hcd
  simp only [c, d, map_mul, map_commutatorElement] at hp
  exact hp

end OMA.Aux_mo_233276

theorem OMA.solution : type_of% @OMA.S_mo_233276.main := by
  open OMA.S_mo_233276 OMA.Aux_mo_233276 in
  refine ⟨?_, ?_, ?_, ⟨longEquiv, fun _ => rfl⟩, obstruction⟩
  · rintro ⟨a,b,c,d,e,f,g⟩
    simp [raiseShort, raiseLong]
  · rw [radicalG2, range_eq_rootElements x raiseShort short_exp,
      range_eq_rootElements y raiseLong long_exp]
  · rw [radicalA1, range_eq_rootElements y raiseLong long_exp]
