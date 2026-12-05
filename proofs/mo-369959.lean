import OMAStatements.S_mo_369959
import Mathlib
open OMA.S_mo_369959 Set

private theorem incr {g : ℕ} {L M : AddSubgroup (V g)} [DiscreteTopology M]
    {F : V g → V g} (hc : Continuous F) (h : ∀ x y, x-y ∈ L ↔ F x-F y ∈ M)
    {a : V g} (ha : a ∈ L) (x : V g) : F (x+a)-F x = F a-F 0 := by
  let d : V g → M := fun y => ⟨F (y+a)-F y, (h _ _).mp (by simpa using ha)⟩
  have hd : Continuous d := (hc.comp (continuous_id.add continuous_const) |>.sub hc).subtype_mk _
  have hloc : IsLocallyConstant d := fun s => hd.isOpen_preimage s (isOpen_discrete s)
  have e : d x = d 0 := hloc.apply_eq_of_preconnectedSpace x 0
  simpa [d] using congrArg Subtype.val e

private theorem affineLift {g : ℕ} {L M : AddSubgroup (V g)} (hL : FullLattice L) (hM : FullLattice M)
    {F : V g → V g} (hf : Differentiable ℂ F) (h : ∀ x y, x-y ∈ L ↔ F x-F y ∈ M) :
    ∀ x, F x - F 0 = fderiv ℂ F 0 x := by
  obtain ⟨_, K, hK, hrep⟩ := hL
  letI : DiscreteTopology M := hM.1
  have add : ∀ x v, F (x+v)-F x = F v-F 0 := by
    intro x v
    let D : V g → V g := fun z => F (z+v)-F z
    have hd : Differentiable ℂ D := (hf.comp (differentiable_id.add (differentiable_const v))).sub hf
    have sub : range D ⊆ D '' K := by
      rintro _ ⟨z,rfl⟩
      obtain ⟨k,hk,hm⟩ := hrep z
      refine ⟨k,hk,?_⟩
      have h1 := incr hf.continuous h hm (k+v)
      have h2 := incr hf.continuous h hm k
      rw [show k+v+(z-k) = z+v by abel] at h1
      rw [show k+(z-k) = z by abel] at h2
      dsimp [D]
      rw [← h2] at h1
      linear_combination -h1
    simpa [D] using hd.apply_eq_apply_of_bounded ((hK.image hd.continuous).isBounded.subset sub) x 0
  let A := fderiv ℂ F 0
  have hd : ∀ x, HasFDerivAt F A x := by
    intro x
    have hf0 : HasFDerivAt F A (id x-x) := by simpa [A] using (hf 0).hasFDerivAt
    have hc := (hf0.comp (f := fun y => id y - x) x ((hasFDerivAt_id x).sub_const x)).add_const (F x-F 0)
    have eqf : F = fun y => F (y-x) + (F x-F 0) := by
      funext y
      have hh := add x (y-x)
      rw [show x+(y-x)=y by abel] at hh
      linear_combination hh
    nth_rw 1 [eqf]
    simpa only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using hc
  intro x
  let D := F - ⇑A
  have hD : ∀ y, HasFDerivAt D (0 : V g →L[ℂ] V g) y := by
    intro y
    simpa only [D, sub_self] using (hd y).sub (A.hasFDerivAt (x := y))
  have hloc : IsLocallyConstant D :=
    isLocallyConstant_of_fderiv_eq_zero (fun y => (hD y).differentiableAt)
      (fun y => (hD y).fderiv)
  have hh := hloc.apply_eq_of_preconnectedSpace x 0
  change F x - A x = F 0 - A 0 at hh
  rw [map_zero, sub_zero] at hh
  change F x - F 0 = A x
  linear_combination hh

theorem OMA.solution : type_of% @OMA.S_mo_369959.main := by
  intro g hg L M hL hM
  constructor
  · rintro ⟨F,hf,hi,h⟩
    let A := fderiv ℂ (⇑F) 0
    have e : ∀ x, F x-F 0 = A x := affineLift hL hM hf h
    have bij : Function.Bijective A := by
      constructor
      · intro x y he
        apply F.injective
        simpa only [← e, sub_left_inj] using he
      · intro y
        refine ⟨F.symm (y+F 0), ?_⟩
        rw [← e]; simp
    let B := LinearEquiv.ofBijective A.toLinearMap bij
    refine ⟨B,?_⟩
    ext y
    obtain ⟨x,rfl⟩ := B.surjective y
    rw [B.injective.mem_set_image]
    change x ∈ L ↔ A x ∈ M
    simpa only [sub_zero,e] using h x 0
  · rintro ⟨A, hA⟩
    refine ⟨A.toEquiv,A.toContinuousLinearEquiv.differentiable,A.symm.toContinuousLinearEquiv.differentiable,?_⟩
    intro x y
    change x-y ∈ L ↔ A x-A y ∈ M
    rw [← map_sub]
    change x-y ∈ L ↔ A (x-y) ∈ (M : Set (V g))
    rw [← hA, A.injective.mem_set_image]
    rfl
