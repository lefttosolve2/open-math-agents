import OMAStatements.S_mo_404719
import Mathlib

/-!
An unknotting isotopy identifies the complement of the connected sum with the
standard plane complement. The standard complement has cyclic fundamental group:
its normal punctured plane has polar coordinates and the circle is covered by ℝ.
The remaining steps are the injections of the summands' knot groups and the
smooth unknotting criterion for a long knot with cyclic complement group.
-/

namespace OMA.R_mo_404719_R1

open OMA.S_mo_404719 Set

private abbrev Exterior (f : Plane → Ambient) := {x : Ambient // x ∉ range f}

private theorem homeomorph_map_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Function.Injective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(X, Y)) x) := by
  intro a b h
  induction a, b using Path.Homotopic.Quotient.ind₂ with
  | mk p q =>
    change Path.Homotopic.Quotient.mk (p.map e.continuous) =
      Path.Homotopic.Quotient.mk (q.map e.continuous) at h
    have he : e.symm (e x) = x := e.symm_apply_apply x
    have hback := (Path.Homotopic.Quotient.exact h).map
      (⟨e.symm, e.symm.continuous⟩ : C(Y, X))
    have heq (r : Path x x) :
        ((r.map e.continuous).map e.symm.continuous).cast he.symm he.symm = r := by
      ext t
      exact e.symm_apply_apply (r t)
    exact Path.Homotopic.Quotient.eq.mpr (by
      have hh : (((p.map e.continuous).map e.symm.continuous).cast he.symm he.symm).Homotopic
          (((q.map e.continuous).map e.symm.continuous).cast he.symm he.symm) :=
        hback.pathCast he.symm he.symm
      simpa only [heq p, heq q] using hh)

private theorem snd_map_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] (x : X × Y) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.snd : C(X × Y, Y)) x) := by
  intro a b h
  induction a, b using Path.Homotopic.Quotient.ind₂ with
  | mk p q =>
    change Path.Homotopic.Quotient.mk (p.map continuous_snd) =
      Path.Homotopic.Quotient.mk (q.map continuous_snd) at h
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_fst) (q.map continuous_fst)
    obtain ⟨G⟩ := Path.Homotopic.Quotient.exact h
    apply Path.Homotopic.Quotient.eq.mpr
    refine ⟨{ toFun := fun z => (F z, G z)
              continuous_toFun := F.continuous.prodMk G.continuous
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro t
      exact Prod.ext (F.apply_zero t) (G.apply_zero t)
    · intro t
      exact Prod.ext (F.apply_one t) (G.apply_one t)
    · intro t s hs
      rcases hs with hs | hs
      · subst s
        simp
      · have hs' : s = 1 := mem_singleton_iff.mp hs
        subst s
        simp

private noncomputable def planeComplex : Plane ≃L[ℝ] ℂ :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans Complex.equivRealProdCLM.symm

private noncomputable def planePolar : {x : Plane // x ≠ 0} ≃ₜ Circle × Ioi (0 : ℝ) :=
  (planeComplex.toHomeomorph.subtype (q := fun z : ℂ => z ∈ ({0}ᶜ : Set ℂ)) (by
    intro x
    simp)).trans (homeomorphUnitSphereProd ℂ)

private noncomputable def standardExterior : Exterior standardPlane ≃ₜ (Plane × Ioi (0 : ℝ)) × Circle := by
  have hm (x : Ambient) : x ∈ range standardPlane ↔ x.2 = 0 := by
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
  exact {
    toFun := fun x => ((x.1.1, (planePolar ⟨x.1.2, (hm x.1).not.mp x.2⟩).2),
      (planePolar ⟨x.1.2, (hm x.1).not.mp x.2⟩).1)
    invFun := fun y => ⟨(y.1.1, (planePolar.symm (y.2, y.1.2)).1),
      (hm _).not.mpr (planePolar.symm (y.2, y.1.2)).2⟩
    left_inv := by
      intro x
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact congrArg Subtype.val (planePolar.symm_apply_apply ⟨x.1.2, (hm x.1).not.mp x.2⟩)
    right_inv := by
      rintro ⟨⟨x, r⟩, c⟩
      change ((x, (planePolar (planePolar.symm (c, r))).2),
        (planePolar (planePolar.symm (c, r))).1) = ((x, r), c)
      rw [planePolar.apply_symm_apply]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private theorem circle_cyclic (x : Circle) : IsCyclic (FundamentalGroup Circle x) := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective x
  let fiber : Circle.exp ⁻¹' {x} := ⟨t, ht⟩
  let e := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv fiber
  exact isCyclic_of_injective (e.trans MulOpposite.opMulEquiv.symm).toMonoidHom
    (e.trans MulOpposite.opMulEquiv.symm).injective

private theorem standard_exterior_cyclic (x : Exterior standardPlane) :
    IsCyclic (FundamentalGroup (Exterior standardPlane) x) := by
  let _ : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace nonempty_Ioi
  let _ : IsCyclic (FundamentalGroup Circle (ContinuousMap.snd (standardExterior x))) :=
    circle_cyclic (standardExterior x).2
  have hc : IsCyclic (FundamentalGroup ((Plane × Ioi (0 : ℝ)) × Circle) (standardExterior x)) :=
    isCyclic_of_injective _ (snd_map_injective (standardExterior x))
  let _ := hc
  exact isCyclic_of_injective _ (homeomorph_map_injective standardExterior x)

private theorem unknotted_exterior_cyclic {f : Plane → Ambient} (hf : IsUnknotted f)
    (x : Exterior f) : IsCyclic (FundamentalGroup (Exterior f) x) := by
  obtain ⟨h, hsmooth, _, _, hinv, hplane⟩ := hf
  obtain ⟨inv, hinvSmooth, hleft, hright⟩ := hinv 1 (right_mem_Icc.mpr zero_le_one)
  let e : Ambient ≃ₜ Ambient := {
    toFun := fun x => h (1, x)
    invFun := inv
    left_inv := hleft
    right_inv := hright
    continuous_invFun := hinvSmooth.continuous }
  let eExterior : Exterior f ≃ₜ Exterior standardPlane := e.subtype (by
    intro y
    apply not_congr
    rw [← hplane]
    change y ∈ range f ↔ e y ∈ e '' range f
    exact ⟨fun hy => mem_image_of_mem e hy, fun ⟨z, hz, heq⟩ => e.injective heq ▸ hz⟩)
  let _ := standard_exterior_cyclic (eExterior x)
  exact isCyclic_of_injective _ (homeomorph_map_injective eExterior x)

/-- The two summand groups inject into the connected-sum complement group. -/
def H1 : Prop :=
  ∀ f g : Plane → Ambient, IsLongKnot f → IsLongKnot g →
    ∃ (x : Exterior (connectedSum f g)) (a : Exterior f) (b : Exterior g),
      (∃ i : FundamentalGroup (Exterior f) a →* FundamentalGroup (Exterior (connectedSum f g)) x,
        Function.Injective i) ∧
      (∃ j : FundamentalGroup (Exterior g) b →* FundamentalGroup (Exterior (connectedSum f g)) x,
        Function.Injective j)

/-- A long smooth 2-knot with cyclic complement group admits a smooth unknotting. -/
def H2 : Prop :=
  ∀ f : Plane → Ambient, IsLongKnot f →
    (∃ x : Exterior f, IsCyclic (FundamentalGroup (Exterior f) x)) → IsUnknotted f

theorem main : H1 → H2 → type_of% @OMA.S_mo_404719.main := by
  intro hinject hunknot f g hf hg hsum
  obtain ⟨x, a, b, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hinject f g hf hg
  let _ := unknotted_exterior_cyclic hsum x
  exact ⟨hunknot f hf ⟨a, isCyclic_of_injective i hi⟩,
    hunknot g hg ⟨b, isCyclic_of_injective j hj⟩⟩

end OMA.R_mo_404719_R1
