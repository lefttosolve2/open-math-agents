import OMAStatements.S_mo_380555
import Mathlib

/-!
# Covering spaces over a convergent sequence can lack an equalizer

Let X be the one-point compactification of the discrete natural numbers. On the
trivial cover X × ℕ take the two endomorphisms over X given on the second
coordinate by the constant zero and by the function that is zero at (n,n) and
one elsewhere. The latter is continuous because its restriction to sheet n
uses the clopen singleton {n}.

The one-point space supported over n is a cover. Sending its point to (n,n)
equalizes the endomorphisms, so a categorical equalizer must have a point over
each n. Its structure arrow cannot have a point over infinity, where the two
endomorphisms disagree on every sheet. An evenly covered neighborhood of
infinity with empty fiber would then miss all the finite points, contrary to
their density. Thus these endomorphisms have no equalizer in the full category
of covers specified by the question.

Source: https://mathoverflow.net/questions/380555
-/

open CategoryTheory CategoryTheory.Limits Topology Set
open OMA.S_mo_380555
open scoped Classical

universe u

private abbrev Sheet := ULift.{u} ℕ
private abbrev Base := OnePoint Sheet.{u}

private theorem isolated_nat (k : Sheet.{u}) : IsOpen ({(k : Base.{u})} : Set _) := by
  simpa using OnePoint.isOpenMap_coe ({k} : Set (Sheet.{u})) (isOpen_discrete _)

private theorem point_cover (k : Sheet.{u}) : IsCoveringMap (fun _ : PUnit.{u+1} => (k : Base.{u})) := by
  classical
  let s : Set (Base.{u}) := {(k : Base.{u})}
  let point : s := ⟨_,rfl⟩
  let j : PUnit.{u+1} → s := fun _ => point
  intro x
  by_cases hx : x = (k : Base.{u})
  · subst x
    exact ((IsCoveringMap.of_discreteTopology j point).subtypeVal_comp s (isolated_nat k)).to_isEvenlyCovered_preimage
  · have : IsEmpty ((fun _ : PUnit.{u+1} => (k : Base.{u})) ⁻¹' {x}) :=
      ⟨fun t => hx t.2.symm⟩
    apply IsEvenlyCovered.of_preimage_eq_empty _ (isClosed_singleton.isOpen_compl.mem_nhds hx)
    simp

private theorem product_cover : IsCoveringMap (Prod.fst : Base.{u} × Sheet.{u} → Base.{u}) := by
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Sheet.{u})
  refine ⟨inferInstance, univ, mem_univ _, isOpen_univ, by simp, ?_, ?_⟩
  · exact {
      toFun := fun z => (⟨z.1.1,trivial⟩, z.1.2)
      invFun := fun z => ⟨(z.1.1,z.2),trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · exact fun _ => rfl

private theorem not_closed_image {E : Type u} [TopologicalSpace E] (p : E → Base.{u})
    (h : IsCoveringMap p) (hn : ∀ n : Sheet.{u}, (n : Base.{u}) ∈ range p)
    (hinf : OnePoint.infty ∉ range p) : False := by
  obtain ⟨_,U,hi,ho,_,e,_⟩ := h OnePoint.infty
  have : NoncompactSpace (Sheet.{u}) := ⟨fun hc => Set.infinite_univ (isCompact_iff_finite.mp hc)⟩
  have ht := OnePoint.denseRange_coe.exists_mem_open ho ⟨_,hi⟩
  obtain ⟨n,hm⟩ := ht
  obtain ⟨t,ht⟩ := hn n
  have t' : p ⁻¹' U := ⟨t, by change p t ∈ U; rwa [ht]⟩
  exact hinf ⟨(e t').2.1,(e t').2.2⟩

private theorem comparison_continuous :
    Continuous (fun z : Base.{u} × Sheet.{u} => if z.1 = (z.2 : Base.{u}) then (0 : Sheet.{u}) else 1) := by
  apply continuous_prod_of_discrete_right.mpr
  intro n
  have hc : IsClopen ({(n : Base.{u})} : Set _) := ⟨isClosed_singleton,isolated_nat n⟩
  apply Continuous.if _ continuous_const continuous_const
  intro x hx
  change x ∈ frontier ({↑n} : Set Base.{u}) at hx
  rw [hc.frontier_eq] at hx
  exact hx.elim

private theorem no_finite_limits : ¬ HasFiniteLimits (Cov (TopCat.of (Base.{u}))) := by
  classical
  intro hlim
  let X := TopCat.of (Base.{u})
  let : HasFiniteLimits (Cov X) := hlim
  let p : TopCat.of (Base.{u} × Sheet.{u}) ⟶ X := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let A : Cov X := ⟨Over.mk p, product_cover⟩
  let f₀ : A.obj.left ⟶ A.obj.left :=
    TopCat.ofHom ⟨fun z => (z.1,0), continuous_fst.prodMk continuous_const⟩
  let f₁ : A.obj.left ⟶ A.obj.left := TopCat.ofHom
    ⟨fun z => (z.1, if z.1 = (z.2 : Base.{u}) then 0 else 1),
      continuous_fst.prodMk comparison_continuous⟩
  let f : A ⟶ A := ObjectProperty.homMk (Over.homMk f₀ (by rfl))
  let g : A ⟶ A := ObjectProperty.homMk (Over.homMk f₁ (by rfl))
  let E := equalizer f g
  let i : E ⟶ A := equalizer.ι f g
  -- Any equalizer must meet every finite fiber and miss the fiber at infinity.
  apply not_closed_image E.obj.hom E.property
  · intro n
    let u : TopCat.of PUnit.{u+1} ⟶ X := TopCat.ofHom ⟨fun _ => (n : Base.{u}), continuous_const⟩
    let T : Cov X := ⟨Over.mk u, point_cover n⟩
    let v : T.obj.left ⟶ A.obj.left := TopCat.ofHom ⟨fun _ => ((n : Base.{u}), n), continuous_const⟩
    let j : T ⟶ A := ObjectProperty.homMk (Over.homMk v (by rfl))
    have eq : j ≫ f = j ≫ g := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      apply TopCat.ext
      intro x
      change ((n : Base.{u}), (0 : Sheet.{u})) = (↑n,if (n : Base.{u}) = ↑n then 0 else 1)
      simp
    -- The single point over n is itself a covering space.
    let k : T ⟶ E := equalizer.lift j eq
    exact ⟨k.hom.left PUnit.unit,DFunLike.congr_fun (congrArg TopCat.Hom.hom (Over.w k.hom)) PUnit.unit⟩
  · rintro ⟨y,hy⟩
    let z : Base.{u} × Sheet.{u} := i.hom.left y
    have hz : z.1 = E.obj.hom y :=
      DFunLike.congr_fun (congrArg TopCat.Hom.hom (Over.w i.hom)) y
    have he := congrArg (fun v : E ⟶ A => (v.hom.left y : Base.{u} × Sheet.{u}).2) (equalizer.condition f g)
    change (0 : Sheet.{u}) = (if z.1 = (z.2 : Base.{u}) then 0 else 1) at he
    simp [hz,hy] at he

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380555.main) := by
  intro h
  apply no_finite_limits
  exact (h _).choose
