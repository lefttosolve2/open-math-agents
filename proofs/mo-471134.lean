import OMAStatements.S_mo_471134
import Mathlib

open OMA.S_mo_471134 Set Filter

private lemma branch {X I : Type*} [TopologicalSpace X] (s : Finset I) (P : I → Set X) (U : Set X) (ho : IsOpen U) (hn : U.Nonempty) (hc : ∀ i, IsClosed (P i)) (h : ∀ x ∈ U, ∃ i ∈ s, x ∈ P i) : ∃ i, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ P i := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => obtain ⟨x,hx⟩ := hn; simpa using h x hx
  | @insert a s ha ih =>
    by_cases H : U ⊆ P a
    · exact ⟨a,U,ho,hn,Subset.rfl,H⟩
    · obtain ⟨x,hx,hxa⟩ := not_subset.mp H
      obtain ⟨i,V,hV,hN,hsub,hP⟩ := ih (U \ P a) (ho.sdiff (hc a)) ⟨x,hx,hxa⟩ (by
        intro y hy
        obtain ⟨j,hj,hj'⟩ := h y hy.1
        exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (by rintro rfl; exact hy.2 hj'),hj'⟩)
      exact ⟨i,V,hV,hN,fun y hy => (hsub hy).1,hP⟩

theorem OMA.solution : type_of% @OMA.S_mo_471134.main := by
  classical
  intro d G _ _ Ω ho hc hin θ _ _ _ _ hf
  let A (g : G) := matrixAction g.val
  have mul (g k : G) (x : Point d) : A (g*k) x = A g (A k x) := by simp [A,matrixAction,Module.End.mul_apply]
  have one (x : Point d) : A 1 x = x := by simp [A,matrixAction]
  have mem (g : G) (x : Ω) : A g x ∈ Ω := by simpa [A] using hin g⁻¹ x.property
  let p (g : G) : Equiv.Perm Ω := { toFun := fun x => ⟨_,mem g x⟩, invFun := fun x => ⟨_,mem g⁻¹ x⟩, left_inv := fun x => Subtype.ext (by change A g⁻¹ (A g x) = _; rw [← mul, inv_mul_cancel,one]), right_inv := fun x => Subtype.ext (by change A g (A g⁻¹ x) = _; rw [← mul,mul_inv_cancel,one]) }
  let ρ : G →* Equiv.Perm Ω := { toFun := p, map_one' := Equiv.ext fun x => Subtype.ext (one x), map_mul' := fun g k => Equiv.ext fun x => Subtype.ext (mul g k x) }
  have an (g : G) (S : Set (Point d)) : AnalyticOnNhd ℂ (A g) S := (LinearMap.toContinuousLinearMap (A g)).analyticOnNhd S
  refine ⟨ρ,?_,fun _ _ => rfl,?_⟩
  · intro g k he
    obtain ⟨x,hx⟩ := hc.nonempty
    have eq : A g = A k := by
      apply LinearMap.ext
      intro y
      apply (an g univ).eqOn_of_preconnected_of_eventuallyEq (an k univ) isPreconnected_univ (Set.mem_univ x) _ (Set.mem_univ y)
      filter_upwards [ho.mem_nhds hx] with z hz
      exact congrArg (fun e : Equiv.Perm Ω => (e ⟨z,hz⟩ : Point d)) he
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.toLin.injective
    exact Units.ext eq
  · intro f
    constructor
    · rintro ⟨⟨F,hF,hval⟩,_,hp⟩
      letI := Fintype.ofFinite G
      let P (g : G) : Set Ω := {x | F x.val = A g x.val}
      have cl (g : G) : IsClosed (P g) := isClosed_eq (continuousOn_iff_continuous_restrict.mp hF.continuousOn) (continuousOn_iff_continuous_restrict.mp (an g Ω).continuousOn)
      obtain ⟨x,hx⟩ := hc.nonempty
      obtain ⟨g,V,hV,⟨v,hv⟩,_,hVp⟩ := branch Finset.univ P univ isOpen_univ ⟨⟨x,hx⟩,trivial⟩ cl (by
        intro y _
        obtain ⟨g,hg⟩ := (hf y (f y)).mp (hp y).symm
        exact ⟨g⁻¹,Finset.mem_univ _,(hval y).trans hg⟩)
      have ev : F =ᶠ[nhds v.val] A g := by
        filter_upwards [(ho.isOpenEmbedding_subtypeVal.isOpenMap V hV).mem_nhds (Set.mem_image_of_mem Subtype.val hv)] with z hz
        obtain ⟨u,hu,rfl⟩ := hz
        exact hVp hu
      refine ⟨g⁻¹,Equiv.ext fun y => Subtype.ext ?_⟩
      simpa [ρ,p] using (hval y).symm.trans (hF.eqOn_of_preconnected_of_eventuallyEq (an g Ω) hc.isPreconnected v.property ev y.property)
    · rintro ⟨g,rfl⟩
      refine ⟨⟨_,an g⁻¹ Ω,fun _ => rfl⟩,⟨_,an (g⁻¹)⁻¹ Ω,fun _ => rfl⟩,fun y => ?_⟩
      exact ((hf y _).mpr ⟨g,rfl⟩).symm
