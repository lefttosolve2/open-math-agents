import OMAStatements.S_mo_392521
import Mathlib

/-!
With K = H ⊔ N, the preimage of Q = H.map (mk' N) under mk' N is K, so the cosets of Q in G ⧸ N
correspond to the cosets of K in G. Both maps are induced on the quotients and are continuous by
the universal property of quotient maps. The pushforward of an invariant measure along the
equivariant homeomorphism is invariant and has the same total mass.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _ Q
  have hK : Q.comap (QuotientGroup.mk' N) = H ⊔ N := by
    show (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H ⊔ N
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have hkey : ∀ a b : G, ((a : G ⧸ N))⁻¹ * (b : G ⧸ N) ∈ Q ↔ a⁻¹ * b ∈ H ⊔ N := by
    intro a b
    rw [← hK, Subgroup.mem_comap, map_mul, map_inv]
    rfl
  let p : G ⧸ N → G ⧸ (H ⊔ N : Subgroup G) :=
    Quotient.lift (fun a : G => (a : G ⧸ (H ⊔ N : Subgroup G))) (fun a b hab =>
      QuotientGroup.eq.mpr (le_sup_right (a := H) (QuotientGroup.leftRel_apply.mp hab)))
  let f : (G ⧸ N) ⧸ Q → G ⧸ (H ⊔ N : Subgroup G) :=
    Quotient.lift p (fun x y hxy => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      exact QuotientGroup.eq.mpr ((hkey a b).mp (QuotientGroup.leftRel_apply.mp hxy)))
  let g' : G ⧸ (H ⊔ N : Subgroup G) → (G ⧸ N) ⧸ Q :=
    Quotient.lift (fun a : G => (((a : G ⧸ N)) : (G ⧸ N) ⧸ Q)) (fun a b hab =>
      QuotientGroup.eq.mpr ((hkey a b).mpr (QuotientGroup.leftRel_apply.mp hab)))
  let e : ((G ⧸ N) ⧸ Q) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)) :=
    { toFun := f
      invFun := g'
      left_inv := fun x => by
        induction x using QuotientGroup.induction_on with
        | H y =>
          induction y using QuotientGroup.induction_on with
          | H a => rfl
      right_inv := fun x => by
        induction x using QuotientGroup.induction_on with
        | H a => rfl
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk Q).continuous_iff.mpr
          ((QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr QuotientGroup.continuous_mk)
      continuous_invFun :=
        (QuotientGroup.isQuotientMap_mk (H ⊔ N : Subgroup G)).continuous_iff.mpr
          (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk) }
  have hequiv : ∀ (g : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N g • x) = g • e x := by
    intro g x
    induction x using QuotientGroup.induction_on with
    | H y =>
      induction y using QuotientGroup.induction_on with
      | H a => rfl
  refine ⟨e, fun g => rfl, hequiv, ?_⟩
  intro μ hμ
  let _ : MeasurableSpace ((G ⧸ N) ⧸ Q) := borel _
  let _ : MeasurableSpace (G ⧸ (H ⊔ N : Subgroup G)) := borel _
  have : BorelSpace ((G ⧸ N) ⧸ Q) := ⟨rfl⟩
  have : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  have hmeas : Measurable e := e.continuous.measurable
  refine ⟨μ.map e, ⟨fun c s hs => ?_⟩, ⟨hmeas, rfl⟩, ?_⟩
  · rw [Measure.map_apply hmeas ((continuous_const_smul c).measurable hs),
      Measure.map_apply hmeas hs]
    have hpre : e ⁻¹' ((fun x => c • x) ⁻¹' s) =
        (fun x => QuotientGroup.mk' N c • x) ⁻¹' (e ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, hequiv]
    rw [hpre]
    exact hμ.measure_preimage_smul (QuotientGroup.mk' N c) (hmeas hs)
  · rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
