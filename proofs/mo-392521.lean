import OMAStatements.S_mo_392521
import Mathlib

open MeasureTheory

theorem OMA.homeo_of_quot {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (p : X → Y) (q : X → Z) (hp : Topology.IsQuotientMap p)
    (hq : Topology.IsQuotientMap q) (h : ∀ a b, p a = p b ↔ q a = q b) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (p x) = q x := by
  have hf : ∀ x, q (Function.surjInv hp.surjective (p x)) = q x := fun x =>
    (h _ _).1 (Function.surjInv_eq hp.surjective (p x))
  have hg : ∀ x, p (Function.surjInv hq.surjective (q x)) = p x := fun x =>
    (h _ _).2 (Function.surjInv_eq hq.surjective (q x))
  refine ⟨{ toFun := fun y => q (Function.surjInv hp.surjective y)
            invFun := fun z => p (Function.surjInv hq.surjective z)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, hf⟩
  · intro y
    obtain ⟨x, rfl⟩ := hp.surjective y
    show p (Function.surjInv hq.surjective (q (Function.surjInv hp.surjective (p x)))) = p x
    exact (hg _).trans (Function.surjInv_eq hp.surjective _)
  · intro z
    obtain ⟨x, rfl⟩ := hq.surjective z
    show q (Function.surjInv hp.surjective (p (Function.surjInv hq.surjective (q x)))) = q x
    exact (hf _).trans (Function.surjInv_eq hq.surjective _)
  · rw [hp.continuous_iff]
    have : (fun y => q (Function.surjInv hp.surjective y)) ∘ p = q := funext hf
    rw [this]
    exact hq.continuous
  · rw [hq.continuous_iff]
    have : (fun z => p (Function.surjInv hq.surjective z)) ∘ q = p := funext hg
    rw [this]
    exact hp.continuous

theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _ Q
  have hp : Topology.IsQuotientMap
      (fun g : G => (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N) : (G ⧸ N) ⧸ Q)) :=
    (QuotientGroup.isQuotientMap_mk Q).comp (QuotientGroup.isQuotientMap_mk N)
  have hq : Topology.IsQuotientMap (QuotientGroup.mk : G → G ⧸ (H ⊔ N : Subgroup G)) :=
    QuotientGroup.isQuotientMap_mk _
  have key : ∀ a b : G,
      (QuotientGroup.mk (QuotientGroup.mk a : G ⧸ N) : (G ⧸ N) ⧸ Q)
        = QuotientGroup.mk (QuotientGroup.mk b : G ⧸ N) ↔
      (QuotientGroup.mk a : G ⧸ (H ⊔ N : Subgroup G)) = QuotientGroup.mk b := by
    intro a b
    rw [QuotientGroup.eq, QuotientGroup.eq]
    have h1 : Q.comap (QuotientGroup.mk' N) = H ⊔ N := by
      show (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H ⊔ N
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    rw [← h1, Subgroup.mem_comap]
    rfl
  obtain ⟨e, he⟩ := OMA.homeo_of_quot _ _ hp hq key
  have hequiv : ∀ (g : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N g • x) = g • e x := by
    intro g x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective y
    have h2 : (QuotientGroup.mk' N g •
        (QuotientGroup.mk (QuotientGroup.mk g' : G ⧸ N) : (G ⧸ N) ⧸ Q))
        = QuotientGroup.mk (QuotientGroup.mk (g * g') : G ⧸ N) := rfl
    rw [h2, he, he]
    rfl
  refine ⟨e, he, hequiv, ?_⟩
  letI m1 : MeasurableSpace ((G ⧸ N) ⧸ Q) := borel _
  letI m2 : MeasurableSpace (G ⧸ (H ⊔ N : Subgroup G)) := borel _
  haveI : BorelSpace ((G ⧸ N) ⧸ Q) := ⟨rfl⟩
  haveI : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  intro μ hμ
  have hm : ∀ s : Set (G ⧸ (H ⊔ N : Subgroup G)), μ.map e s = μ (e ⁻¹' s) :=
    fun s => e.toMeasurableEquiv.map_apply s
  refine ⟨μ.map e, ⟨fun g s hs => ?_⟩, ⟨e.measurable, rfl⟩, ?_⟩
  · rw [hm, hm]
    have h3 : e ⁻¹' ((fun x => g • x) ⁻¹' s)
        = (fun x => QuotientGroup.mk' N g • x) ⁻¹' (e ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, hequiv]
    rw [h3]
    exact hμ.measure_preimage_smul (QuotientGroup.mk' N g) (e.measurable hs)
  · rw [hm, Set.preimage_univ]
