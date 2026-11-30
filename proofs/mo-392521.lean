import OMAStatements.S_mo_392521

open MeasureTheory Set Function Topology

theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _
  let Q := H.map (QuotientGroup.mk' N)
  let A := (G ⧸ N) ⧸ Q
  let B := G ⧸ (H ⊔ N : Subgroup G)
  let p : G → A := fun g => QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)
  let q : G → B := QuotientGroup.mk
  have hp : IsQuotientMap p :=
    (QuotientGroup.isQuotientMap_mk Q).comp (QuotientGroup.isQuotientMap_mk N)
  have hq : IsQuotientMap q := QuotientGroup.isQuotientMap_mk _
  have heq (x y : G) : p x = p y ↔ q x = q y := by
    change QuotientGroup.mk (QuotientGroup.mk' N x) =
      (QuotientGroup.mk (QuotientGroup.mk' N y) : A) ↔ QuotientGroup.mk x = (QuotientGroup.mk y : B)
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
    change x⁻¹ * y ∈ Q.comap (QuotientGroup.mk' N) ↔ x⁻¹ * y ∈ H ⊔ N
    rw [QuotientGroup.comap_map_mk', sup_comm]
  let f : A → B := q ∘ surjInv hp.surjective
  have hf (x : G) : f (p x) = q x :=
    (heq _ _).mp (rightInverse_surjInv hp.surjective (p x))
  have hfp : f ∘ p = q := funext hf
  have hfb : Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := hp.surjective a
      obtain ⟨y, rfl⟩ := hp.surjective b
      exact (heq x y).mpr (by simpa only [hf] using hab)
    · intro b
      obtain ⟨g, rfl⟩ := hq.surjective b
      exact ⟨p g, hf g⟩
  let e₀ := Equiv.ofBijective f hfb
  have h1 : Continuous e₀ := hp.continuous_iff.mpr (hfp ▸ hq.continuous)
  have h2 : Continuous e₀.symm := hq.continuous_iff.mpr (by
    have he : e₀.symm ∘ q = p := by
      funext g
      change e₀.symm (q g) = p g
      rw [← hf, show f (p g) = e₀ (p g) from rfl, e₀.symm_apply_apply]
    rw [he]
    exact hp.continuous)
  let e : A ≃ₜ B := ⟨e₀, h1, h2⟩
  have ha (g : G) (x : A) : e (QuotientGroup.mk' N g • x) = g • e x := by
    obtain ⟨t, rfl⟩ := hp.surjective x
    change f (p (g * t)) = g • f (p t)
    rw [hf, hf]
    rfl
  refine ⟨e, hf, ha, ?_⟩
  let : MeasurableSpace A := borel A
  let : MeasurableSpace B := borel B
  have : BorelSpace A := ⟨rfl⟩
  have : BorelSpace B := ⟨rfl⟩
  intro μ hμ
  let ν := Measure.map e μ
  refine ⟨ν, ⟨?_⟩, ⟨e.continuous.measurable, rfl⟩, Measure.map_apply e.continuous.measurable MeasurableSet.univ⟩
  intro g s hs
  have hg : Measurable ((g • ·) : B → B) := (continuous_const_smul g).measurable
  rw [show ν = Measure.map e μ from rfl, Measure.map_apply e.continuous.measurable (hg hs),
    Measure.map_apply e.continuous.measurable hs]
  have he : e ⁻¹' ((g • ·) ⁻¹' s) = (QuotientGroup.mk' N g • ·) ⁻¹' (e ⁻¹' s) := by
    ext x
    simp only [mem_preimage, ha]
  rw [he, SMulInvariantMeasure.measure_preimage_smul _ (e.continuous.measurable hs)]
