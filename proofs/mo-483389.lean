import OMAStatements.S_mo_483389
import Mathlib
open Set MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_483389.main := by
  intro V _ _ _ A v hv hi P _ _ q hq hs hc
  let e := fun f : StrongDual ℝ V => fun n => f (v n)
  have he : Continuous e := continuous_pi fun n => hc _ (hv n)
  let m := ⨆ a : A, MeasurableSpace.comap (fun f : StrongDual ℝ V => f a.val) (borel ℝ)
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    intro s ho
    change IsOpen s at ho
    letI := borel P
    letI : BorelSpace P := ⟨rfl⟩
    letI : OpensMeasurableSpace P := ⟨le_rfl⟩
    have h1 := ((ho.preimage hq).measurableSet.analyticSet).image_of_continuous (he.comp hq)
    have h2 := ((ho.isClosed_compl.preimage hq).analyticSet).image_of_continuous (he.comp hq)
    have hd : Disjoint ((e ∘ q) '' (q ⁻¹' s)) ((e ∘ q) '' (q ⁻¹' sᶜ)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
      exact hy ((hi hyx).symm ▸ hx)
    obtain ⟨u, hu, hsu, htu⟩ := h1.measurablySeparable h2 hd
    letI := m
    have hem : Measurable e := measurable_pi_iff.mpr fun n => measurable_iff_comap_le.mpr (le_iSup (fun a : A => MeasurableSpace.comap (fun f : StrongDual ℝ V => f a.val) (borel ℝ)) ⟨v n,hv n⟩)
    have eq : s = e ⁻¹' u := by
      ext z
      obtain ⟨x,rfl⟩ := hs z
      constructor
      · intro hx
        exact hu ⟨x, hx, rfl⟩
      · intro hx
        by_contra hn
        exact (Set.disjoint_left.1 hsu ⟨x, hn, rfl⟩ hx)
    rw [eq]
    exact (MeasurableSet.preimage htu hem)
  · letI := borel (StrongDual ℝ V)
    letI : OpensMeasurableSpace (StrongDual ℝ V) := ⟨le_rfl⟩
    exact iSup_le fun a => measurable_iff_comap_le.mp (hc a a.property).measurable
