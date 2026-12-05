import OMAStatements.S_mo_390035

open MeasureTheory Topology

theorem OMA.solution : type_of% @OMA.S_mo_390035.main := by
  intro H K G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ν η _ _ _ _ i j e φ he hφm hφ
  have heM : Measurable e := e.continuous.measurable
  -- key coordinate identity
  have key : ∀ h0 k0, (fun g => e (h0, k0) * g) ∘ e
      = e ∘ Prod.map (fun h => h0 * φ k0 h) (fun k => k0 * k) := by
    intro h0 k0
    funext ⟨h, k⟩
    simp only [Function.comp, Prod.map, he, map_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc (j k0), hφ, mul_assoc]
  have hTm : ∀ h0 k0, Measurable (Prod.map (fun h => h0 * φ k0 h) (fun k : K => k0 * k)) :=
    fun h0 k0 => ((hφm k0).const_mul h0).prodMap (measurable_const_mul k0)
  have mapL : ∀ h0 k0, Measure.map (fun g => e (h0, k0) * g) (Measure.map e (ν.prod η))
      = Measure.map e (Measure.map (Prod.map (fun h => h0 * φ k0 h) (fun k : K => k0 * k))
          (ν.prod η)) := by
    intro h0 k0
    rw [Measure.map_map (measurable_const_mul _) heM, key, Measure.map_map heM (hTm h0 k0)]
  constructor
  · intro hH k0
    have h1 := (hH.toIsMulLeftInvariant).map_mul_left_eq_self (e (1, k0))
    rw [mapL] at h1
    have h2 : Measure.map (Prod.map (fun h => 1 * φ k0 h) (fun k : K => k0 * k)) (ν.prod η)
        = ν.prod η := by
      have := congrArg (Measure.map e.symm) h1
      rwa [Measure.map_map e.symm.continuous.measurable heM,
        Measure.map_map e.symm.continuous.measurable heM, e.symm_comp_self,
        Measure.map_id, Measure.map_id] at this
    -- choose B
    obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds (1 : K)
    set B := interior C
    have hBo : IsOpen B := isOpen_interior
    have hBne : B.Nonempty := ⟨1, mem_interior_iff_mem_nhds.2 hCn⟩
    have hB0 : η B ≠ 0 := hBo.measure_ne_zero η hBne
    have hBt : η B ≠ ⊤ := (measure_mono interior_subset).trans_lt (hC.measure_lt_top) |>.ne
    refine ⟨hφm k0, ?_⟩
    ext A hA
    rw [Measure.map_apply (hφm k0) hA]
    have h3 := congrArg (fun m => m (A ×ˢ B)) h2
    rw [Measure.map_apply (hTm 1 k0) (hA.prod hBo.measurableSet)] at h3
    have hpre : Prod.map (fun h => 1 * φ k0 h) (fun k : K => k0 * k) ⁻¹' (A ×ˢ B)
        = (φ k0 ⁻¹' A) ×ˢ ((fun k : K => k0 * k) ⁻¹' B) := by
      ext ⟨h, k⟩; simp
    rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_preimage_mul] at h3
    exact (ENNReal.mul_left_inj hB0 hBt).1 h3
  · intro hP
    have i1 : IsFiniteMeasureOnCompacts (Measure.map e (ν.prod η)) :=
      Measure.IsFiniteMeasureOnCompacts.map _ e
    have i2 : (Measure.map e (ν.prod η)).IsOpenPosMeasure :=
      e.continuous.isOpenPosMeasure_map e.surjective
    have i3 : (Measure.map e (ν.prod η)).IsMulLeftInvariant := by
      constructor
      intro g
      obtain ⟨⟨h0, k0⟩, rfl⟩ := e.surjective g
      rw [mapL, ← Measure.map_prod_map _ _ ((hφm k0).const_mul h0) (measurable_const_mul k0)]
      have hA : Measure.map (fun x => h0 * φ k0 x) ν = ν := by
        rw [show (fun x => h0 * φ k0 x) = (fun x => h0 * x) ∘ φ k0 from rfl,
          ← Measure.map_map (measurable_const_mul h0) (hφm k0), (hP k0).map_eq,
          map_mul_left_eq_self]
      rw [hA, map_mul_left_eq_self]
    exact { toIsFiniteMeasureOnCompacts := i1, toIsMulLeftInvariant := i3, toIsOpenPosMeasure := i2 }
