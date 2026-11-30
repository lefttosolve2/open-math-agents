import OMAStatements.S_mo_323458

theorem OMA.solution : type_of% @OMA.S_mo_323458.main := by
  intro G H _ _ _ _ q Z _ hker _ hq ho hC hleft hinv hleft'
  letI : ContinuousInv G := ⟨hinv⟩
  let C : Subgroup G :=
    { carrier := connectedComponent 1
      one_mem' := mem_connectedComponent
      mul_mem' := by
        intro a b ha hb
        change a * b ∈ connectedComponent 1
        rw [connectedComponent_eq ha]
        simpa only [mul_one] using
          (hleft a).image_connectedComponent_subset (1 : G) ⟨b, hb, rfl⟩
      inv_mem' := inv_mem_connectedComponent_one }
  let D := C.map q
  have hd : IsOpen (D : Set H) := ho _ hC
  have hdc : IsClopen (D : Set H) := by
    refine ⟨?_, hd⟩
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hn : (fun y : H => x⁻¹ * y) ⁻¹' (D : Set H) ∈ nhds x :=
      ((hleft' x⁻¹).isOpen_preimage _ hd).mem_nhds (by simp)
    refine Filter.mem_of_superset hn fun y hy hDy => hx ?_
    change x⁻¹ * y ∈ D at hy
    simpa [mul_assoc] using (D.mul_mem hDy (D.inv_mem hy) : y * (x⁻¹ * y)⁻¹ ∈ D)
  have hEq : (D : Set H) = connectedComponent 1 :=
    le_antisymm (by
      change q '' connectedComponent (1 : G) ⊆ connectedComponent (1 : H)
      simpa only [map_one] using hq.image_connectedComponent_subset (1 : G))
      (isPreconnected_connectedComponent.subset_isClopen hdc
        ⟨1, mem_connectedComponent, D.one_mem⟩)
  intro g
  rw [← hEq]
  constructor
  · rintro ⟨c, hc, hcg⟩
    refine ⟨c, hc, c⁻¹ * g, ?_, by simp⟩
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hcg, inv_mul_cancel]
  · rintro ⟨c, hc, z, hz, rfl⟩
    have hz' : q z = 1 := by simpa [← hker] using hz
    exact ⟨c, hc, by simp [hz']⟩
