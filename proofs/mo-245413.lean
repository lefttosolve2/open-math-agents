import OMAStatements.S_mo_245413

theorem OMA.solution : type_of% @OMA.S_mo_245413.main := by
  intro B D _ _ _ f g hsurj hker u
  obtain ⟨w, hfw, hgw⟩ := hsurj 1 (u : D)
  obtain ⟨w', hfw', hgw'⟩ := hsurj 1 ((u⁻¹ : Dˣ) : D)
  have hjac : 1 - w * w' ∈ (⊥ : Ideal B).jacobson := by
    apply hker
    · simp [map_sub, map_mul, hfw, hfw']
    · simp [map_sub, map_mul, hgw, hgw']
  have hu_ww' : IsUnit (w * w') := by
    rw [Ideal.mem_jacobson_bot] at hjac
    have h1 := hjac (-1)
    have h2 : (1 - w * w') * (-1) + 1 = w * w' := by ring
    rwa [h2] at h1
  have hu_w : IsUnit w := isUnit_of_mul_isUnit_left hu_ww'
  obtain ⟨v, hv⟩ := hu_w
  have hw_mem : w ∈ OMA.S_mo_245413.kernelLine f g u := by
    change g w = (u : D) * f w
    rw [hfw, hgw, mul_one]
  let wK : OMA.S_mo_245413.kernelLine f g u := ⟨w, hw_mem⟩
  have hfv_inv : f (v⁻¹ : Bˣ) = 1 := by
    have h1 : f ((v : B) * (v⁻¹ : Bˣ)) = f 1 := by rw [Units.mul_inv]
    rw [map_mul, map_one, hv, hfw, one_mul] at h1
    exact h1
  have hgv_inv : g (v⁻¹ : Bˣ) = ((u⁻¹ : Dˣ) : D) := by
    have h1 : g ((v : B) * (v⁻¹ : Bˣ)) = g 1 := by rw [Units.mul_inv]
    rw [map_mul, map_one, hv, hgw] at h1
    calc g (v⁻¹ : Bˣ) = ((u⁻¹ : Dˣ) : D) * ((u : D) * g (v⁻¹ : Bˣ)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : Dˣ) : D) * 1 := by rw [h1]
      _ = ((u⁻¹ : Dˣ) : D) := mul_one _
  let φ : (f.eqLocus g) →ₗ[f.eqLocus g] OMA.S_mo_245413.kernelLine f g u :=
    { toFun := fun a => a • wK
      map_add' := fun a b => add_smul a b wK
      map_smul' := fun r a => mul_smul r a wK }
  have hinj : Function.Injective φ := by
    intro a b hab
    have hval : ((a : B) * w) = ((b : B) * w) := congrArg Subtype.val hab
    rw [← hv] at hval
    have hval2 : (a : B) = (b : B) := Units.mul_left_inj v |>.mp hval
    exact Subtype.ext hval2
  have hsurj_φ : Function.Surjective φ := by
    intro b
    have hb : g (b : B) = (u : D) * f (b : B) := b.property
    have hmem : (b : B) * (v⁻¹ : Bˣ) ∈ f.eqLocus g := by
      change f ((b : B) * (v⁻¹ : Bˣ)) = g ((b : B) * (v⁻¹ : Bˣ))
      rw [map_mul, map_mul, hfv_inv, hgv_inv, mul_one, hb, mul_comm (u : D), mul_assoc,
        Units.mul_inv, mul_one]
    refine ⟨⟨(b : B) * (v⁻¹ : Bˣ), hmem⟩, ?_⟩
    apply Subtype.ext
    change ((b : B) * (v⁻¹ : Bˣ)) * w = (b : B)
    rw [← hv, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj_φ⟩, ?_, ?_, ?_⟩
  · change IsUnit ((1 : f.eqLocus g) • wK : B)
    rw [one_smul]; exact ⟨v, hv⟩
  · change f ((1 : f.eqLocus g) • wK : B) = 1
    simpa [wK] using hfw
  · change g ((1 : f.eqLocus g) • wK : B) = (u : D)
    simpa [wK] using hgw
