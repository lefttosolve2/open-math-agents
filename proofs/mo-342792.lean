import OMAStatements.S_mo_342792

open OMA.S_mo_342792 in
theorem OMA.mo342792_aux {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, ?_⟩
  intro Y _ u hu
  set y0 := u (QuotientGroup.mk 1) with hy0
  have hfix : ∀ h ∈ K.map f, h • y0 = y0 := by
    rintro _ ⟨k, hk, rfl⟩
    rw [hy0, ← hu k (QuotientGroup.mk 1)]
    congr 1
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.mpr (by rw [mul_one]; exact K.inv_mem hk)
  let v : H ⧸ K.map f → Y := Quotient.lift (s := QuotientGroup.leftRel (K.map f))
    (fun h => h • y0) (by
    intro a b hab
    have hab' : a⁻¹ * b ∈ K.map f := QuotientGroup.leftRel_apply.mp hab
    show a • y0 = b • y0
    have := hfix _ hab'
    rw [mul_smul] at this
    calc a • y0 = a • (a⁻¹ • b • y0) := by rw [this]
      _ = b • y0 := by rw [smul_inv_smul])
  have hv : ∀ h : H, v (QuotientGroup.mk h) = h • y0 := fun h => rfl
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    induction x using QuotientGroup.induction_on with
    | H b => rw [MulAction.Quotient.smul_mk, hv, hv, smul_eq_mul, mul_smul]
  · intro a
    rw [hv, hy0, ← hu a (QuotientGroup.mk 1), MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  · rintro w ⟨hw1, hw2⟩
    funext x
    induction x using QuotientGroup.induction_on with
    | H b =>
      have e : (QuotientGroup.mk b : H ⧸ K.map f) = b • (QuotientGroup.mk 1 : H ⧸ K.map f) := by
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      have h1 := hw2 1
      rw [map_one] at h1
      rw [hv, e, hw1, h1, ← hy0]

open OMA.S_mo_342792 in
theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => OMA.mo342792_aux f K, ?_⟩
  intro n k _ _
  have hmap : (OMA.S_mo_342792.period n).map (OMA.S_mo_342792.circleMap k) = OMA.S_mo_342792.period (k * n) := by
    unfold OMA.S_mo_342792.period OMA.S_mo_342792.circleMap
    rw [MonoidHom.map_zpowers, zpowersHom_apply, toAdd_ofAdd, ← ofAdd_zsmul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← hmap]
  exact OMA.mo342792_aux _ _
