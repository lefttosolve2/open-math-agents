import OMAStatements.S_mo_297390
import Mathlib

namespace OMA.W280_297390

open OMA.S_mo_297390 HahnSeries

abbrev LS : Type := LaurentSeries ℚ

theorem coeff_order_ne {z : LS} (hz : z ≠ 0) : z.coeff z.order ≠ 0 := by
  rw [order_of_ne hz]
  exact (mem_support _ _).1 (z.isWF_support.min_mem _)

theorem order_nonneg_of {z : LS} (hneg : ∀ b : ℤ, b < 0 → z.coeff b = 0) : 0 ≤ z.order := by
  by_cases hz : z = 0
  · simp [hz]
  by_contra h
  exact coeff_order_ne hz (hneg _ (lt_of_not_ge h))

theorem coe_coeff_neg (f : PowerSeries ℚ) (b : ℤ) (hb : b < 0) :
    (ofPowerSeries ℤ ℚ f).coeff b = 0 := by
  have := PowerSeries.coeff_coe (R := ℚ) f b
  rw [if_pos hb] at this
  exact this

/-- the valuation ring -/
noncomputable abbrev VR : Subring LS := (ofPowerSeries ℤ ℚ).range

theorem mem_VR (x : LS) : x ∈ VR ↔ x = 0 ∨ ∃ hx : x ≠ 0, 0 ≤ (Units.mk0 x hx : LSˣ).val.order := by
  constructor
  · rintro ⟨f, rfl⟩
    by_cases h0 : ofPowerSeries ℤ ℚ f = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, order_nonneg_of (coe_coeff_neg f)⟩
  · rintro (h | ⟨hx, h⟩)
    · rw [h]; exact Subring.zero_mem _
    · simp only [Units.val_mk0] at h
      refine ⟨PowerSeries.X ^ x.order.toNat * x.powerSeriesPart, ?_⟩
      rw [map_mul, ofPowerSeries_X_pow, Int.toNat_of_nonneg h]
      exact LaurentSeries.single_order_mul_powerSeriesPart x

noncomputable def E : PowerSeries ℚ ≃+* VR :=
  RingEquiv.ofBijective (ofPowerSeries ℤ ℚ).rangeRestrict
    ⟨fun a b h => ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

noncomputable def res : VR →+* ℚ := PowerSeries.constantCoeff.comp E.symm.toRingHom

theorem res_apply (x : VR) : res x = x.1.coeff 0 := by
  obtain ⟨f, rfl⟩ := E.surjective x
  simp only [res, RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    Function.comp_apply, RingEquiv.symm_apply_apply]
  have h1 : (E f).1 = ofPowerSeries ℤ ℚ f := rfl
  rw [h1, PowerSeries.coeff_coe, if_neg (lt_irrefl 0)]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coeff_zero_iff {z : LS} (hz : 0 ≤ z.order) :
    z.coeff 0 = 0 ↔ z = 0 ∨ ∃ hx : z ≠ 0, 0 < (Units.mk0 z hx : LSˣ).val.order := by
  simp only [Units.val_mk0]
  constructor
  · intro h
    by_cases h0 : z = 0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, lt_of_le_of_ne hz ?_⟩
      intro he
      exact coeff_order_ne h0 (he ▸ h)
  · rintro (h | ⟨hx, h⟩)
    · simp [h]
    · exact coeff_eq_zero_of_lt_order h

noncomputable def D : DVData LS ℚ where
  v x := (x : LS).order
  v_one := by simp
  v_mul a b := by
    simp only [Units.val_mul]
    apply order_mul_of_ne_zero
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr a.ne_zero) (leadingCoeff_ne_zero.mpr b.ne_zero)
  v_surj n := ⟨Units.mk0 (single n (1 : ℚ)) (single_ne_zero one_ne_zero), by
    simp⟩
  v_add a b h := by
    simp only [Units.val_mk0]
    exact min_order_le_order_add h
  valRing := VR
  mem_valRing := mem_VR
  res := res
  res_surj q := ⟨E (PowerSeries.C q), by simp [res]⟩
  res_eq_zero x := by
    rw [res_apply]
    have hx : 0 ≤ x.1.order := by
      rcases (mem_VR x.1).1 x.2 with h | ⟨h1, h2⟩
      · rw [h]; simp
      · simpa using h2
    exact coeff_zero_iff hx

/-- doubling on the exponents -/
def dbl : ℤ →+ ℤ where
  toFun n := 2 * n
  map_zero' := by simp
  map_add' a b := by ring

theorem dbl_inj : Function.Injective dbl := fun a b h => by
  simp only [dbl, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h; omega

theorem dbl_le (g g' : ℤ) : dbl g ≤ dbl g' ↔ g ≤ g' := by
  simp only [dbl, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; omega

noncomputable def phi : LS →+* LS := embDomainRingHom dbl dbl_inj dbl_le

theorem phi_coeff_neg (x : LS) (hx : 0 ≤ x.order) (b : ℤ) (hb : b < 0) :
    (phi x).coeff b = 0 := by
  simp only [phi, embDomainRingHom_apply]
  by_cases hr : b ∈ Set.range (⟨⟨dbl, dbl_inj⟩, dbl_le _ _⟩ : ℤ ↪o ℤ)
  · obtain ⟨m, rfl⟩ := hr
    rw [embDomain_coeff]
    apply coeff_eq_zero_of_lt_order
    have : (2 * m : ℤ) < 0 := hb
    omega
  · exact embDomain_of_notMem_range hr

theorem phi_coeff_zero (x : LS) : (phi x).coeff 0 = x.coeff 0 := by
  simp only [phi, embDomainRingHom_apply]
  have : (0 : ℤ) = (⟨⟨dbl, dbl_inj⟩, dbl_le _ _⟩ : ℤ ↪o ℤ) 0 := by
    show (0 : ℤ) = 2 * 0
    simp
  conv_lhs => rw [this]
  exact embDomain_coeff

theorem phi_mem (x : LS) (hx : x ∈ VR) : phi x ∈ VR := by
  have h0 : 0 ≤ x.order := by
    rcases (mem_VR x).1 hx with h | ⟨h1, h2⟩
    · rw [h]; simp
    · simpa using h2
  rw [mem_VR]
  by_cases hp : phi x = 0
  · exact Or.inl hp
  · exact Or.inr ⟨hp, by simpa using order_nonneg_of (phi_coeff_neg x h0)⟩

noncomputable def Phi : DVHom D D where
  toRingHom := phi
  maps_valRing := phi_mem
  resRingHom := RingHom.id ℚ
  res_comm x := by
    exact (res_apply x).trans ((phi_coeff_zero x.1).symm.trans
      (res_apply (⟨phi x.1, phi_mem _ x.2⟩ : VR)).symm)

theorem rel_le {n : ℕ} {F : Type} [Field F] {A : Type} [AddCommGroup A]
    (f : FreeAbelianGroup (Fin n → Fˣ) →+ A)
    (h1 : ∀ (x : Fin n → Fˣ) (i : Fin n) (a b : Fˣ),
      f (FreeAbelianGroup.of (Function.update x i (a * b))) =
        f (FreeAbelianGroup.of (Function.update x i a)) +
          f (FreeAbelianGroup.of (Function.update x i b)))
    (h2 : ∀ (x : Fin n → Fˣ) (i j : Fin n), i ≠ j → (x i : F) + (x j : F) = 1 →
      f (FreeAbelianGroup.of x) = 0) :
    MilnorRel n F ≤ f.ker := by
  show AddSubgroup.closure _ ≤ _
  rw [AddSubgroup.closure_le]
  rintro g (⟨x, i, a, b, rfl⟩ | ⟨x, i, j, hij, hs, rfl⟩)
  · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub]
    rw [h1]; abel
  · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker]
    exact h2 x i j hij hs

theorem sym_mul {n : ℕ} {F : Type} [Field F] (y : Fin n → Fˣ) (i : Fin n) (a b : Fˣ) :
    (milnorSymbol (Function.update y i (a * b)) : MilnorK n F) =
      milnorSymbol (Function.update y i a) + milnorSymbol (Function.update y i b) := by
  have hmem : FreeAbelianGroup.of (Function.update y i (a * b))
      - FreeAbelianGroup.of (Function.update y i a)
      - FreeAbelianGroup.of (Function.update y i b) ∈ MilnorRel n F :=
    AddSubgroup.subset_closure (Or.inl ⟨y, i, a, b, rfl⟩)
  have h0 := (QuotientAddGroup.eq_zero_iff _).mpr hmem
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h0
  exact h0

theorem sym_st {n : ℕ} {F : Type} [Field F] (y : Fin n → Fˣ) (i j : Fin n) (hij : i ≠ j)
    (hs : (y i : F) + (y j : F) = 1) : (milnorSymbol y : MilnorK n F) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr ⟨y, i, j, hij, hs, rfl⟩))

/-- the induced map on Milnor K-groups -/
noncomputable def mapK (n : ℕ) {F₁ F₂ : Type} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) :
    MilnorK n F₁ →+ MilnorK n F₂ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift
    (fun x : Fin n → F₁ˣ => milnorSymbol (fun i => Units.map φ.toMonoidHom (x i)))) (by
    apply rel_le
    · intro x i a b
      rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of]
      have hc : ∀ c : F₁ˣ, (fun i' => Units.map φ.toMonoidHom (Function.update x i c i'))
          = Function.update (fun i' => Units.map φ.toMonoidHom (x i')) i
              (Units.map φ.toMonoidHom c) := by
        intro c
        funext i'
        by_cases h : i' = i
        · subst h; simp
        · simp [Function.update_of_ne h]
      rw [hc, hc, hc, map_mul]
      exact sym_mul _ _ _ _
    · intro x i j hij hs
      rw [FreeAbelianGroup.lift_apply_of]
      refine sym_st _ i j hij ?_
      simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rw [← map_add, hs, map_one])

theorem mapK_isMilnorMap (n : ℕ) {F₁ F₂ : Type} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) :
    IsMilnorMap φ (mapK n φ) := by
  intro x
  simp only [mapK, milnorSymbol, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]

/-- the generator of `K_0` -/
def s0 (k : Type) [Field k] : MilnorK 0 k := milnorSymbol Fin.elim0

theorem sym0_eq {k : Type} [Field k] (f : Fin 0 → kˣ) : milnorSymbol f = s0 k := by
  have : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
  rw [this]; rfl

/-- the boundary in degree one: the valuation -/
noncomputable def bd0 {F k : Type} [Field F] [Field k] (D : DVData F k) :
    MilnorK 1 F →+ MilnorK 0 k :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift
    (fun x : Fin 1 → Fˣ => D.v (x 0) • s0 k)) (by
    apply rel_le
    · intro x i a b
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [FreeAbelianGroup.lift_apply_of, Function.update_self, D.v_mul]
      exact add_smul (D.v a) (D.v b) (s0 k)
    · intro x i j hij
      exact absurd (Subsingleton.elim i j) hij)

theorem bd0_isBoundary {F k : Type} [Field F] [Field k] (D : DVData F k) :
    IsMilnorBoundary 0 D (bd0 D) := by
  constructor
  · intro π hπ u _
    rw [sym0_eq]
    simp only [bd0, milnorSymbol, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
    rw [Fin.cons_zero, hπ, one_smul]
  · intro u hu
    simp only [bd0, milnorSymbol, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
    rw [hu 0]
    simp

/-- the augmentation of `K_0` -/
noncomputable def aug (k : Type) [Field k] : MilnorK 0 k →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun _ : Fin 0 → kˣ => (1 : ℤ))) (by
    apply rel_le
    · intro x i; exact Fin.elim0 i
    · intro x i; exact Fin.elim0 i)

theorem aug_s0 (k : Type) [Field k] : aug k (s0 k) = 1 := by
  simp only [aug, s0, milnorSymbol, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]

end OMA.W280_297390

open OMA.W280_297390 OMA.S_mo_297390 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297390.main) := by
  intro h
  have key := h 0 LS ℚ D LS ℚ D Phi (mapK 1 phi) (mapK 0 (RingHom.id ℚ)) (bd0 D) (bd0 D)
    (mapK_isMilnorMap 1 phi) (mapK_isMilnorMap 0 (RingHom.id ℚ)) (bd0_isBoundary D)
    (bd0_isBoundary D)
  let π : LSˣ := Units.mk0 (HahnSeries.single 1 (1 : ℚ)) (HahnSeries.single_ne_zero one_ne_zero)
  have e := congrArg (fun f => aug ℚ (f (milnorSymbol (fun _ : Fin 1 => π)))) key
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at e
  rw [mapK_isMilnorMap 1 phi] at e
  have l1 : bd0 D (milnorSymbol (fun _ : Fin 1 => π)) = (1 : ℤ) • s0 ℚ := by
    simp only [bd0, milnorSymbol, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
    congr 1
    show (HahnSeries.single 1 (1 : ℚ)).order = 1
    simp
  have l2 : bd0 D (milnorSymbol (fun _ : Fin 1 => Units.map phi.toMonoidHom π))
      = (2 : ℤ) • s0 ℚ := by
    simp only [bd0, milnorSymbol, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
    congr 1
    show (phi (HahnSeries.single 1 (1 : ℚ))).order = 2
    simp only [phi, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
    rw [HahnSeries.order_single one_ne_zero]
    rfl
  have l3 : (mapK 0 (RingHom.id ℚ)) (s0 ℚ) = s0 ℚ := by
    rw [s0, mapK_isMilnorMap 0 (RingHom.id ℚ)]
    exact sym0_eq _
  rw [l1, l2, one_smul, l3, map_zsmul, aug_s0] at e
  norm_num at e
