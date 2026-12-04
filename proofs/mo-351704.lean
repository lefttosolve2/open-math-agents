import OMAStatements.S_mo_351704

namespace OMA.S_mo_351704

open QuotientGroup

noncomputable def quotientAction (G : Type) [Group G] : MulAut G →* MulAut (G ⧸ frattini G) where
  toFun α := QuotientGroup.congr (frattini G) (frattini G) α
    (Subgroup.characteristic_iff_map_eq.mp (frattini_characteristic (G := G)) α)
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine QuotientGroup.induction_on x ?_
    intro y
    rfl
  map_mul' α β := by
    apply MulEquiv.ext
    intro x
    refine QuotientGroup.induction_on x ?_
    intro y
    rfl

private theorem difference_mem {G : Type} [Group G] {a b : G}
    (h : mk' (frattini G) a = mk' (frattini G) b) : a * b⁻¹ ∈ frattini G := by
  apply (QuotientGroup.eq_one_iff _).mp
  change mk' (frattini G) (a * b⁻¹) = 1
  rw [map_mul, map_inv, h, mul_inv_cancel]

abbrev Lifts (G : Type) [Group G] :=
  {f : G → G // ∀ x, mk' (frattini G) (f x) = mk' (frattini G) x}

private theorem lifts_generate {G : Type} [Group G] [Finite G] (f : Lifts G) :
    Subgroup.closure (Set.range f.val) = ⊤ := by
  apply frattini_nongenerating
  apply eq_top_iff.mpr
  intro x _
  have hf : f.val x ∈ Subgroup.closure (Set.range f.val) :=
    Subgroup.subset_closure ⟨x, rfl⟩
  have hd : x * (f.val x)⁻¹ ∈ frattini G := difference_mem (f.property x).symm
  have hd' : x * (f.val x)⁻¹ ∈ Subgroup.closure (Set.range f.val) ⊔ frattini G :=
    (show frattini G ≤ Subgroup.closure (Set.range f.val) ⊔ frattini G from le_sup_right) hd
  have hf' : f.val x ∈ Subgroup.closure (Set.range f.val) ⊔ frattini G :=
    (show Subgroup.closure (Set.range f.val) ≤ _ from le_sup_left) hf
  have hm := mul_mem hd' hf'
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm

private noncomputable def liftsEquiv {G : Type} [Group G] :
    Lifts G ≃ (G → frattini G) where
  toFun f x := ⟨f.val x * x⁻¹, difference_mem (f.property x)⟩
  invFun a := ⟨fun x => (a x : G) * x, fun x => by
    rw [map_mul, show mk' (frattini G) (a x : G) = 1 from
      (QuotientGroup.eq_one_iff _).mpr (a x).property, one_mul]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change f.val x * x⁻¹ * x = f.val x
    simp [mul_assoc]
  right_inv a := by
    funext x
    apply Subtype.ext
    change (a x : G) * x * x⁻¹ = (a x : G)
    simp [mul_assoc]

theorem action_kernel_is_pgroup {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [Finite G] (hp : IsPGroup p G) : IsPGroup p (quotientAction G).ker := by
  classical
  let ρ := quotientAction G
  have hpres (a : ρ.ker) (x : G) :
      mk' (frattini G) (a.val x) = mk' (frattini G) x := by
    change ρ a.val (mk' (frattini G) x) = _
    rw [show ρ a.val = 1 from a.property]
    rfl
  let _ : MulAction ρ.ker (Lifts G) :=
    { smul := fun a f => ⟨fun x => a.val (f.val x), fun x =>
        (hpres a (f.val x)).trans (f.property x)⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hfree (f : Lifts G) : MulAction.stabilizer ρ.ker f = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro a ha
    have ha' : a • f = f := ha
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    change a.val x = x
    have hfix : Subgroup.closure (Set.range f.val) ≤
        a.val.toMonoidHom.eqLocus (MonoidHom.id G) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      change a.val (f.val i) = f.val i
      exact congrArg (fun u : Lifts G => u.val i) ha'
    exact hfix (by rw [lifts_generate]; exact Subgroup.mem_top x)
  let e := MulAction.selfEquivOrbitsQuotientProd hfree
  have hDvd : Nat.card ρ.ker ∣ Nat.card (Lifts G) := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.mul_comm]
    exact dvd_mul_right _ _
  let _ := Fintype.ofFinite G
  have hcard : Nat.card (Lifts G) = (Nat.card (frattini G)) ^ Nat.card G := by
    rw [Nat.card_congr liftsEquiv]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun]
  obtain ⟨k, hk⟩ := (hp.to_subgroup (frattini G)).exists_card_eq
  rw [hcard, hk, ← pow_mul] at hDvd
  exact IsPGroup.of_card_dvd_pow hDvd

end OMA.S_mo_351704

open OMA.S_mo_351704

theorem OMA.solution : type_of% @OMA.S_mo_351704.main := by
  intro p hp G _ _ hG
  have : Fact p.Prime := ⟨hp⟩
  let ρ := quotientAction G
  have hk : IsPGroup p ρ.ker := action_kernel_is_pgroup hG
  refine ⟨ρ, fun _ _ => rfl, hk, ?_⟩
  constructor
  · intro h
    exact Group.isSolvable_of_surjective ρ.rangeRestrict_surjective
  · intro h
    have : Group.IsNilpotent ρ.ker := hk.isNilpotent
    apply Group.isSolvable_of_ker_le_range ρ.ker.subtype ρ.rangeRestrict
    rw [MonoidHom.ker_rangeRestrict, Subgroup.range_subtype]
