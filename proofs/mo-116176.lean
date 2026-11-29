import OMAStatements.S_mo_116176

open scoped commutatorElement
lemma comm_central_aux {G : Type*} [Group G] (a1 a2 b1 b2 : G) (ha : ∀ g : G, g * a2 = a2 * g)
    (hb : ∀ g : G, g * b2 = b2 * g) : ⁅a1 * a2, b1 * b2⁆ = ⁅a1, b1⁆ := by
  have ha' : ∀ g : G, a2 * g = g * a2 := fun g => (ha g).symm
  have hb' : ∀ g : G, b2 * g = g * b2 := fun g => (hb g).symm
  simp only [commutatorElement_def, mul_inv_rev]
  calc a1 * a2 * (b1 * b2) * (a2⁻¹ * a1⁻¹) * (b2⁻¹ * b1⁻¹)
      = a1 * (a2 * b1) * b2 * (a2⁻¹ * a1⁻¹) * (b2⁻¹ * b1⁻¹) := by simp only [mul_assoc]
    _ = a1 * (b1 * a2) * b2 * (a2⁻¹ * a1⁻¹) * (b2⁻¹ * b1⁻¹) := by rw [ha' b1]
    _ = a1 * b1 * (a2 * b2) * (a2⁻¹ * a1⁻¹) * (b2⁻¹ * b1⁻¹) := by simp only [mul_assoc]
    _ = a1 * b1 * (b2 * a2) * (a2⁻¹ * a1⁻¹) * (b2⁻¹ * b1⁻¹) := by rw [ha' b2]
    _ = a1 * b1 * b2 * (a2 * a2⁻¹) * a1⁻¹ * (b2⁻¹ * b1⁻¹) := by
        simp only [mul_assoc]
    _ = a1 * b1 * b2 * a1⁻¹ * (b2⁻¹ * b1⁻¹) := by simp
    _ = a1 * b1 * (b2 * a1⁻¹) * (b2⁻¹ * b1⁻¹) := by simp only [mul_assoc]
    _ = a1 * b1 * (a1⁻¹ * b2) * (b2⁻¹ * b1⁻¹) := by rw [hb' a1⁻¹]
    _ = a1 * b1 * a1⁻¹ * (b2 * b2⁻¹) * b1⁻¹ := by simp only [mul_assoc]
    _ = a1 * b1 * a1⁻¹ * b1⁻¹ := by simp

open Subgroup in
lemma key_aux (G : Type*) [Group G] [Group.IsNilpotent G] :
    ∀ H : Subgroup G, H ⊔ commutator G = ⊤ → H = ⊤ := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => ∀ H : Subgroup G, H ⊔ commutator G = ⊤ → H = ⊤) G ?_ ?_
  · intro G _ _ H _
    exact Subsingleton.elim _ _
  · intro G _ _ ih H hH
    have hf : Function.Surjective (QuotientGroup.mk' (center G)) := QuotientGroup.mk'_surjective _
    have h1 : (H.map (QuotientGroup.mk' (center G))) ⊔ commutator (G ⧸ center G) = ⊤ := by
      have := congrArg (Subgroup.map (QuotientGroup.mk' (center G))) hH
      rw [commutator_def, Subgroup.map_sup, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ hf] at this
      rw [commutator_def]
      exact this
    have h2 := ih _ h1
    have h3 : H ⊔ center G = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hg0 : QuotientGroup.mk' (center G) g ∈ H.map (QuotientGroup.mk' (center G)) := by
        rw [h2]; trivial
      obtain ⟨h, hh, hg⟩ := hg0
      have hc : h⁻¹ * g ∈ center G := by
        rw [← QuotientGroup.eq]; exact hg
      have : g = h * (h⁻¹ * g) := by group
      rw [this]
      exact mul_mem_sup hh hc
    have h4 : commutator G ≤ H := by
      rw [commutator_def, commutator_le]
      intro a _ b _
      have ha : a ∈ H ⊔ center G := h3 ▸ mem_top a
      have hb : b ∈ H ⊔ center G := h3 ▸ mem_top b
      rw [mem_sup_of_normal_right] at ha hb
      obtain ⟨a1, ha1, a2, ha2, rfl⟩ := ha
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := hb
      rw [comm_central_aux a1 a2 b1 b2 (Subgroup.mem_center_iff.mp ha2)
        (Subgroup.mem_center_iff.mp hb2)]
      exact Subgroup.commutator_le_self H (Subgroup.commutator_mem_commutator ha1 hb1)
    rw [← sup_eq_left.mpr h4]; exact hH

open Subgroup in
theorem OMA.solution : type_of% @OMA.S_mo_116176.main := by
  intro G _ hnil
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := hp ⊤ inferInstance
    have hnorm : (zpowers x ⊔ commutator G).Normal :=
      Subgroup.Normal.of_commutator_le (G := G) le_sup_right
    have hle : normalClosure {x} ≤ zpowers x ⊔ commutator G :=
      normalClosure_le_normal (by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact mem_sup_left (mem_zpowers y))
    have htop : zpowers x ⊔ commutator G = ⊤ := by
      rw [eq_top_iff, hx]; exact hle
    have := key_aux G _ htop
    exact ⟨⟨x, fun g => by
      have : g ∈ zpowers x := this ▸ mem_top g
      exact mem_zpowers_iff.mp this⟩⟩
  · intro hc N hN
    have hcN : IsCyclic N := Subgroup.isCyclic N
    obtain ⟨y, hy⟩ := hcN.exists_generator
    refine ⟨(y : G), le_antisymm ?_ ?_⟩
    · intro n hn
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hy ⟨n, hn⟩)
      have : n = (y : G) ^ k := by
        have := congrArg Subtype.val hk
        simpa using this.symm
      rw [this]
      exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton (y : G))) k
    · exact normalClosure_le_normal (by
        intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact y.2)
