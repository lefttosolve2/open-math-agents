import OMAStatements.S_mo_356603
import Mathlib

section

universe u

private structure PseudoCircle356 : Type u where
  val : Fin 4

private instance : TopologicalSpace (PseudoCircle356.{u}) where
  IsOpen s :=
    (⟨2⟩ ∈ s → ⟨0⟩ ∈ s ∧ ⟨1⟩ ∈ s) ∧
    (⟨3⟩ ∈ s → ⟨0⟩ ∈ s ∧ ⟨1⟩ ∈ s)
  isOpen_univ := by simp
  isOpen_inter s t hs ht := by
    refine ⟨fun h => ⟨⟨(hs.1 h.1).1, (ht.1 h.2).1⟩, ⟨(hs.1 h.1).2, (ht.1 h.2).2⟩⟩,
            fun h => ⟨⟨(hs.2 h.1).1, (ht.2 h.2).1⟩, ⟨(hs.2 h.1).2, (ht.2 h.2).2⟩⟩⟩
  isOpen_sUnion S hS := by
    constructor
    · rintro ⟨t, htS, h2⟩
      exact ⟨⟨t, htS, ((hS t htS).1 h2).1⟩, ⟨t, htS, ((hS t htS).1 h2).2⟩⟩
    · rintro ⟨t, htS, h3⟩
      exact ⟨⟨t, htS, ((hS t htS).2 h3).1⟩, ⟨t, htS, ((hS t htS).2 h3).2⟩⟩

private lemma pc356_connected : ConnectedSpace (PseudoCircle356.{u}) := by
  rw [connectedSpace_iff_clopen]
  have h0_univ : ∀ s : Set (PseudoCircle356.{u}), IsClopen s → ⟨0⟩ ∈ s → s = Set.univ := by
    intro s hs h0
    have ho : IsOpen s := hs.isOpen
    have hoc : IsOpen sᶜ := hs.isClosed.isOpen_compl
    have h2 : ⟨2⟩ ∈ s := by by_contra h; exact (hoc.1 h).1 h0
    have h3 : ⟨3⟩ ∈ s := by by_contra h; exact (hoc.2 h).1 h0
    have h1 : ⟨1⟩ ∈ s := (ho.1 h2).2
    ext ⟨v⟩
    simp only [Set.mem_univ, iff_true]
    fin_cases v <;> assumption
  refine ⟨⟨⟨0⟩⟩, fun s hs => ?_⟩
  by_cases h0 : ⟨0⟩ ∈ s
  · exact Or.inr (h0_univ s hs h0)
  · left
    have hc : sᶜ = Set.univ := h0_univ sᶜ hs.compl h0
    simpa [Set.compl_univ_iff] using hc

private lemma pc356_mono (f : PseudoCircle356.{u} → PseudoCircle356.{u}) (hf : Continuous f) :
    ∀ a b : PseudoCircle356.{u}, (a = ⟨0⟩ ∨ a = ⟨1⟩) → (b = ⟨2⟩ ∨ b = ⟨3⟩) →
      (f a = f b ∨ ((f a = ⟨0⟩ ∨ f a = ⟨1⟩) ∧ (f b = ⟨2⟩ ∨ f b = ⟨3⟩))) := by
  intro a b ha hb
  let U : Set (PseudoCircle356.{u}) :=
    {x | f a = x ∨ ((f a = ⟨0⟩ ∨ f a = ⟨1⟩) ∧ (x = ⟨2⟩ ∨ x = ⟨3⟩))}
  have hcl : IsClosed U := by
    rw [← isOpen_compl_iff]
    constructor
    · intro h2
      rcases eq_or_ne (f a) ⟨0⟩ with h0 | h0
      · exfalso; apply h2; right; exact ⟨Or.inl h0, Or.inl rfl⟩
      rcases eq_or_ne (f a) ⟨1⟩ with h1 | h1
      · exfalso; apply h2; right; exact ⟨Or.inr h1, Or.inl rfl⟩
      constructor <;> (intro hc; rcases hc with hc | ⟨hc, _⟩ <;> simp_all)
    · intro h3
      rcases eq_or_ne (f a) ⟨0⟩ with h0 | h0
      · exfalso; apply h3; right; exact ⟨Or.inl h0, Or.inr rfl⟩
      rcases eq_or_ne (f a) ⟨1⟩ with h1 | h1
      · exfalso; apply h3; right; exact ⟨Or.inr h1, Or.inr rfl⟩
      constructor <;> (intro hc; rcases hc with hc | ⟨hc, _⟩ <;> simp_all)
  have hpre : IsClosed (f ⁻¹' U) := hcl.preimage hf
  have ho : IsOpen (f ⁻¹' U)ᶜ := hpre.isOpen_compl
  by_contra hnot
  have hb_in : b ∈ (f ⁻¹' U)ᶜ := hnot
  have ha_in : a ∈ (f ⁻¹' U)ᶜ := by
    rcases hb with rfl | rfl
    · rcases ha with rfl | rfl
      · exact (ho.1 hb_in).1
      · exact (ho.1 hb_in).2
    · rcases ha with rfl | rfl
      · exact (ho.2 hb_in).1
      · exact (ho.2 hb_in).2
  exact ha_in (Or.inl rfl)

private lemma pc356_not_contractible (y0 : PseudoCircle356.{u})
    (h : ContinuousMap.Homotopic (ContinuousMap.id (PseudoCircle356.{u}))
      (ContinuousMap.const (PseudoCircle356.{u}) y0)) : False := by
  obtain ⟨H⟩ := h
  let S : Set unitInterval := { t | ∀ y : PseudoCircle356.{u}, H (t, y) = y }
  have h0S : (0 : unitInterval) ∈ S := fun y => H.map_zero_left y
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    change ∀ y, H (t, y) = y at ht
    have hcont : ∀ y : PseudoCircle356.{u}, Continuous (fun s : unitInterval => H (s, y)) := fun y =>
      H.continuous.comp (Continuous.prodMk_left y)
    have ho0 : IsOpen ({⟨0⟩} : Set (PseudoCircle356.{u})) := by
      constructor <;> (intro h; cases h)
    have ho1 : IsOpen ({⟨1⟩} : Set (PseudoCircle356.{u})) := by
      constructor <;> (intro h; cases h)
    have ho2 : IsOpen ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Set (PseudoCircle356.{u})) := by
      constructor
      · intro _; exact ⟨by simp, by simp⟩
      · intro h; rcases h with h | h | h <;> cases h
    have ho3 : IsOpen ({⟨0⟩, ⟨1⟩, ⟨3⟩} : Set (PseudoCircle356.{u})) := by
      constructor
      · intro h; rcases h with h | h | h <;> cases h
      · intro _; exact ⟨by simp, by simp⟩
    let U0 := (fun s => H (s, ⟨0⟩)) ⁻¹' {⟨0⟩}
    let U1 := (fun s => H (s, ⟨1⟩)) ⁻¹' {⟨1⟩}
    let U2 := (fun s => H (s, ⟨2⟩)) ⁻¹' {⟨0⟩, ⟨1⟩, ⟨2⟩}
    let U3 := (fun s => H (s, ⟨3⟩)) ⁻¹' {⟨0⟩, ⟨1⟩, ⟨3⟩}
    have hUopen : IsOpen (U0 ∩ U1 ∩ U2 ∩ U3) :=
      (((ho0.preimage (hcont ⟨0⟩)).inter (ho1.preimage (hcont ⟨1⟩))).inter
        (ho2.preimage (hcont ⟨2⟩))).inter (ho3.preimage (hcont ⟨3⟩))
    have htU : t ∈ U0 ∩ U1 ∩ U2 ∩ U3 := by
      simp [U0, U1, U2, U3, ht]
    refine Filter.mem_of_superset (hUopen.mem_nhds htU) ?_
    rintro s ⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩ y
    have h0 : H (s, ⟨0⟩) = ⟨0⟩ := hs0
    have h1 : H (s, ⟨1⟩) = ⟨1⟩ := hs1
    have hfy : Continuous (fun z : PseudoCircle356.{u} => H (s, z)) :=
      H.continuous.comp (Continuous.prodMk_right s)
    have h2 : H (s, ⟨2⟩) = ⟨2⟩ := by
      have m0 := pc356_mono _ hfy ⟨0⟩ ⟨2⟩ (Or.inl rfl) (Or.inl rfl)
      have m1 := pc356_mono _ hfy ⟨1⟩ ⟨2⟩ (Or.inr rfl) (Or.inl rfl)
      rw [h0] at m0; rw [h1] at m1
      simp only [U2, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hs2
      rcases hs2 with h | h | h
      · rw [h] at m1; rcases m1 with m1 | ⟨_, m1 | m1⟩ <;> cases m1
      · rw [h] at m0; rcases m0 with m0 | ⟨_, m0 | m0⟩ <;> cases m0
      · exact h
    have h3 : H (s, ⟨3⟩) = ⟨3⟩ := by
      have m0 := pc356_mono _ hfy ⟨0⟩ ⟨3⟩ (Or.inl rfl) (Or.inr rfl)
      have m1 := pc356_mono _ hfy ⟨1⟩ ⟨3⟩ (Or.inr rfl) (Or.inr rfl)
      rw [h0] at m0; rw [h1] at m1
      simp only [U3, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hs3
      rcases hs3 with h | h | h
      · rw [h] at m1; rcases m1 with m1 | ⟨_, m1 | m1⟩ <;> cases m1
      · rw [h] at m0; rcases m0 with m0 | ⟨_, m0 | m0⟩ <;> cases m0
      · exact h
    rcases y with ⟨v⟩
    fin_cases v
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hS_closed : IsClosed S := by
    have hcont : ∀ y : PseudoCircle356.{u}, Continuous (fun s : unitInterval => H (s, y)) := fun y =>
      H.continuous.comp (Continuous.prodMk_left y)
    have hc2 : IsClosed ({⟨2⟩} : Set (PseudoCircle356.{u})) := by
      rw [← isOpen_compl_iff]
      constructor
      · intro h; exact (h rfl).elim
      · intro _; exact ⟨by simp, by simp⟩
    have hc3 : IsClosed ({⟨3⟩} : Set (PseudoCircle356.{u})) := by
      rw [← isOpen_compl_iff]
      constructor
      · intro _; exact ⟨by simp, by simp⟩
      · intro h; exact (h rfl).elim
    have hc0 : IsClosed ({⟨0⟩, ⟨2⟩, ⟨3⟩} : Set (PseudoCircle356.{u})) := by
      rw [← isOpen_compl_iff]
      constructor <;> (intro h; exfalso; apply h; simp)
    have hc1 : IsClosed ({⟨1⟩, ⟨2⟩, ⟨3⟩} : Set (PseudoCircle356.{u})) := by
      rw [← isOpen_compl_iff]
      constructor <;> (intro h; exfalso; apply h; simp)
    let C2 := (fun s => H (s, ⟨2⟩)) ⁻¹' {⟨2⟩}
    let C3 := (fun s => H (s, ⟨3⟩)) ⁻¹' {⟨3⟩}
    let C0 := (fun s => H (s, ⟨0⟩)) ⁻¹' {⟨0⟩, ⟨2⟩, ⟨3⟩}
    let C1 := (fun s => H (s, ⟨1⟩)) ⁻¹' {⟨1⟩, ⟨2⟩, ⟨3⟩}
    have hEq : S = C2 ∩ C3 ∩ C0 ∩ C1 := by
      ext s
      constructor
      · intro hs
        change ∀ y, H (s, y) = y at hs
        simp [C2, C3, C0, C1, hs]
      · rintro ⟨⟨⟨h2, h3⟩, h0⟩, h1⟩ y
        have hfy : Continuous (fun z : PseudoCircle356.{u} => H (s, z)) :=
          H.continuous.comp (Continuous.prodMk_right s)
        have hs2 : H (s, ⟨2⟩) = ⟨2⟩ := h2
        have hs3 : H (s, ⟨3⟩) = ⟨3⟩ := h3
        have hs0 : H (s, ⟨0⟩) = ⟨0⟩ := by
          have m2 := pc356_mono _ hfy ⟨0⟩ ⟨2⟩ (Or.inl rfl) (Or.inl rfl)
          have m3 := pc356_mono _ hfy ⟨0⟩ ⟨3⟩ (Or.inl rfl) (Or.inr rfl)
          rw [hs2] at m2; rw [hs3] at m3
          simp only [C0, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at h0
          rcases h0 with h | h | h
          · exact h
          · rw [h] at m3; rcases m3 with m3 | ⟨m3 | m3, _⟩ <;> cases m3
          · rw [h] at m2; rcases m2 with m2 | ⟨m2 | m2, _⟩ <;> cases m2
        have hs1 : H (s, ⟨1⟩) = ⟨1⟩ := by
          have m2 := pc356_mono _ hfy ⟨1⟩ ⟨2⟩ (Or.inr rfl) (Or.inl rfl)
          have m3 := pc356_mono _ hfy ⟨1⟩ ⟨3⟩ (Or.inr rfl) (Or.inr rfl)
          rw [hs2] at m2; rw [hs3] at m3
          simp only [C1, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
          rcases h1 with h | h | h
          · exact h
          · rw [h] at m3; rcases m3 with m3 | ⟨m3 | m3, _⟩ <;> cases m3
          · rw [h] at m2; rcases m2 with m2 | ⟨m2 | m2, _⟩ <;> cases m2
        rcases y with ⟨v⟩
        fin_cases v
        · exact hs0
        · exact hs1
        · exact hs2
        · exact hs3
    rw [hEq]
    exact (((hc2.preimage (hcont ⟨2⟩)).inter (hc3.preimage (hcont ⟨3⟩))).inter
      (hc0.preimage (hcont ⟨0⟩))).inter (hc1.preimage (hcont ⟨1⟩))
  have hSuniv : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, h0S⟩
  have h1S : (1 : unitInterval) ∈ S := hSuniv ▸ Set.mem_univ _
  have e0 : y0 = ⟨0⟩ := (H.map_one_left ⟨0⟩).symm.trans (h1S ⟨0⟩)
  have e1 : y0 = ⟨1⟩ := (H.map_one_left ⟨1⟩).symm.trans (h1S ⟨1⟩)
  have : (⟨0⟩ : PseudoCircle356.{u}) = ⟨1⟩ := e0.symm.trans e1
  cases this

end

theorem OMA.solution : type_of% @OMA.S_mo_356603.main := by
  intro hall
  let X : TopCat := TopCat.of PUnit
  let Y : TopCat := TopCat.of PseudoCircle356
  let i : ContinuousMap X Y := ContinuousMap.const X ⟨0⟩
  have hmonic : ∀ (Z : TopCat) (f g : ContinuousMap Z X),
      ContinuousMap.Homotopic (i.comp f) (i.comp g) → ContinuousMap.Homotopic f g := by
    intro Z f g _
    have hfg : f = g := by ext z
    rw [hfg]
  obtain ⟨W, e, r, hre, _, hei⟩ := hall X Y i hmonic
  have hinl : IsClopen (Set.range (Sum.inl : X → X ⊕ W)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  have he0 : e (i PUnit.unit) ∈ Set.range (Sum.inl : X → X ⊕ W) := by
    obtain ⟨H⟩ := hei
    let p : unitInterval → X ⊕ W := fun t => H (t, PUnit.unit)
    have hp : Continuous p := H.continuous.comp (Continuous.prodMk_left PUnit.unit)
    have hcl : IsClopen (p ⁻¹' Set.range (Sum.inl : X → X ⊕ W)) :=
      hinl.preimage hp
    have h1 : (1 : unitInterval) ∈ p ⁻¹' Set.range (Sum.inl : X → X ⊕ W) := by
      show H (1, PUnit.unit) ∈ Set.range (Sum.inl : X → X ⊕ W)
      have heq1 : H (1, PUnit.unit) = Sum.inl PUnit.unit := H.apply_one PUnit.unit
      rw [heq1]
      exact ⟨PUnit.unit, rfl⟩
    have huniv : p ⁻¹' Set.range (Sum.inl : X → X ⊕ W) = Set.univ :=
      hcl.eq_univ ⟨1, h1⟩
    have h0 : (0 : unitInterval) ∈ p ⁻¹' Set.range (Sum.inl : X → X ⊕ W) :=
      huniv ▸ Set.mem_univ _
    have h0' : H (0, PUnit.unit) ∈ Set.range (Sum.inl : X → X ⊕ W) := h0
    have heq0 : H (0, PUnit.unit) = e (i PUnit.unit) := H.apply_zero PUnit.unit
    rw [heq0] at h0'
    exact h0'
  have he_const : ∀ y : Y, e y = Sum.inl PUnit.unit := by
    have : ConnectedSpace Y := pc356_connected
    have hcl : IsClopen (e ⁻¹' Set.range (Sum.inl : X → X ⊕ W)) :=
      hinl.preimage e.continuous
    have huniv : e ⁻¹' Set.range (Sum.inl : X → X ⊕ W) = Set.univ :=
      hcl.eq_univ ⟨i PUnit.unit, he0⟩
    intro y
    have hy : e y ∈ Set.range (Sum.inl : X → X ⊕ W) := by
      have : y ∈ e ⁻¹' Set.range (Sum.inl : X → X ⊕ W) := huniv ▸ Set.mem_univ y
      exact this
    rcases hy with ⟨x, hx⟩
    cases x
    exact hx.symm
  have hre_const : r.comp e = ContinuousMap.const Y (r (Sum.inl PUnit.unit)) := by
    ext y
    change r (e y) = r (Sum.inl PUnit.unit)
    rw [he_const y]
  rw [hre_const] at hre
  exact pc356_not_contractible (r (Sum.inl PUnit.unit)) hre.symm
