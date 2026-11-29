import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2.H2 := by
  intro N m A hm hA
  have hbound : ∀ x ∈ A, x ≤ N := fun x hx => (Finset.mem_Icc.mp (hA hx)).2
  have hmodeq : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      Nat.ModEq m (x + z) (2 * y) ↔ x + z = 2 * y := by
    intro x hx y hy z hz
    have hxN := hbound x hx
    have hyN := hbound y hy
    have hzN := hbound z hz
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let P : ℕ × ℕ → Prop := fun p => ∃ c ∈ A, ∃ d ∈ A,
    Nat.ModEq m (p.1 + c) (2 * p.2) ∧ Nat.ModEq m (p.2 + d) (2 * c)
  let L := (A ×ˢ A).filter P
  let R := (A ×ˢ A).filter (fun p => p.1 < p.2 ∧
    ∀ i ∈ Finset.range 4, p.1 + i * (p.2 - p.1) ∈ A)
  change L.card = A.card + 2 * R.card
  let Leq := L.filter (fun p => p.1 = p.2)
  let Llt := L.filter (fun p => p.1 < p.2)
  let Lgt := L.filter (fun p => p.2 < p.1)
  have hpart : L.card = Leq.card + Llt.card + Lgt.card := by
    have hd1 : Disjoint Leq Llt := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    have hd2 : Disjoint (Leq ∪ Llt) Lgt := by
      rw [Finset.disjoint_left]
      intro p h12 h3
      have e3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have e1 := (Finset.mem_filter.mp h1).2; omega
      · have e2 := (Finset.mem_filter.mp h2).2; omega
    have hunion : (Leq ∪ Llt) ∪ Lgt = L := by
      ext p
      simp only [Leq, Llt, Lgt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hL, _⟩ | ⟨hL, _⟩) | ⟨hL, _⟩) <;> exact hL
      · intro hL
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hL, hlt⟩)
        · exact Or.inl (Or.inl ⟨hL, heq⟩)
        · exact Or.inr ⟨hL, hgt⟩
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hLeq : Leq.card = A.card := by
    have heq_img : Leq = A.image (fun a => (a, a)) := by
      ext ⟨x, y⟩
      simp only [Leq, L, P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hx, _⟩, _⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨a, ha, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨⟨⟨ha, ha⟩, a, ha, a, ha, by rw [show a + a = 2 * a by omega],
          by rw [show a + a = 2 * a by omega]⟩, rfl⟩
    rw [heq_img, Finset.card_image_of_injective]
    intro a b h
    exact (Prod.mk.inj h).1
  have hLlt : Llt = R := by
    ext ⟨a, b⟩
    simp only [Llt, L, R, P, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, c, hc, d, hd, h1, h2⟩, hab⟩
      rw [hmodeq a ha b hb c hc] at h1
      rw [hmodeq b hb c hc d hd] at h2
      refine ⟨⟨ha, hb⟩, hab, fun i hi => ?_⟩
      have hi4 : i < 4 := Finset.mem_range.mp hi
      interval_cases i
      · simpa using ha
      · rwa [show a + 1 * (b - a) = b by omega]
      · rwa [show a + 2 * (b - a) = c by omega]
      · rwa [show a + 3 * (b - a) = d by omega]
    · rintro ⟨⟨ha, hb⟩, hab, hap⟩
      let c := a + 2 * (b - a)
      let d := a + 3 * (b - a)
      have hc : c ∈ A := hap 2 (by decide)
      have hd : d ∈ A := hap 3 (by decide)
      refine ⟨⟨⟨ha, hb⟩, c, hc, d, hd, ?_, ?_⟩, hab⟩
      · rw [hmodeq a ha b hb c hc]; omega
      · rw [hmodeq b hb c hc d hd]; omega
  have hLgt : Lgt.card = R.card := by
    let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 3 * (p.2 - p.1), p.1 + 2 * (p.2 - p.1))
    have himg : Lgt = R.image φ := by
      ext ⟨x, y⟩
      simp only [Lgt, L, R, P, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, b, hb, a, ha, h1, h2⟩, hyx⟩
        rw [hmodeq x hx y hy b hb] at h1
        rw [hmodeq y hy b hb a ha] at h2
        have hab : a < b := by omega
        refine ⟨(a, b), ⟨⟨ha, hb⟩, hab, fun i hi => ?_⟩, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
        have hi4 : i < 4 := Finset.mem_range.mp hi
        interval_cases i
        · simpa using ha
        · rwa [show a + 1 * (b - a) = b by omega]
        · rwa [show a + 2 * (b - a) = y by omega]
        · rwa [show a + 3 * (b - a) = x by omega]
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab, hap⟩, hxy⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
        dsimp only at *
        have hy : a + 2 * (b - a) ∈ A := hap 2 (by decide)
        have hx : a + 3 * (b - a) ∈ A := hap 3 (by decide)
        refine ⟨⟨⟨hx, hy⟩, b, hb, a, ha, ?_, ?_⟩, by omega⟩
        · rw [hmodeq _ hx _ hy b hb]; omega
        · rw [hmodeq _ hy b hb a ha]; omega
    rw [himg, Finset.card_image_of_injOn]
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    have lt1 : a1 < b1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.1
    have lt2 : a2 < b2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.1
    obtain ⟨e1, e2⟩ := Prod.mk.inj heq
    dsimp [φ] at e1 e2
    exact Prod.ext (by omega) (by omega)
  rw [hpart, hLeq, hLlt, hLgt]
  omega
