import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R40.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H2.R2
-- Credit: @tarnhold

/-! Exact rectification of modular four-term progressions in `Icc 1 N` when `2 * N < m`. -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2.H2 := by
  intro N m A hm hA
  let P : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A,
    Nat.ModEq m (p.1 + c) (2 * p.2) ∧ Nat.ModEq m (p.2 + d) (2 * c))
  let P_eq : Finset (ℕ × ℕ) := P.filter (fun p => p.1 = p.2)
  let P_lt : Finset (ℕ × ℕ) := P.filter (fun p => p.1 < p.2)
  let P_gt : Finset (ℕ × ℕ) := P.filter (fun p => p.2 < p.1)
  let Q : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2 ∧
    ∀ i ∈ Finset.range 4, p.1 + i * (p.2 - p.1) ∈ A)
  have hmodeq_eq : ∀ u v : ℕ, u < m → v < m → Nat.ModEq m u v → u = v := by
    intro u v hu hv h
    have h' : u % m = v % m := h
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h'
    exact h'
  have hP_part : P = P_eq ∪ (P_lt ∪ P_gt) := by
    ext p
    simp only [P_eq, P_lt, P_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint P_eq (P_lt ∪ P_gt) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hlt | hgt
    · have := (Finset.mem_filter.mp hlt).2; omega
    · have := (Finset.mem_filter.mp hgt).2; omega
  have hdisj2 : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have hgt := (Finset.mem_filter.mp h2).2
    omega
  have hP_card : P.card = P_eq.card + P_lt.card + P_gt.card := by
    rw [hP_part, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, add_assoc]
  have hP_eq_card : P_eq.card = A.card := by
    have heq : P_eq = A.image (fun a => (a, a)) := by
      ext ⟨a, b⟩
      simp only [P_eq, P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, _⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨x, hx, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨⟨⟨hx, hx⟩, x, hx, x, hx, by ring_nf; rfl, by ring_nf; rfl⟩, rfl⟩
    rw [heq, Finset.card_image_of_injOn]
    intro x _ y _ h
    exact (Prod.mk.inj h).1
  have hP_lt_eq : P_lt = Q := by
    ext ⟨a, b⟩
    simp only [P_lt, P, Q, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, c, hc, d, hd, h1, h2⟩, hlt⟩
      have haN := (Finset.mem_Icc.mp (hA ha)).2
      have hbN := (Finset.mem_Icc.mp (hA hb)).2
      have hcN := (Finset.mem_Icc.mp (hA hc)).2
      have hdN := (Finset.mem_Icc.mp (hA hd)).2
      have e1 : a + c = 2 * b := hmodeq_eq _ _ (by omega) (by omega) h1
      have e2 : b + d = 2 * c := hmodeq_eq _ _ (by omega) (by omega) h2
      refine ⟨⟨ha, hb⟩, hlt, ?_⟩
      intro i hi
      have hi4 : i < 4 := Finset.mem_range.mp hi
      interval_cases i
      · simpa using ha
      · have : a + 1 * (b - a) = b := by omega
        rw [this]; exact hb
      · have : a + 2 * (b - a) = c := by omega
        rw [this]; exact hc
      · have : a + 3 * (b - a) = d := by omega
        rw [this]; exact hd
    · rintro ⟨⟨ha, hb⟩, hlt, h4⟩
      have hc : a + 2 * (b - a) ∈ A := h4 2 (by decide)
      have hd : a + 3 * (b - a) ∈ A := h4 3 (by decide)
      refine ⟨⟨⟨ha, hb⟩, a + 2 * (b - a), hc, a + 3 * (b - a), hd, ?_, ?_⟩, hlt⟩
      · have : a + (a + 2 * (b - a)) = 2 * b := by omega
        rw [this]
      · have : b + (a + 3 * (b - a)) = 2 * (a + 2 * (b - a)) := by omega
        rw [this]
  have hP_gt_card : P_gt.card = Q.card := by
    refine Finset.card_bij (fun p _ => (3 * p.2 - 2 * p.1, 2 * p.2 - p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      obtain ⟨⟨⟨ha, hb⟩, c, hc, d, hd, h1, h2⟩, hgt⟩ := by
        simpa only [P_gt, P, Finset.mem_filter, Finset.mem_product] using hp
      have haN := (Finset.mem_Icc.mp (hA ha)).2
      have hbN := (Finset.mem_Icc.mp (hA hb)).2
      have hcN := (Finset.mem_Icc.mp (hA hc)).2
      have hdN := (Finset.mem_Icc.mp (hA hd)).2
      have e1 : a + c = 2 * b := hmodeq_eq _ _ (by omega) (by omega) h1
      have e2 : b + d = 2 * c := hmodeq_eq _ _ (by omega) (by omega) h2
      have hc_eq : 2 * b - a = c := by omega
      have hd_eq : 3 * b - 2 * a = d := by omega
      simp only [Q, Finset.mem_filter, Finset.mem_product, hc_eq, hd_eq]
      refine ⟨⟨hd, hc⟩, by omega, ?_⟩
      intro i hi
      have hi4 : i < 4 := Finset.mem_range.mp hi
      interval_cases i
      · simpa using hd
      · have : d + 1 * (c - d) = c := by omega
        rw [this]; exact hc
      · have : d + 2 * (c - d) = b := by omega
        rw [this]; exact hb
      · have : d + 3 * (c - d) = a := by omega
        rw [this]; exact ha
    · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 heq
      obtain ⟨⟨⟨ha1, hb1⟩, c1, hc1, d1, hd1, h11, h12⟩, hgt1⟩ := by
        simpa only [P_gt, P, Finset.mem_filter, Finset.mem_product] using hp1
      obtain ⟨⟨⟨ha2, hb2⟩, c2, hc2, d2, hd2, h21, h22⟩, hgt2⟩ := by
        simpa only [P_gt, P, Finset.mem_filter, Finset.mem_product] using hp2
      have e11 : a1 + c1 = 2 * b1 := hmodeq_eq _ _
        (by have := (Finset.mem_Icc.mp (hA ha1)).2; have := (Finset.mem_Icc.mp (hA hc1)).2; omega)
        (by have := (Finset.mem_Icc.mp (hA hb1)).2; omega) h11
      have e12 : b1 + d1 = 2 * c1 := hmodeq_eq _ _
        (by have := (Finset.mem_Icc.mp (hA hb1)).2; have := (Finset.mem_Icc.mp (hA hd1)).2; omega)
        (by have := (Finset.mem_Icc.mp (hA hc1)).2; omega) h12
      have e21 : a2 + c2 = 2 * b2 := hmodeq_eq _ _
        (by have := (Finset.mem_Icc.mp (hA ha2)).2; have := (Finset.mem_Icc.mp (hA hc2)).2; omega)
        (by have := (Finset.mem_Icc.mp (hA hb2)).2; omega) h21
      have e22 : b2 + d2 = 2 * c2 := hmodeq_eq _ _
        (by have := (Finset.mem_Icc.mp (hA hb2)).2; have := (Finset.mem_Icc.mp (hA hd2)).2; omega)
        (by have := (Finset.mem_Icc.mp (hA hc2)).2; omega) h22
      obtain ⟨hf, hs⟩ := Prod.mk.inj heq
      dsimp only at hf hs
      ext <;> dsimp only <;> omega
    · intro ⟨d, c⟩ hq
      obtain ⟨⟨hd, hc⟩, hlt, h4⟩ := by
        simpa only [Q, Finset.mem_filter, Finset.mem_product] using hq
      let b : ℕ := d + 2 * (c - d)
      let a : ℕ := d + 3 * (c - d)
      have hb : b ∈ A := h4 2 (by decide)
      have ha : a ∈ A := h4 3 (by decide)
      refine ⟨(a, b), ?_, ?_⟩
      · simp only [P_gt, P, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨⟨ha, hb⟩, c, hc, d, hd, ?_, ?_⟩, by omega⟩
        · have : a + c = 2 * b := by omega
          rw [this]
        · have : b + d = 2 * c := by omega
          rw [this]
      · ext <;> dsimp only <;> omega
  change P.card = A.card + 2 * Q.card
  rw [hP_card, hP_eq_card, hP_lt_eq, hP_gt_card]
  omega
