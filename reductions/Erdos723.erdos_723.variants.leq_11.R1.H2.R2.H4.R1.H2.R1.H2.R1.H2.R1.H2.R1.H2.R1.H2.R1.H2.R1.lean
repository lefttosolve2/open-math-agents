import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- The pair 1–13 forces third point 14. It exhausts the three medium rows
-- through point 1 together with the seed and the fixed 1–12–17 triple.

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[1, 2, 3], [0, 4, 5], [0, 1], [0, 2], [0, 3], [1, 4], [2, 4], [3, 4], [1, 5], [2, 5], [3, 5], [0], [1], [2], [3], [4], [5], [], []] : List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))
private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
  (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)

private def HasTriple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma mem_B {M : Model} {p : Points} {b : Fin 37} :
    b ∈ B M p ↔ T M b p = true := by simp [B]

private lemma pair_on_B (M : Model) (valid : Valid M) (fixed : ∀ p, A M (.inl p) = D p)
    {p q : Fin 19} (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧
      ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ T M b (.inl r) = true ∧
        Disjoint (D r) (D p) ∧ Disjoint (D r) (D q) := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨r, hr, rp, rq⟩ := sub
    have rh := (mem_filter.mp hr).2
    have sep (t : Fin 19) (ne : r ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D r) (D t) := by
      apply disjoint_left.mpr
      intro d hdr hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl r) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed r ▸ hdr), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨rh, ht⟩).symm
      cases eq
    exact ⟨b, hits.1, hits.2, r, rp, rq, rh, sep p rp hits.1, sep q rq hits.2⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private lemma triple_unique {M : Model} (valid : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : HasTriple M p q r) (h2 : HasTriple M p q s) : r = s := by
  obtain ⟨b1, h1p, h1q, h1r⟩ := h1
  obtain ⟨b2, h2p, h2q, h2s⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have hb : b1 = b2 :=
    Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl b1)) ⟨h1p, h1q⟩).trans
      (only (.inr (.inl b2)) ⟨h2p, h2q⟩).symm))
  subst hb
  by_contra rs
  let S := univ.filter fun t : Fin 19 => T M b1 (.inl t) = true
  have hsub : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r, s} : Finset (Fin 19)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [rs]
    · simp [rq.symm, sq.symm]
    · simp [pq, rp.symm, sp.symm]
  have hle := card_le_card hsub
  have hS : S.card = 3 := valid.2.2.2.2.2.1 b1
  omega

private def Seed (M : Model) : Prop :=
  HasTriple M 0 1 18

private def Pattern2 (M : Model) : Prop :=
    (HasTriple M 0 11 15 ∧ HasTriple M 0 16 17 ∧ HasTriple M 1 12 17)

private lemma rotate {M : Model} {a b c : Fin 19} (h : HasTriple M a b c) :
    HasTriple M b c a := by
  obtain ⟨l, ha, hb, hc⟩ := h
  exact ⟨l, hb, hc, ha⟩

private lemma swapLast {M : Model} {a b c : Fin 19} (h : HasTriple M a b c) :
    HasTriple M a c b := by
  obtain ⟨l, ha, hb, hc⟩ := h
  exact ⟨l, ha, hc, hb⟩

private lemma third14 {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p)
    (seed : Seed M) (pt : HasTriple M 1 12 17) : HasTriple M 1 13 14 := by
  obtain ⟨b, hb1, hb13, r, hr1, hr13, hbr, hd1, hd13⟩ :=
    pair_on_B M v cols (p := 1) (q := 13) (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 1 → r ≠ 13 → Disjoint (D r) (D 1) →
      Disjoint (D r) (D 13) → r ∈ ({12,14,17,18} : Finset (Fin 19)) := by decide
  have hr := options r hr1 hr13 hd1 hd13
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  have h : HasTriple M 1 13 r := ⟨b, hb1, hb13, hbr⟩
  rcases hr with rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : (13 : Fin 19) ≠ 17)
      (triple_unique v (p := 1) (q := 12) (by decide) (by decide) (by decide)
        (by decide) (by decide) (swapLast h) pt))
  · exact h
  · exact False.elim ((by decide : (13 : Fin 19) ≠ 12)
      (triple_unique v (p := 1) (q := 17) (by decide) (by decide) (by decide)
        (by decide) (by decide) (swapLast h) (swapLast pt)))
  · have hs : HasTriple M 0 1 18 := seed
    exact False.elim ((by decide : (13 : Fin 19) ≠ 0)
      (triple_unique v (p := 1) (q := 18) (by decide) (by decide) (by decide)
        (by decide) (by decide) (swapLast h) (rotate hs)))

private def core (M : Model) (b : Fin 37) : Finset (Fin 19) :=
  Finset.univ.filter fun p => T M b (.inl p) = true

private lemma supportOfTriple {M : Model} (v : Valid M) {b : Fin 37} {a d e : Fin 19}
    (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e)
    (ha : T M b (.inl a) = true) (hd : T M b (.inl d) = true)
    (he : T M b (.inl e) = true) : core M b = {a,d,e} := by
  have hsub : ({a,d,e} : Finset (Fin 19)) ⊆ core M b := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hsize : (core M b).card = 3 := v.2.2.2.2.2.1 b
  have hf : ({a,d,e} : Finset (Fin 19)).card = 3 := by
    have hno : a ∉ ({d,e} : Finset (Fin 19)) := by simp [had, hae]
    rw [Finset.card_insert_of_notMem hno, Finset.card_pair hde]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private def FixedRows (M : Model) : Prop :=
  ∃ b₀ b₁ b₂ : Fin 37, core M b₀ = {0,1,18} ∧ core M b₁ = {1,12,17} ∧
    core M b₂ = {1,13,14} ∧ B M (.inl 1) = {b₀,b₁,b₂}

private lemma exhaustRows {M : Model} (v : Valid M)
    (seed : Seed M) (p12 : HasTriple M 1 12 17) (p13 : HasTriple M 1 13 14)
    (cols : ∀ p, A M (.inl p) = D p) : FixedRows M := by
  change HasTriple M 0 1 18 at seed
  obtain ⟨b₀, ha, hb, hc⟩ := seed
  obtain ⟨b₁, hd, he, hf⟩ := p12
  obtain ⟨b₂, hg, hh, hj⟩ := p13
  have h₀ := supportOfTriple v (by decide) (by decide) (by decide) ha hb hc
  have h₁ := supportOfTriple v (by decide) (by decide) (by decide) hd he hf
  have h₂ := supportOfTriple v (by decide) (by decide) (by decide) hg hh hj
  have h01 : b₀ ≠ b₁ := fun heq =>
    (by decide : ({0,1,18} : Finset (Fin 19)) ≠ {1,12,17})
      (h₀.symm.trans ((congrArg (core M) heq).trans h₁))
  have h02 : b₀ ≠ b₂ := fun heq =>
    (by decide : ({0,1,18} : Finset (Fin 19)) ≠ {1,13,14})
      (h₀.symm.trans ((congrArg (core M) heq).trans h₂))
  have h12 : b₁ ≠ b₂ := fun heq =>
    (by decide : ({1,12,17} : Finset (Fin 19)) ≠ {1,13,14})
      (h₁.symm.trans ((congrArg (core M) heq).trans h₂))
  have hsub : ({b₀,b₁,b₂} : Finset (Fin 37)) ⊆ B M (.inl 1) := by
    intro b hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
    rcases hb' with rfl | rfl | rfl
    · exact mem_B.mpr hb
    · exact mem_B.mpr hd
    · exact mem_B.mpr hg
  have hcard : ({b₀,b₁,b₂} : Finset (Fin 37)).card = 3 := by
    have hno : b₀ ∉ ({b₁,b₂} : Finset (Fin 37)) := by simp [h01, h02]
    rw [Finset.card_insert_of_notMem hno, Finset.card_pair h12]
  obtain ⟨_, _, _, _, _, _, _, hInner, _⟩ := v
  have hsize := hInner 1
  have hD : (D 1).card = 3 := by decide
  rw [cols 1, hD] at hsize
  exact ⟨b₀, b₁, b₂, h₀, h₁, h₂, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

private def ThirdIn (M : Model) (F : Finset (Fin 19)) : Prop :=
  ∃ r ∈ F, HasTriple M 17 18 r

private lemma splitLast {M : Model} (v : Valid M) (cols : ∀ p, A M (.inl p) = D p)
    (seed : Seed M) (p0 : HasTriple M 0 16 17) (p1 : HasTriple M 1 12 17) :
    ThirdIn M (Finset.Icc 2 10) ∨ ThirdIn M {11,13,14,15} := by
  obtain ⟨b, hb17, hb18, r, hr17, hr18, hbr, _, _⟩ :=
    pair_on_B M v cols (p := 17) (q := 18) (by decide) (by decide)
  have h : HasTriple M 17 18 r := ⟨b, hb17, hb18, hbr⟩
  have h0 : r ≠ 0 := by
    rintro rfl
    exact (by decide : (18 : Fin 19) ≠ 16)
      (triple_unique v (p := 0) (q := 17) (by decide) (by decide) (by decide)
        (by decide) (by decide) (rotate (rotate h)) (swapLast p0))
  have h1 : r ≠ 1 := by
    rintro rfl
    have hs : HasTriple M 0 1 18 := seed
    exact (by decide : (17 : Fin 19) ≠ 0)
      (triple_unique v (p := 1) (q := 18) (by decide) (by decide) (by decide)
        (by decide) (by decide) (swapLast (rotate (rotate h))) (rotate hs))
  have h12 : r ≠ 12 := by
    rintro rfl
    exact (by decide : (18 : Fin 19) ≠ 1)
      (triple_unique v (p := 12) (q := 17) (by decide) (by decide) (by decide)
        (by decide) (by decide) (rotate (rotate h)) (rotate p1))
  have h16 : r ≠ 16 := by
    rintro rfl
    exact (by decide : (18 : Fin 19) ≠ 0)
      (triple_unique v (p := 16) (q := 17) (by decide) (by decide) (by decide)
        (by decide) (by decide) (rotate (rotate h)) (rotate p0))
  have hcheck : ∀ r : Fin 19, r ≠ 17 → r ≠ 18 → r ≠ 0 → r ≠ 1 → r ≠ 12 →
      r ≠ 16 → r ∈ Finset.Icc 2 10 ∨ r ∈ ({11,13,14,15} : Finset (Fin 19)) := by decide
  rcases hcheck r hr17 hr18 h0 h1 h12 h16 with hr | hr
  · exact Or.inl ⟨r, hr, h⟩
  · exact Or.inr ⟨r, hr, h⟩

private def Refined (F : Finset (Fin 19)) : Prop :=
  ∀ M : Model, Valid M → (∀ p, A M (.inl p) = D p) → Seed M → Pattern2 M →
    FixedRows M → ThirdIn M F → False

def H1 : Prop := Refined (Finset.Icc 2 10)

def H2 : Prop := Refined {11,13,14,15}

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  change ∀ M : Model, Valid M → (∀ p, A M (.inl p) = D p) → Seed M → Pattern2 M → False
  intro M v cols seed pat
  have p0 := pat.2.1
  have p1 := pat.2.2
  have hrows := exhaustRows v seed p1 (third14 v cols seed p1) cols
  rcases splitLast v cols seed p0 p1 with h | h
  · exact h1 M v cols seed pat hrows h
  · exact h2 M v cols seed pat hrows h

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
