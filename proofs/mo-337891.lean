import OMAStatements.S_mo_337891
namespace OMA.X_mo_337891

section


open MvPolynomial Finset OMA.S_mo_337891

abbrev Cell := ℕ × ℕ

/-- `b` comes before `a` in its row or in its shifted column. -/
def Before (b a : Cell) : Prop :=
  (b.1 = a.1 ∧ b.2 < a.2) ∨ (b.1 < a.1 ∧ b.1 + b.2 = a.1 + a.2)

/-- Fillings with a set `D` of cells forced unprimed. -/
def TabG (D : Cell → Prop) {S : Finset Cell} {n : ℕ} (T : ↥S → Fin n × Bool) : Prop :=
  (∀ a b : ↥S, a.val.1 = b.val.1 → a.val.2 < b.val.2 →
    entryOrder (T a) ≤ entryOrder (T b) ∧ (T a = T b → (T a).2 = false)) ∧
  (∀ a b : ↥S, a.val.1 < b.val.1 → a.val.1 + a.val.2 = b.val.1 + b.val.2 →
    entryOrder (T a) ≤ entryOrder (T b) ∧ (T a = T b → (T a).2 = true)) ∧
  (∀ a : ↥S, D a.val → (T a).2 = false)

def Closed (S S1 : Finset Cell) : Prop :=
  ∀ a ∈ S1, ∀ b ∈ S, Before b a → b ∈ S1

noncomputable def cnt {S : Finset Cell} {n : ℕ} (T : ↥S → Fin n × Bool) : Fin n → ℕ := by
  classical
  exact fun k => (univ.filter (fun a => (T a).1 = k)).card

lemma entryOrder_le_iff {n : ℕ} (x y : Fin n × Bool) :
    entryOrder x ≤ entryOrder y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2 = true ∨ y.2 = false)) := by
  obtain ⟨⟨i, hi⟩, b⟩ := x
  obtain ⟨⟨j, hj⟩, c⟩ := y
  simp only [entryOrder, Fin.lt_def, Fin.mk.injEq]
  cases b <;> cases c <;> simp <;> omega

lemma entryOrder_inj {n : ℕ} (x y : Fin n × Bool) : entryOrder x = entryOrder y ↔ x = y := by
  obtain ⟨⟨i, hi⟩, b⟩ := x
  obtain ⟨⟨j, hj⟩, c⟩ := y
  simp only [entryOrder, Prod.mk.injEq, Fin.mk.injEq]
  cases b <;> cases c <;> simp <;> omega

section split

variable (D : Cell → Prop) (n r : ℕ)

def embL (x : Fin n × Bool) : Fin (n + r) × Bool := (Fin.castAdd r x.1, x.2)
def embR (x : Fin r × Bool) : Fin (n + r) × Bool := (Fin.natAdd n x.1, x.2)

noncomputable def glue (S S1 : Finset Cell) (T1 : ↥S1 → Fin n × Bool)
    (T2 : ↥(S \ S1) → Fin r × Bool) : ↥S → Fin (n + r) × Bool := by
  classical
  exact fun a => if h : a.val ∈ S1 then embL n r (T1 ⟨a.val, h⟩)
    else embR n r (T2 ⟨a.val, mem_sdiff.2 ⟨a.2, h⟩⟩)

noncomputable def low {S : Finset Cell} (T : ↥S → Fin (n + r) × Bool) : Finset Cell := by
  classical
  exact S.filter (fun x => ∃ h : x ∈ S, ((T ⟨x, h⟩).1 : ℕ) < n)

lemma mem_low {S : Finset Cell} (T : ↥S → Fin (n + r) × Bool) (x : Cell) :
    x ∈ low n r T ↔ ∃ h : x ∈ S, ((T ⟨x, h⟩).1 : ℕ) < n := by
  classical
  unfold low
  simp only [mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2⟩; exact ⟨h1, h1, h2⟩

noncomputable def cutL {S : Finset Cell} (T : ↥S → Fin (n + r) × Bool) :
    ↥(low n r T) → Fin n × Bool := fun a =>
  let h := (mem_low n r T a.val).1 a.2
  (⟨(T ⟨a.val, h.1⟩).1, h.2⟩, (T ⟨a.val, h.1⟩).2)

noncomputable def cutR {S : Finset Cell} (T : ↥S → Fin (n + r) × Bool) :
    ↥(S \ low n r T) → Fin r × Bool := fun a =>
  have h1 : a.val ∈ S := (mem_sdiff.1 a.2).1
  have h2 : ¬ ((T ⟨a.val, h1⟩).1 : ℕ) < n := fun h =>
    (mem_sdiff.1 a.2).2 ((mem_low n r T a.val).2 ⟨h1, h⟩)
  (⟨(T ⟨a.val, h1⟩).1 - n, by have := (T ⟨a.val, h1⟩).1.2; omega⟩, (T ⟨a.val, h1⟩).2)

end split


section split2

variable {D : Cell → Prop} {n r : ℕ}

lemma eo_embL (x : Fin n × Bool) : entryOrder (embL n r x) = entryOrder x := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [embL, entryOrder]

lemma eo_embR (x : Fin r × Bool) : entryOrder (embR n r x) = entryOrder x + 2 * n := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [embR, entryOrder] <;> ring

lemma glue_mem {S S1 : Finset Cell} (T1 : ↥S1 → Fin n × Bool) (T2 : ↥(S \ S1) → Fin r × Bool)
    (a : ↥S) (h : a.val ∈ S1) : glue n r S S1 T1 T2 a = embL n r (T1 ⟨a.val, h⟩) := by
  classical
  unfold glue; simp [h]

lemma glue_nmem {S S1 : Finset Cell} (T1 : ↥S1 → Fin n × Bool) (T2 : ↥(S \ S1) → Fin r × Bool)
    (a : ↥S) (h : a.val ∉ S1) :
    glue n r S S1 T1 T2 a = embR n r (T2 ⟨a.val, mem_sdiff.2 ⟨a.2, h⟩⟩) := by
  classical
  unfold glue; simp [h]

lemma low_glue {S S1 : Finset Cell} (hS : S1 ⊆ S) (T1 : ↥S1 → Fin n × Bool)
    (T2 : ↥(S \ S1) → Fin r × Bool) : low n r (glue n r S S1 T1 T2) = S1 := by
  ext x
  rw [mem_low]
  constructor
  · rintro ⟨hx, hlt⟩
    by_contra hn
    rw [glue_nmem T1 T2 ⟨x, hx⟩ hn] at hlt
    simp [embR] at hlt
  · intro hx
    refine ⟨hS hx, ?_⟩
    rw [glue_mem T1 T2 ⟨x, hS hx⟩ hx]
    simp [embL]

lemma glue_cut {S : Finset Cell} (T : ↥S → Fin (n + r) × Bool) :
    glue n r S (low n r T) (cutL n r T) (cutR n r T) = T := by
  funext a
  by_cases h : a.val ∈ low n r T
  · rw [glue_mem _ _ a h]
    simp only [embL, cutL]
    ext <;> simp
  · rw [glue_nmem _ _ a h]
    simp only [embR, cutR]
    have h2 : ¬ ((T a).1 : ℕ) < n := fun hh => h ((mem_low n r T a.val).2 ⟨a.2, hh⟩)
    ext <;> simp; omega

lemma tab_glue {S S1 : Finset Cell} (hS : S1 ⊆ S) (hC : Closed S S1)
    {T1 : ↥S1 → Fin n × Bool} {T2 : ↥(S \ S1) → Fin r × Bool}
    (h1 : TabG D T1) (h2 : TabG D T2) : TabG D (glue n r S S1 T1 T2) := by
  have key : ∀ a b : ↥S, Before a.val b.val →
      (b.val ∈ S1 → a.val ∈ S1) := fun a b hab hb => hC _ hb _ a.2 hab
  refine ⟨?_, ?_, ?_⟩
  · intro a b hr hc
    have hab : Before a.val b.val := Or.inl ⟨hr, hc⟩
    by_cases ha : a.val ∈ S1 <;> by_cases hb : b.val ∈ S1
    · rw [glue_mem _ _ a ha, glue_mem _ _ b hb, eo_embL, eo_embL]
      obtain ⟨h3, h4⟩ := h1.1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ hr hc
      refine ⟨h3, fun he => ?_⟩
      have : T1 ⟨a.val, ha⟩ = T1 ⟨b.val, hb⟩ := by
        have := congrArg entryOrder he
        rw [eo_embL, eo_embL, entryOrder_inj] at this
        exact this
      simpa [embL] using h4 this
    · rw [glue_mem _ _ a ha, glue_nmem _ _ b hb]
      constructor
      · rw [eo_embL, eo_embR]
        obtain ⟨⟨i, hi⟩, _⟩ := T1 ⟨a.val, ha⟩
        simp [entryOrder]; split_ifs <;> omega
      · intro he
        have := congrArg (fun x => (x.1 : ℕ)) he
        simp [embL, embR] at this; omega
    · exact absurd (key a b hab hb) ha
    · rw [glue_nmem _ _ a ha, glue_nmem _ _ b hb, eo_embR, eo_embR]
      obtain ⟨h3, h4⟩ := h2.1 ⟨a.val, mem_sdiff.2 ⟨a.2, ha⟩⟩ ⟨b.val, mem_sdiff.2 ⟨b.2, hb⟩⟩ hr hc
      refine ⟨by omega, fun he => ?_⟩
      have : T2 ⟨a.val, mem_sdiff.2 ⟨a.2, ha⟩⟩ = T2 ⟨b.val, mem_sdiff.2 ⟨b.2, hb⟩⟩ := by
        have := congrArg entryOrder he
        rw [eo_embR, eo_embR, Nat.add_right_cancel_iff, entryOrder_inj] at this
        exact this
      simpa [embR] using h4 this
  · intro a b hr hc
    have hab : Before a.val b.val := Or.inr ⟨hr, hc⟩
    by_cases ha : a.val ∈ S1 <;> by_cases hb : b.val ∈ S1
    · rw [glue_mem _ _ a ha, glue_mem _ _ b hb, eo_embL, eo_embL]
      obtain ⟨h3, h4⟩ := h1.2.1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ hr hc
      refine ⟨h3, fun he => ?_⟩
      have : T1 ⟨a.val, ha⟩ = T1 ⟨b.val, hb⟩ := by
        have := congrArg entryOrder he
        rw [eo_embL, eo_embL, entryOrder_inj] at this
        exact this
      simpa [embL] using h4 this
    · rw [glue_mem _ _ a ha, glue_nmem _ _ b hb]
      constructor
      · rw [eo_embL, eo_embR]
        obtain ⟨⟨i, hi⟩, _⟩ := T1 ⟨a.val, ha⟩
        simp [entryOrder]; split_ifs <;> omega
      · intro he
        have := congrArg (fun x => (x.1 : ℕ)) he
        simp [embL, embR] at this; omega
    · exact absurd (key a b hab hb) ha
    · rw [glue_nmem _ _ a ha, glue_nmem _ _ b hb, eo_embR, eo_embR]
      obtain ⟨h3, h4⟩ := h2.2.1 ⟨a.val, mem_sdiff.2 ⟨a.2, ha⟩⟩ ⟨b.val, mem_sdiff.2 ⟨b.2, hb⟩⟩ hr hc
      refine ⟨by omega, fun he => ?_⟩
      have : T2 ⟨a.val, mem_sdiff.2 ⟨a.2, ha⟩⟩ = T2 ⟨b.val, mem_sdiff.2 ⟨b.2, hb⟩⟩ := by
        have := congrArg entryOrder he
        rw [eo_embR, eo_embR, Nat.add_right_cancel_iff, entryOrder_inj] at this
        exact this
      simpa [embR] using h4 this
  · intro a hd
    by_cases ha : a.val ∈ S1
    · rw [glue_mem _ _ a ha]; exact h1.2.2 ⟨a.val, ha⟩ hd
    · rw [glue_nmem _ _ a ha]; exact h2.2.2 ⟨a.val, mem_sdiff.2 ⟨a.2, ha⟩⟩ hd

lemma tab_le_of_before {S : Finset Cell} {K : ℕ} {T : ↥S → Fin K × Bool} (hT : TabG D T)
    (a b : ↥S) (h : Before a.val b.val) : entryOrder (T a) ≤ entryOrder (T b) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (hT.1 a b h1 h2).1
  · exact (hT.2.1 a b h1 h2).1

lemma low_closed {S : Finset Cell} {T : ↥S → Fin (n + r) × Bool} (hT : TabG D T) :
    Closed S (low n r T) := by
  intro a ha b hb hba
  obtain ⟨haS, hlt⟩ := (mem_low n r T a).1 ha
  refine (mem_low n r T b).2 ⟨hb, ?_⟩
  have := tab_le_of_before hT ⟨b, hb⟩ ⟨a, haS⟩ hba
  rw [entryOrder_le_iff] at this
  rcases this with h | ⟨h, _⟩
  · rw [Fin.lt_def] at h; omega
  · rw [h]; exact hlt

lemma low_sub {S : Finset Cell} (T : ↥S → Fin (n + r) × Bool) : low n r T ⊆ S := by
  intro x hx; exact ((mem_low n r T x).1 hx).1

lemma tab_cut {S : Finset Cell} {T : ↥S → Fin (n + r) × Bool} (hT : TabG D T) :
    TabG D (cutL n r T) ∧ TabG D (cutR n r T) := by
  have hg := glue_cut (n := n) (r := r) T
  have eL : ∀ a : ↥(low n r T), ∃ h : a.val ∈ S, embL n r (cutL n r T a) = T ⟨a.val, h⟩ := by
    intro a
    refine ⟨low_sub T a.2, ?_⟩
    have := congrFun hg ⟨a.val, low_sub T a.2⟩
    rw [glue_mem (S := S) (cutL n r T) (cutR n r T) _ a.2] at this
    exact this
  have eR : ∀ a : ↥(S \ low n r T), ∃ h : a.val ∈ S, embR n r (cutR n r T a) = T ⟨a.val, h⟩ := by
    intro a
    refine ⟨(mem_sdiff.1 a.2).1, ?_⟩
    have := congrFun hg ⟨a.val, (mem_sdiff.1 a.2).1⟩
    rw [glue_nmem (S := S) (cutL n r T) (cutR n r T) _ (mem_sdiff.1 a.2).2] at this
    exact this
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro a b hr hc
      obtain ⟨ha, ea⟩ := eL a; obtain ⟨hb, eb⟩ := eL b
      obtain ⟨h3, h4⟩ := hT.1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ hr hc
      rw [← ea, ← eb, eo_embL, eo_embL] at h3
      refine ⟨h3, fun he => ?_⟩
      have := h4 (by rw [← ea, ← eb, he])
      rw [← ea] at this; simpa [embL] using this
    · intro a b hr hc
      obtain ⟨ha, ea⟩ := eL a; obtain ⟨hb, eb⟩ := eL b
      obtain ⟨h3, h4⟩ := hT.2.1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ hr hc
      rw [← ea, ← eb, eo_embL, eo_embL] at h3
      refine ⟨h3, fun he => ?_⟩
      have := h4 (by rw [← ea, ← eb, he])
      rw [← ea] at this; simpa [embL] using this
    · intro a hd
      obtain ⟨ha, ea⟩ := eL a
      have := hT.2.2 ⟨a.val, ha⟩ hd
      rw [← ea] at this; simpa [embL] using this
  · refine ⟨?_, ?_, ?_⟩
    · intro a b hr hc
      obtain ⟨ha, ea⟩ := eR a; obtain ⟨hb, eb⟩ := eR b
      obtain ⟨h3, h4⟩ := hT.1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ hr hc
      rw [← ea, ← eb, eo_embR, eo_embR] at h3
      refine ⟨by omega, fun he => ?_⟩
      have := h4 (by rw [← ea, ← eb, he])
      rw [← ea] at this; simpa [embR] using this
    · intro a b hr hc
      obtain ⟨ha, ea⟩ := eR a; obtain ⟨hb, eb⟩ := eR b
      obtain ⟨h3, h4⟩ := hT.2.1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ hr hc
      rw [← ea, ← eb, eo_embR, eo_embR] at h3
      refine ⟨by omega, fun he => ?_⟩
      have := h4 (by rw [← ea, ← eb, he])
      rw [← ea] at this; simpa [embR] using this
    · intro a hd
      obtain ⟨ha, ea⟩ := eR a
      have := hT.2.2 ⟨a.val, ha⟩ hd
      rw [← ea] at this; simpa [embR] using this


lemma cnt_glue {S S1 : Finset Cell} (hS : S1 ⊆ S) (T1 : ↥S1 → Fin n × Bool)
    (T2 : ↥(S \ S1) → Fin r × Bool) :
    cnt (glue n r S S1 T1 T2) = Fin.append (cnt T1) (cnt T2) := by
  classical
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [Fin.append_left]
    unfold cnt
    symm
    refine Finset.card_bij (fun a _ => (⟨a.val, hS a.2⟩ : ↥S)) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      rw [glue_mem T1 T2 ⟨a.val, hS a.2⟩ a.2, ← ha]
      rfl
    · intro a _ b _ h
      exact Subtype.ext (congrArg Subtype.val h :)
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      have hb1 : b.val ∈ S1 := by
        by_contra hn
        rw [glue_nmem T1 T2 b hn] at hb
        have := congrArg Fin.val hb
        simp [embR] at this
        omega
      refine ⟨⟨b.val, hb1⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [glue_mem T1 T2 b hb1] at hb
      simp only [embL] at hb
      exact Fin.castAdd_injective _ _ hb
  · rw [Fin.append_right]
    unfold cnt
    symm
    refine Finset.card_bij (fun a _ => (⟨a.val, (mem_sdiff.1 a.2).1⟩ : ↥S)) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      rw [glue_nmem T1 T2 ⟨a.val, (mem_sdiff.1 a.2).1⟩ (mem_sdiff.1 a.2).2, ← ha]
      rfl
    · intro a _ b _ h
      exact Subtype.ext (congrArg Subtype.val h :)
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      have hb1 : b.val ∉ S1 := by
        intro hn
        rw [glue_mem T1 T2 b hn] at hb
        have := congrArg Fin.val hb
        simp [embL] at this
        omega
      refine ⟨⟨b.val, mem_sdiff.2 ⟨b.2, hb1⟩⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [glue_nmem T1 T2 b hb1] at hb
      simp only [embR] at hb
      exact Fin.natAdd_injective _ _ hb

lemma glue_inj {S S1 : Finset Cell} {T1 T1' : ↥S1 → Fin n × Bool}
    {T2 T2' : ↥(S \ S1) → Fin r × Bool} (hS : S1 ⊆ S)
    (h : glue n r S S1 T1 T2 = glue n r S S1 T1' T2') : T1 = T1' ∧ T2 = T2' := by
  constructor
  · funext a
    have := congrFun h ⟨a.val, hS a.2⟩
    rw [glue_mem (S := S) T1 T2 _ a.2, glue_mem (S := S) T1' T2' _ a.2] at this
    simp only [embL, Prod.mk.injEq] at this
    exact Prod.ext (Fin.castAdd_injective _ _ this.1) this.2
  · funext a
    have := congrFun h ⟨a.val, (mem_sdiff.1 a.2).1⟩
    rw [glue_nmem (S := S) T1 T2 _ (mem_sdiff.1 a.2).2,
      glue_nmem (S := S) T1' T2' _ (mem_sdiff.1 a.2).2] at this
    simp only [embR, Prod.mk.injEq] at this
    exact Prod.ext (Fin.natAdd_injective _ _ this.1) this.2

open Classical in
theorem split_sum {M : Type*} [AddCommMonoid M] (S : Finset Cell) (G : (Fin (n + r) → ℕ) → M) :
    ∑ T ∈ (univ : Finset (↥S → Fin (n + r) × Bool)).filter (fun T => TabG D T), G (cnt T) =
    ∑ S1 ∈ S.powerset.filter (fun S1 => Closed S S1),
      ∑ T1 ∈ (univ : Finset (↥S1 → Fin n × Bool)).filter (fun T => TabG D T),
      ∑ T2 ∈ (univ : Finset (↥(S \ S1) → Fin r × Bool)).filter (fun T => TabG D T),
        G (Fin.append (cnt T1) (cnt T2)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := low n r) (t := S.powerset.filter (fun S1 => Closed S S1))]
  · refine Finset.sum_congr rfl (fun S1 hS1 => ?_)
    have hsub : S1 ⊆ S := (mem_powerset.1 (mem_filter.1 hS1).1)
    have hcl : Closed S S1 := (mem_filter.1 hS1).2
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun p => glue n r S S1 p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨tab_glue hsub hcl hp.1 hp.2, low_glue hsub _ _⟩
    · intro p _ q _ h
      obtain ⟨h1, h2⟩ := glue_inj hsub h
      exact Prod.ext h1 h2
    · intro T hT
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hT
      obtain ⟨hT, hlow⟩ := hT
      subst hlow
      refine ⟨(cutL n r T, cutR n r T), ?_, glue_cut T⟩
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (tab_cut hT).1⟩,
        mem_filter.2 ⟨mem_univ _, (tab_cut hT).2⟩⟩
    · intro p _
      rw [cnt_glue hsub]
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    simp only [mem_filter, mem_powerset]
    exact ⟨low_sub T, low_closed hT⟩

end split2


end

section
open MvPolynomial Finset Equiv

noncomputable def Sg (r z : ℕ) (m : Fin r → ℕ) : ℤ := by
  classical
  exact ∑ ρ : Perm (Fin r), if (∀ k : Fin r, (ρ k : ℕ) + 1 = m k + k + if (k : ℕ) = 0 then z else 0)
    then (Perm.sign ρ : ℤ) else 0

lemma Sg_expand (r z : ℕ) (m : Fin (r + 1) → ℕ) : Sg (r + 1) z m =
    ∑ p : Fin (r + 1), ∑ e : Perm (Fin r),
      if (p : ℕ) + 1 = m 0 + z ∧ ∀ k : Fin r, ((swap 0 p (e k).succ : Fin (r + 1)) : ℕ) + 1 = m k.succ + k + 1
      then ((if p = 0 then 1 else -1) * (Perm.sign e : ℤ)) else 0 := by
  classical
  unfold Sg
  rw [← Fintype.sum_prod_type', ← (Perm.decomposeFin (n := r)).symm.sum_comp]
  refine Fintype.sum_congr _ _ (fun ⟨p, e⟩ => ?_)
  have hc : (∀ k : Fin (r + 1), ((Perm.decomposeFin.symm (p, e) k : Fin (r + 1)) : ℕ) + 1 =
      m k + k + if (k : ℕ) = 0 then z else 0) ↔
      ((p : ℕ) + 1 = m 0 + z ∧ ∀ k : Fin r, ((swap 0 p (e k).succ : Fin (r + 1)) : ℕ) + 1 =
        m k.succ + k + 1) := by
    rw [Fin.forall_fin_succ]
    simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ,
      Fin.val_zero, Fin.val_succ, add_zero, if_true, zero_add]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨by simpa using h0, fun k => ?_⟩
      have := h1 k; simp only [Nat.succ_ne_zero, if_false, add_zero] at this; omega
    · rintro ⟨h0, h1⟩
      refine ⟨by simpa using h0, fun k => ?_⟩
      have := h1 k; simp only [Nat.succ_ne_zero, if_false, add_zero]; omega
  simp only [hc, Perm.decomposeFin.symm_sign]
  split_ifs <;> simp_all


lemma swap_succ_apply {r : ℕ} (j x : Fin r) :
    (swap 0 j.succ x.succ : Fin (r + 1)) = if x = j then 0 else x.succ := by
  by_cases h : x = j
  · subst h; simp
  · rw [if_neg h, swap_apply_of_ne_of_ne (Fin.succ_ne_zero x) (fun e => h (Fin.succ_injective _ e))]

lemma swap_cond {r : ℕ} (m : Fin (r + 2) → ℕ) (j : Fin (r + 1)) (e : Perm (Fin (r + 1))) :
    (∀ k : Fin (r + 1), ((swap 0 j.succ (e k).succ : Fin (r + 2)) : ℕ) + 1 = m k.succ + k + 1) ↔
    (m 1 = 0 ∧ ∀ k : Fin (r + 1), (e k : ℕ) + 1 = m k.succ + k + if (k : ℕ) = 0 then (j : ℕ) + 1 else 0) := by
  simp only [swap_succ_apply]
  constructor
  · intro h
    have h0 := h (e.symm j)
    simp only [Equiv.apply_symm_apply, if_true, Fin.val_zero] at h0
    have hk0 : e.symm j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have he0 : e 0 = j := by rw [← hk0]; simp
    refine ⟨?_, fun k => ?_⟩
    · rw [hk0] at h0; simpa using h0
    · by_cases hk : k = 0
      · subst hk; rw [he0] at *; rw [hk0] at h0; simp at h0 ⊢; omega
      · have hne : e k ≠ j := fun hh => hk (by rw [← he0] at hh; exact e.injective hh)
        have := h k
        rw [if_neg hne] at this
        have hkv : (k : ℕ) ≠ 0 := fun hh => hk (Fin.ext hh)
        rw [if_neg hkv]; simp at this; omega
  · rintro ⟨h1, h⟩ k
    have h0 := h 0
    simp only [Fin.val_zero, if_true, add_zero] at h0
    have he0 : e 0 = j := Fin.ext (by
      have : m (Fin.succ 0) = 0 := h1
      omega)
    by_cases hk : k = 0
    · subst hk; rw [if_pos he0]; simpa using h1
    · have hne : e k ≠ j := fun hh => hk (by rw [← he0] at hh; exact e.injective hh)
      rw [if_neg hne]
      have := h k
      have hkv : (k : ℕ) ≠ 0 := fun hh => hk (Fin.ext hh)
      rw [if_neg hkv] at this; simp; omega

lemma Sg_a (r z : ℕ) (m : Fin (r + 1) → ℕ) (h : m 0 + z = 0) : Sg (r + 1) z m = 0 := by
  rw [Sg_expand]
  refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun e _ => ?_))
  rw [if_neg]; rintro ⟨h1, _⟩; omega

lemma Sg_b (r z : ℕ) (m : Fin (r + 1) → ℕ) (h : m 0 + z = 1) :
    Sg (r + 1) z m = Sg r 0 (Fin.tail m) := by
  classical
  rw [Sg_expand, Finset.sum_eq_single (0 : Fin (r + 1))]
  · unfold Sg
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [swap_self, Equiv.refl_apply, Fin.val_succ, Fin.val_zero, if_true, one_mul, Fin.tail]
    congr 1
    apply propext
    constructor
    · rintro ⟨_, h2⟩ k; have := h2 k; split_ifs <;> omega
    · intro h2; refine ⟨by omega, fun k => ?_⟩; have := h2 k; split_ifs at this <;> omega
  · intro p _ hp
    refine Finset.sum_eq_zero (fun e _ => ?_)
    rw [if_neg]; rintro ⟨h1, _⟩
    apply hp; ext; simp only [Fin.val_zero]; omega
  · simp

lemma Sg_c (z : ℕ) (m : Fin 1 → ℕ) (h : 2 ≤ m 0 + z) : Sg 1 z m = 0 := by
  rw [Sg_expand]
  refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun e _ => ?_))
  rw [if_neg]; rintro ⟨h1, _⟩; have := p.2; omega

lemma Sg_d (r z : ℕ) (m : Fin (r + 2) → ℕ) (h : 2 ≤ m 0 + z) :
    Sg (r + 2) z m = if m 1 = 0 then -Sg (r + 1) (m 0 + z - 1) (Fin.tail m) else 0 := by
  classical
  rw [Sg_expand]
  by_cases hq : m 0 + z - 2 < r + 1
  · set j : Fin (r + 1) := ⟨m 0 + z - 2, hq⟩ with hj
    rw [Finset.sum_eq_single j.succ]
    · have hjs : j.succ ≠ 0 := Fin.succ_ne_zero j
      simp only [hjs, if_false]
      have e1 : ∀ e : Perm (Fin (r + 1)),
          (((j.succ : Fin (r + 2)) : ℕ) + 1 = m 0 + z ∧ ∀ k : Fin (r + 1),
            ((swap 0 j.succ (e k).succ : Fin (r + 2)) : ℕ) + 1 = m k.succ + k + 1) ↔
          (m 1 = 0 ∧ ∀ k : Fin (r + 1), (e k : ℕ) + 1 = Fin.tail m k + k +
            if (k : ℕ) = 0 then (j : ℕ) + 1 else 0) := by
        intro e
        rw [swap_cond]
        simp only [Fin.val_succ, hj, Fin.tail]
        constructor
        · rintro ⟨_, h2⟩; exact h2
        · intro h2; exact ⟨by omega, h2⟩
      simp only [e1]
      split_ifs with hm
      · unfold Sg
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have : (j : ℕ) + 1 = m 0 + z - 1 := by simp [hj]; omega
        simp only [hm, true_and, this]
        split_ifs <;> simp only [neg_one_mul, neg_zero]
      · simp [hm]
    · intro p _ hp
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [if_neg]; rintro ⟨h1, _⟩
      exact hp (Fin.ext (by simp [hj]; omega))
    · simp
  · have hz : ∀ p : Fin (r + 2), ∀ e : Perm (Fin (r + 1)), ¬ ((p : ℕ) + 1 = m 0 + z ∧
        ∀ k : Fin (r + 1), ((swap 0 p (e k).succ : Fin (r + 2)) : ℕ) + 1 = m k.succ + k + 1) := by
      rintro p e ⟨h1, _⟩; have := p.2; omega
    simp only [hz, if_false, Finset.sum_const_zero]
    have : Sg (r + 1) (m 0 + z - 1) (Fin.tail m) = 0 := by
      unfold Sg
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [if_neg]
      intro hc
      have := hc 0
      have := (e 0).2
      simp at *; omega
    simp [this]


def H : ℕ → List ℕ → ℤ
  | 0, [] => 1
  | _ + 1, [] => 0
  | 0, k :: l => if k = 0 then 0 else (-1) ^ (k - 1) * H (k - 1) l
  | z + 1, k :: l => if k = 0 then H z l else 0

lemma Sg_shift (r z z' : ℕ) (m m' : Fin (r + 1) → ℕ) (h0 : m 0 + z = m' 0 + z')
    (ht : ∀ k : Fin r, m k.succ = m' k.succ) : Sg (r + 1) z m = Sg (r + 1) z' m' := by
  classical
  unfold Sg
  refine Finset.sum_congr rfl (fun ρ _ => ?_)
  congr 1
  apply propext
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false, add_zero, ht]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma Sg_zero (m : Fin 0 → ℕ) : Sg 0 0 m = 1 := by
  classical
  unfold Sg
  rw [Fintype.sum_subsingleton _ 1]
  simp

lemma Sg_P_of_Q (r : ℕ)
    (hQ : ∀ (m : Fin r → ℕ) (z : ℕ), Sg (r + 1) (z + 1) (Fin.cons 0 m) = (-1) ^ z * H z (List.ofFn m))
    (m : Fin (r + 1) → ℕ) : Sg (r + 1) 0 m = H 0 (List.ofFn m) := by
  rw [List.ofFn_succ]
  rcases hm : m 0 with _ | a
  · rw [Sg_a r 0 m (by omega)]; simp [H]
  · rw [Sg_shift r 0 (a + 1) m (Fin.cons 0 (Fin.tail m)) (by simp [hm]) (fun k => by simp [Fin.tail]),
      hQ]
    simp [H]
    rfl

lemma Sg_Q (r : ℕ) : ∀ (m : Fin r → ℕ) (z : ℕ),
    Sg (r + 1) (z + 1) (Fin.cons 0 m) = (-1) ^ z * H z (List.ofFn m) := by
  induction r with
  | zero =>
    intro m z
    rcases z with _ | z
    · rw [Sg_b 0 1 _ (by simp), Sg_zero]; simp [H]
    · rw [Sg_c _ _ (by simp)]; simp [H]
  | succ r ih =>
    intro m z
    rcases z with _ | z
    · rw [Sg_b (r + 1) 1 _ (by simp)]
      simp only [Fin.tail_cons, pow_zero, one_mul]
      exact Sg_P_of_Q r ih m
    · rw [Sg_d r (z + 1 + 1) _ (by simp)]
      have h1 : (Fin.cons 0 m : Fin (r + 2) → ℕ) 1 = m 0 := rfl
      rw [h1, Fin.tail_cons, List.ofFn_succ]
      by_cases hm : m 0 = 0
      · rw [if_pos hm]
        have : m = Fin.cons 0 (Fin.tail m) := by rw [← hm, Fin.cons_self_tail]
        rw [this]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have := ih (Fin.tail m) z
        simp only [Nat.zero_add, Nat.add_sub_cancel] at this ⊢
        rw [this]
        simp only [H, if_true]
        ring_nf
      · rw [if_neg hm]; simp [H, hm]

lemma Sg_eq_H (r : ℕ) (m : Fin r → ℕ) : Sg r 0 m = H 0 (List.ofFn m) := by
  cases r with
  | zero => rw [Sg_zero]; simp [H]
  | succ r => exact Sg_P_of_Q r (Sg_Q r) m


section coeffV
variable (R : Type*) [CommRing R]

noncomputable def Vd (r : ℕ) : MvPolynomial (Fin r) R :=
  ∏ i : Fin r, ∏ j ∈ univ.filter (i < ·), (X i - X j)

lemma Vd_eq_det (r : ℕ) : Vd R r = Matrix.det (Matrix.vandermonde (fun i => (X (Fin.rev i) : MvPolynomial (Fin r) R))) := by
  classical
  rw [Matrix.det_vandermonde, Vd]
  have key : ∀ f : Fin r → Fin r → MvPolynomial (Fin r) R,
      ∏ i : Fin r, ∏ j ∈ univ.filter (i < ·), f i j =
      ∏ p : Fin r × Fin r, if p.1 < p.2 then f p.1 p.2 else 1 := by
    intro f
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Finset.prod_filter]
  have key2 : ∀ i : Fin r, Ioi i = univ.filter (i < ·) := fun i => (Finset.filter_lt_eq_Ioi).symm
  simp_rw [key2]
  rw [key, key]
  refine Fintype.prod_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)) _ _ ?_
  rintro ⟨i, j⟩
  simp [Fin.rev_lt_rev]

lemma prodX_eq_monomial {r : ℕ} (x : Fin r → ℕ) :
    ∏ k : Fin r, (X k : MvPolynomial (Fin r) R) ^ x k =
      monomial (Finsupp.equivFunOnFinite.symm x) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

theorem coeff_Vd (r : ℕ) (m : Fin r → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin r => r - i.val))
      (Vd R r * ∏ k : Fin r, (X k : MvPolynomial (Fin r) R) ^ m k) = ((Sg r 0 m : ℤ) : R) := by
  classical
  rw [Vd_eq_det, Matrix.det_apply, Finset.sum_mul, coeff_sum]
  have e1 : ∀ σ : Perm (Fin r), (Perm.sign σ • ∏ i, Matrix.vandermonde
      (fun i => (X (Fin.rev i) : MvPolynomial (Fin r) R)) (σ i) i) * ∏ k, X k ^ m k =
      ((Perm.sign σ : ℤ) : R) • monomial (Finsupp.equivFunOnFinite.symm
        (fun k => (σ.symm (Fin.rev k) : ℕ) + m k)) 1 := by
    intro σ
    have h1 : ∏ i, Matrix.vandermonde (fun i => (X (Fin.rev i) : MvPolynomial (Fin r) R)) (σ i) i
        = ∏ k : Fin r, (X k : MvPolynomial (Fin r) R) ^ (σ.symm (Fin.rev k) : ℕ) := by
      refine Fintype.prod_equiv (σ.trans Fin.revPerm) _ _ (fun i => ?_)
      simp [Matrix.vandermonde_apply]
    rw [h1, Units.smul_def, smul_mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [← pow_add]
    rw [prodX_eq_monomial, ← Int.cast_smul_eq_zsmul R]
  simp_rw [e1, coeff_smul, coeff_monomial]
  unfold Sg
  push_cast
  refine Fintype.sum_equiv
    { toFun := fun σ => Fin.revPerm * σ⁻¹ * Fin.revPerm
      invFun := fun σ => Fin.revPerm * σ⁻¹ * Fin.revPerm
      left_inv := fun σ => by ext x; simp [Perm.mul_apply]
      right_inv := fun σ => by ext x; simp [Perm.mul_apply] } _ _ (fun σ => ?_)
  simp only [Equiv.coe_fn_mk]
  have hs : Perm.sign (Fin.revPerm * σ⁻¹ * Fin.revPerm : Perm (Fin r)) = Perm.sign σ := by
    rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv]
    rw [mul_comm, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [hs]
  have hc : (Finsupp.equivFunOnFinite.symm (fun k => (σ.symm (Fin.rev k) : ℕ) + m k) =
      Finsupp.equivFunOnFinite.symm (fun i : Fin r => r - i.val)) ↔
      ∀ k : Fin r, ((Fin.revPerm * σ⁻¹ * Fin.revPerm : Perm (Fin r)) k : ℕ) + 1 =
        m k + k + if (k : ℕ) = 0 then 0 else 0 := by
    rw [Equiv.apply_eq_iff_eq, funext_iff]
    refine forall_congr' (fun k => ?_)
    simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev, Perm.inv_def, ite_self, add_zero]
    have := (σ.symm (Fin.rev k)).2
    have := k.2
    omega
  by_cases h : ∀ k : Fin r, ((Fin.revPerm * σ⁻¹ * Fin.revPerm : Perm (Fin r)) k : ℕ) + 1 =
        m k + k + if (k : ℕ) = 0 then 0 else 0
  · rw [if_pos (hc.2 h), if_pos h]; simp
  · rw [if_neg (fun hh => h (hc.1 hh)), if_neg h]; simp

end coeffV


end

section
open MvPolynomial Finset OMA.S_mo_337891

section partC
variable (D : Cell → Prop)
open Classical

open Classical in
noncomputable def tabset (S : Finset Cell) (n : ℕ) : Finset (↥S → Fin n × Bool) :=
  univ.filter (fun T => TabG D T)

noncomputable def wt (S : Finset Cell) : ℕ := (tabset D S 1).card

noncomputable def Dz (z : ℕ) (S : Finset Cell) (r : ℕ) : ℤ :=
  ∑ T ∈ tabset D S r, H z (List.ofFn (cnt T))

lemma mem_tabset {S : Finset Cell} {n : ℕ} (T : ↥S → Fin n × Bool) :
    T ∈ tabset D S n ↔ TabG D T := by
  classical
  unfold tabset; simp

lemma tabset_empty (n : ℕ) : (tabset D ∅ n).card = 1 := by
  classical
  have : tabset D ∅ n = univ := by
    ext T
    rw [mem_tabset]
    simp only [mem_univ, iff_true]
    refine ⟨fun a => (Finset.notMem_empty a.val a.2).elim, fun a => (Finset.notMem_empty a.val a.2).elim,
      fun a => (Finset.notMem_empty a.val a.2).elim⟩
  rw [this, card_univ, Fintype.card_eq_one_iff]
  exact ⟨fun a => (Finset.notMem_empty a.val a.2).elim,
    fun T => funext (fun a => (Finset.notMem_empty a.val a.2).elim)⟩

lemma wt_empty : wt D ∅ = 1 := tabset_empty D 1

lemma cnt_one {S : Finset Cell} (T : ↥S → Fin 1 × Bool) : cnt T 0 = S.card := by
  classical
  unfold cnt
  rw [Finset.filter_true_of_mem (fun a _ => Subsingleton.elim _ _), card_univ, Fintype.card_coe]
  
lemma ofFn_append_cnt {S1 S2 : Finset Cell} {r : ℕ} (T1 : ↥S1 → Fin 1 × Bool)
    (T2 : ↥S2 → Fin r × Bool) :
    List.ofFn (Fin.append (cnt T1) (cnt T2)) = S1.card :: List.ofFn (cnt T2) := by
  rw [List.ofFn_fin_append]
  simp [cnt_one]

lemma Dz_split (z : ℕ) (B : Finset Cell) (r : ℕ) :
    Dz D z B (1 + r) = ∑ B1 ∈ B.powerset.filter (fun B1 => Closed B B1),
      (wt D B1 : ℤ) * ∑ T2 ∈ tabset D (B \ B1) r, H z (B1.card :: List.ofFn (cnt T2)) := by
  classical
  unfold Dz
  unfold tabset
  rw [split_sum (D := D) (n := 1) (r := r) B (fun m => H z (List.ofFn m))]
  refine Finset.sum_congr rfl (fun B1 _ => ?_)
  simp_rw [ofFn_append_cnt]
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

lemma Dz_zero_succ (B : Finset Cell) (r : ℕ) :
    Dz D 0 B (1 + r) = ∑ B1 ∈ B.powerset.filter (fun B1 => Closed B B1),
      (wt D B1 : ℤ) * (if B1.card = 0 then 0 else
        (-1) ^ (B1.card - 1) * Dz D (B1.card - 1) (B \ B1) r) := by
  rw [Dz_split]
  refine Finset.sum_congr rfl (fun B1 _ => ?_)
  congr 1
  split_ifs with h
  · simp [H, h]
  · simp only [H, h, if_false]
    rw [Dz, Finset.mul_sum]

lemma Dz_succ_succ (z : ℕ) (B : Finset Cell) (r : ℕ) :
    Dz D (z + 1) B (1 + r) = Dz D z B r := by
  classical
  rw [Dz_split, Finset.sum_eq_single (∅ : Finset Cell)]
  · simp only [wt_empty, card_empty, Nat.cast_one, one_mul, H, if_true]
    show (fun S => ∑ T2 ∈ tabset D S r, H z (List.ofFn (cnt T2))) (B \ ∅) = Dz D z B r
    rw [sdiff_empty]; rfl
  · intro B1 _ hB1
    have : B1.card ≠ 0 := fun h => hB1 (card_eq_zero.1 h)
    simp [H, this]
  · intro h
    exact absurd (mem_filter.2 ⟨empty_mem_powerset B, (show Closed B ∅ from fun a ha => absurd ha (Finset.notMem_empty a))⟩) h

lemma Dz_zero_r (z : ℕ) (B : Finset Cell) :
    Dz D z B 0 = if B = ∅ then (if z = 0 then 1 else 0) else 0 := by
  classical
  by_cases hB : B = ∅
  · subst hB
    rw [if_pos rfl, Dz]
    have : ∀ T ∈ tabset D ∅ 0, H z (List.ofFn (cnt T)) = if z = 0 then 1 else 0 := by
      intro T _
      rcases z with _ | z <;> simp [H]
    rw [Finset.sum_congr rfl this, Finset.sum_const, tabset_empty]
    simp
  · rw [if_neg hB, Dz]
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hB
    refine Finset.sum_eq_zero (fun T _ => (T ⟨b, hb⟩).1.elim0)

lemma Dz_shift (B : Finset Cell) : ∀ z r : ℕ,
    Dz D z B r = if z ≤ r then Dz D 0 B (r - z) else 0 := by
  intro z
  induction z with
  | zero => intro r; simp
  | succ z ih =>
    intro r
    rcases r with _ | r
    · rw [Dz_zero_r]; simp
    · rw [show r + 1 = 1 + r by omega, Dz_succ_succ, ih]
      by_cases h : z ≤ r
      · rw [if_pos h, if_pos (by omega)]; congr 1; omega
      · rw [if_neg h, if_neg (by omega)]

theorem Dz_main
    (hcanc : ∀ B : Finset Cell, B.Nonempty →
      ∑ B1 ∈ B.powerset.filter (fun B1 => Closed B B1),
        (-1 : ℤ) ^ B1.card * (wt D B1 : ℤ) * (wt D (B \ B1) : ℤ) = 0) :
    ∀ r (B : Finset Cell), Dz D 0 B r = if B.card = r then (wt D B : ℤ) else 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro B
  rcases r with _ | r
  · rw [Dz_zero_r]
    by_cases hB : B = ∅
    · subst hB; simp [wt_empty]
    · rw [if_neg hB, if_neg (fun h => hB (card_eq_zero.1 h))]
  · rw [show r + 1 = 1 + r by omega, Dz_zero_succ]
    have step : ∀ B1 ∈ B.powerset.filter (fun B1 => Closed B B1),
        (wt D B1 : ℤ) * (if B1.card = 0 then 0 else
          (-1) ^ (B1.card - 1) * Dz D (B1.card - 1) (B \ B1) r) =
        if B.card = 1 + r then
          (-((-1 : ℤ) ^ B1.card * (wt D B1 : ℤ) * (wt D (B \ B1) : ℤ)) +
            if B1 = ∅ then (wt D B : ℤ) else 0) else 0 := by
      intro B1 hB1
      have hsub : B1 ⊆ B := mem_powerset.1 (mem_filter.1 hB1).1
      have hcd : (B \ B1).card = B.card - B1.card := card_sdiff_of_subset hsub
      have hle : B1.card ≤ B.card := card_le_card hsub
      by_cases h0 : B1.card = 0
      · have he : B1 = ∅ := card_eq_zero.1 h0
        subst he
        simp [wt_empty]
      · have hne : B1 ≠ ∅ := fun h => h0 (by simp [h])
        rw [if_neg h0, if_neg hne, add_zero, Dz_shift]
        by_cases hr : B1.card - 1 ≤ r
        · rw [if_pos hr, ih (r - (B1.card - 1)) (by omega)]
          by_cases hc : B.card = 1 + r
          · rw [if_pos hc, if_pos (by omega)]
            obtain ⟨k, hk⟩ : ∃ k, B1.card = k + 1 := ⟨B1.card - 1, by omega⟩
            rw [hk, pow_succ]; simp; ring
          · rw [if_neg hc, if_neg (by omega)]; simp
        · rw [if_neg hr, if_neg (by omega)]; simp
    rw [Finset.sum_congr rfl step]
    by_cases hc : B.card = 1 + r
    · simp only [if_pos hc]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hcanc B (card_pos.1 (by omega)),
        Finset.sum_ite_eq']
      rw [if_pos (mem_filter.2 ⟨empty_mem_powerset B, (show Closed B ∅ from fun a ha => absurd ha (Finset.notMem_empty a))⟩)]
      simp
    · simp only [if_neg hc, Finset.sum_const_zero]

end partC

end

section
open MvPolynomial Finset OMA.S_mo_337891

section partC2
open Classical

def D0 (c : Cell) : Prop := c.2 = 0

def GoodL (D : Cell → Prop) {S : Finset Cell} (L : ↥S → ℕ) : Prop :=
  (∀ a b : ↥S, a.val.1 = b.val.1 → a.val.2 < b.val.2 → L a ≤ L b ∧ (L a = L b → L a % 2 = 1)) ∧
  (∀ a b : ↥S, a.val.1 < b.val.1 → a.val.1 + a.val.2 = b.val.1 + b.val.2 →
    L a ≤ L b ∧ (L a = L b → L a % 2 = 0)) ∧
  (∀ a : ↥S, D a.val → L a % 2 = 1)

lemma eo_false_iff {n : ℕ} (x : Fin n × Bool) : x.2 = false ↔ entryOrder x % 2 = 1 := by
  obtain ⟨i, b⟩ := x; cases b <;> simp [entryOrder] <;> omega

lemma eo_true_iff {n : ℕ} (x : Fin n × Bool) : x.2 = true ↔ entryOrder x % 2 = 0 := by
  obtain ⟨i, b⟩ := x; cases b <;> simp [entryOrder] <;> omega

lemma tabG_iff_good (D : Cell → Prop) {S : Finset Cell} {n : ℕ} (T : ↥S → Fin n × Bool) :
    TabG D T ↔ GoodL D (fun a => entryOrder (T a)) := by
  unfold TabG GoodL
  simp only [entryOrder_inj, ← eo_false_iff, ← eo_true_iff]

lemma good_update {D : Cell → Prop} {S : Finset Cell} {L : ↥S → ℕ} (hL : GoodL D L) (z : ↥S)
    (v : ℕ)
    (hr1 : ∀ a : ↥S, a.val.1 = z.val.1 → a.val.2 < z.val.2 → L a ≤ v ∧ (L a = v → L a % 2 = 1))
    (hr2 : ∀ b : ↥S, z.val.1 = b.val.1 → z.val.2 < b.val.2 → v ≤ L b ∧ (v = L b → v % 2 = 1))
    (hc1 : ∀ a : ↥S, a.val.1 < z.val.1 → a.val.1 + a.val.2 = z.val.1 + z.val.2 →
      L a ≤ v ∧ (L a = v → L a % 2 = 0))
    (hc2 : ∀ b : ↥S, z.val.1 < b.val.1 → z.val.1 + z.val.2 = b.val.1 + b.val.2 →
      v ≤ L b ∧ (v = L b → v % 2 = 0))
    (hd : D z.val → v % 2 = 1) :
    GoodL D (fun a => if a = z then v else L a) := by
  refine ⟨fun a b h1 h2 => ?_, fun a b h1 h2 => ?_, fun a h => ?_⟩
  · by_cases ha : a = z <;> by_cases hb : b = z
    · subst ha; subst hb; omega
    · subst ha; simp only [if_true, if_neg hb]; exact hr2 b h1 h2
    · subst hb; simp only [if_true, if_neg ha]; exact hr1 a h1 h2
    · simp only [if_neg ha, if_neg hb]; exact hL.1 a b h1 h2
  · by_cases ha : a = z <;> by_cases hb : b = z
    · subst ha; subst hb; omega
    · subst ha; simp only [if_true, if_neg hb]; exact hc2 b h1 h2
    · subst hb; simp only [if_true, if_neg ha]; exact hc1 a h1 h2
    · simp only [if_neg ha, if_neg hb]; exact hL.2.1 a b h1 h2
  · by_cases ha : a = z
    · subst ha; simp only [if_true]; exact hd h
    · simp only [if_neg ha]; exact hL.2.2 a h

def ofLev (l : ℕ) : Fin (1 + 1) × Bool := (if l < 2 then 0 else 1, decide (l % 2 = 0))

lemma eo_ofLev (l : ℕ) (h : l < 4) : entryOrder (ofLev l) = l := by
  interval_cases l <;> decide

lemma ofLev_eo (x : Fin (1 + 1) × Bool) : ofLev (entryOrder x) = x := by
  revert x; decide

lemma eo_lt4 (x : Fin (1 + 1) × Bool) : entryOrder x < 4 := by
  revert x; decide

lemma letter0_iff (x : Fin (1 + 1) × Bool) : x.1 = 0 ↔ entryOrder x < 2 := by
  revert x; decide

noncomputable def flipAt {S : Finset Cell} (T : ↥S → Fin (1 + 1) × Bool) (z : Cell)
    (τ : ℕ → ℕ) : ↥S → Fin (1 + 1) × Bool :=
  fun a => if a.val = z then ofLev (τ (entryOrder (T a))) else T a

def t12 (l : ℕ) : ℕ := if l = 1 then 2 else if l = 2 then 1 else l
def t03 (l : ℕ) : ℕ := if l = 0 then 3 else if l = 3 then 0 else l
def t13 (l : ℕ) : ℕ := if l = 1 then 3 else if l = 3 then 1 else l

lemma t12_lt (l : ℕ) (h : l < 4) : t12 l < 4 := by unfold t12; split_ifs <;> omega
lemma t03_lt (l : ℕ) (h : l < 4) : t03 l < 4 := by unfold t03; split_ifs <;> omega
lemma t13_lt (l : ℕ) (h : l < 4) : t13 l < 4 := by unfold t13; split_ifs <;> omega
lemma t12_t12 (l : ℕ) : t12 (t12 l) = l := by unfold t12; split_ifs <;> omega
lemma t03_t03 (l : ℕ) : t03 (t03 l) = l := by
  unfold t03; by_cases h1 : l = 0 <;> by_cases h3 : l = 3 <;> simp [h1, h3]
lemma t13_t13 (l : ℕ) : t13 (t13 l) = l := by
  unfold t13; by_cases h1 : l = 1 <;> by_cases h3 : l = 3 <;> simp [h1, h3]

lemma eo_flipAt {S : Finset Cell} (T : ↥S → Fin (1 + 1) × Bool) (z : ↥S) (τ : ℕ → ℕ)
    (hτ : ∀ l < 4, τ l < 4) :
    (fun a => entryOrder (flipAt T z.val τ a)) =
      (fun a => if a = z then τ (entryOrder (T z)) else entryOrder (T a)) := by
  funext a
  unfold flipAt
  by_cases h : a = z
  · subst h; simp [eo_ofLev _ (hτ _ (eo_lt4 _))]
  · have : a.val ≠ z.val := fun e => h (Subtype.ext e)
    simp [h, this]

lemma flipAt_flipAt {S : Finset Cell} (T : ↥S → Fin (1 + 1) × Bool) (z : Cell) (τ : ℕ → ℕ)
    (hτ : ∀ l < 4, τ l < 4) (hinv : ∀ l, τ (τ l) = l) :
    flipAt (flipAt T z τ) z τ = T := by
  funext a
  unfold flipAt
  by_cases h : a.val = z
  · simp only [h, if_true]
    rw [eo_ofLev _ (hτ _ (eo_lt4 _)), hinv, ofLev_eo]
  · simp [h]

noncomputable def Mset (B : Finset Cell) (T : ↥B → Fin (1 + 1) × Bool) : Finset Cell :=
  B.filter (fun c => ∃ h : c ∈ B,
    (entryOrder (T ⟨c, h⟩) = 1 ∨ entryOrder (T ⟨c, h⟩) = 2) ∧ c.2 ≠ 0)

lemma mem_Mset' {B : Finset Cell} (T : ↥B → Fin (1 + 1) × Bool) (a : ↥B) :
    a.val ∈ Mset B T ↔ (entryOrder (T a) = 1 ∨ entryOrder (T a) = 2) ∧ a.val.2 ≠ 0 := by
  unfold Mset
  rw [mem_filter]
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h; exact ⟨a.2, a.2, h⟩

noncomputable def rowMin (M : Finset Cell) (h : M.Nonempty) : ℕ := (M.image Prod.fst).min' (h.image _)

lemma rowMin_ne (M : Finset Cell) (h : M.Nonempty) :
    (M.filter (fun c => c.1 = rowMin M h)).Nonempty := by
  obtain ⟨c, hc, hc1⟩ := mem_image.1 ((M.image Prod.fst).min'_mem (h.image _))
  exact ⟨c, mem_filter.2 ⟨hc, hc1⟩⟩

noncomputable def pickTR (M : Finset Cell) (h : M.Nonempty) : Cell :=
  (rowMin M h, ((M.filter (fun c => c.1 = rowMin M h)).image Prod.snd).max' ((rowMin_ne M h).image _))

lemma pickTR_spec (M : Finset Cell) (h : M.Nonempty) :
    pickTR M h ∈ M ∧ (∀ c ∈ M, (pickTR M h).1 ≤ c.1) ∧
      (∀ c ∈ M, c.1 = (pickTR M h).1 → c.2 ≤ (pickTR M h).2) := by
  refine ⟨?_, fun c hc => ?_, fun c hc hc1 => ?_⟩
  · obtain ⟨c, hc, hc2⟩ := mem_image.1 (Finset.max'_mem
      ((M.filter (fun c => c.1 = rowMin M h)).image Prod.snd) ((rowMin_ne M h).image _))
    rw [mem_filter] at hc
    unfold pickTR
    rw [← hc2, ← hc.2]
    exact hc.1
  · exact min'_le _ _ (mem_image_of_mem _ hc)
  · exact le_max' _ _ (mem_image_of_mem _ (mem_filter.2 ⟨hc, hc1⟩))

noncomputable def rowMax (B : Finset Cell) (h : B.Nonempty) : ℕ := (B.image Prod.fst).max' (h.image _)

lemma rowMax_ne (B : Finset Cell) (h : B.Nonempty) :
    (B.filter (fun c => c.1 = rowMax B h)).Nonempty := by
  obtain ⟨c, hc, hc1⟩ := mem_image.1 ((B.image Prod.fst).max'_mem (h.image _))
  exact ⟨c, mem_filter.2 ⟨hc, hc1⟩⟩

noncomputable def pickBL (B : Finset Cell) (h : B.Nonempty) : Cell :=
  (rowMax B h, ((B.filter (fun c => c.1 = rowMax B h)).image Prod.snd).min' ((rowMax_ne B h).image _))

lemma pickBL_spec (B : Finset Cell) (h : B.Nonempty) :
    pickBL B h ∈ B ∧ (∀ c ∈ B, c.1 ≤ (pickBL B h).1) ∧
      (∀ c ∈ B, c.1 = (pickBL B h).1 → (pickBL B h).2 ≤ c.2) := by
  refine ⟨?_, fun c hc => ?_, fun c hc hc1 => ?_⟩
  · obtain ⟨c, hc, hc2⟩ := mem_image.1 (Finset.min'_mem
      ((B.filter (fun c => c.1 = rowMax B h)).image Prod.snd) ((rowMax_ne B h).image _))
    rw [mem_filter] at hc
    unfold pickBL
    rw [← hc2, ← hc.2]
    exact hc.1
  · exact le_max' _ _ (mem_image_of_mem _ hc)
  · exact min'_le _ _ (mem_image_of_mem _ (mem_filter.2 ⟨hc, hc1⟩))

lemma pickTR_congr {M M' : Finset Cell} (e : M = M') (h : M.Nonempty) (h' : M'.Nonempty) :
    pickTR M h = pickTR M' h' := by subst e; rfl

noncomputable def iota (B : Finset Cell) (T : ↥B → Fin (1 + 1) × Bool) : ↥B → Fin (1 + 1) × Bool :=
  if h : (Mset B T).Nonempty then flipAt T (pickTR _ h) t12
  else if hB : B.Nonempty then
    flipAt T (pickBL B hB) (if (pickBL B hB).2 = 0 then t13 else t03)
  else T

noncomputable def sg {B : Finset Cell} (T : ↥B → Fin (1 + 1) × Bool) : ℤ :=
  ∏ a, if (T a).1 = 0 then (-1 : ℤ) else 1

lemma sg_flip {B : Finset Cell} (T : ↥B → Fin (1 + 1) × Bool) (z : ↥B) (τ : ℕ → ℕ)
    (hτ : ∀ l < 4, τ l < 4) (hch : τ (entryOrder (T z)) < 2 ↔ ¬ entryOrder (T z) < 2) :
    sg (flipAt T z.val τ) = - sg T := by
  unfold sg
  rw [← Finset.mul_prod_erase univ _ (mem_univ z), ← Finset.mul_prod_erase univ _ (mem_univ z)]
  have hrest : ∏ a ∈ univ.erase z, (if (flipAt T z.val τ a).1 = 0 then (-1 : ℤ) else 1) =
      ∏ a ∈ univ.erase z, (if (T a).1 = 0 then (-1 : ℤ) else 1) := by
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have : a.val ≠ z.val := fun e => (mem_erase.1 ha).1 (Subtype.ext e)
    simp [flipAt, this]
  rw [hrest]
  have hz : (flipAt T z.val τ z).1 = 0 ↔ ¬ (T z).1 = 0 := by
    rw [letter0_iff, letter0_iff]
    unfold flipAt
    simp only [if_true]
    rw [eo_ofLev _ (hτ _ (eo_lt4 _))]
    exact hch
  by_cases h : (T z).1 = 0
  · rw [if_neg (fun hh => (hz.1 hh) h), if_pos h]; ring
  · rw [if_pos (hz.2 h), if_neg h]; ring

end partC2

end

section
open MvPolynomial Finset OMA.S_mo_337891

section partC3
open Classical

lemma tg_row {D : Cell → Prop} {S : Finset Cell} {n : ℕ} {T : ↥S → Fin n × Bool} (hT : TabG D T)
    (a b : ↥S) (h1 : a.val.1 = b.val.1) (h2 : a.val.2 < b.val.2) :
    entryOrder (T a) ≤ entryOrder (T b) ∧
      (entryOrder (T a) = entryOrder (T b) → entryOrder (T a) % 2 = 1) :=
  ((tabG_iff_good D T).1 hT).1 a b h1 h2

lemma tg_col {D : Cell → Prop} {S : Finset Cell} {n : ℕ} {T : ↥S → Fin n × Bool} (hT : TabG D T)
    (a b : ↥S) (h1 : a.val.1 < b.val.1) (h2 : a.val.1 + a.val.2 = b.val.1 + b.val.2) :
    entryOrder (T a) ≤ entryOrder (T b) ∧
      (entryOrder (T a) = entryOrder (T b) → entryOrder (T a) % 2 = 0) :=
  ((tabG_iff_good D T).1 hT).2.1 a b h1 h2

lemma tg_diag {D : Cell → Prop} {S : Finset Cell} {n : ℕ} {T : ↥S → Fin n × Bool} (hT : TabG D T)
    (a : ↥S) (h : D a.val) : entryOrder (T a) % 2 = 1 :=
  ((tabG_iff_good D T).1 hT).2.2 a h

lemma notM {B : Finset Cell} (T : ↥B → Fin (1 + 1) × Bool) (a : ↥B) (ha : a.val ∉ Mset B T)
    (ha2 : a.val.2 ≠ 0) : entryOrder (T a) = 0 ∨ entryOrder (T a) = 3 := by
  have := eo_lt4 (T a)
  rw [mem_Mset'] at ha
  by_contra hc
  exact ha ⟨by omega, ha2⟩

lemma iota_case1 {B : Finset Cell} {T : ↥B → Fin (1 + 1) × Bool} (hT : TabG D0 T)
    (h : (Mset B T).Nonempty) :
    TabG D0 (iota B T) ∧ iota B (iota B T) = T ∧ sg (iota B T) = - sg T := by
  obtain ⟨hzM, hmin, hmax⟩ := pickTR_spec _ h
  have hzB : pickTR _ h ∈ B := (mem_filter.1 hzM).1
  set zz : ↥B := ⟨pickTR _ h, hzB⟩ with hzzdef
  have hzv : zz.val = pickTR _ h := rfl
  rw [← hzv] at hmin hmax
  have hzz := (mem_Mset' T zz).1 hzM
  have hi : iota B T = flipAt T zz.val t12 := by unfold iota; rw [dif_pos h]
  have hL := (tabG_iff_good D0 T).1 hT
  have hlz := eo_lt4 (T zz)
  have heo := eo_flipAt T zz t12 t12_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [hi, tabG_iff_good, heo]
    refine good_update hL zz _ ?_ ?_ ?_ ?_ ?_
    · intro a h1 h2
      have := tg_row hT a zz h1 h2
      unfold t12; split_ifs <;> omega
    · intro b h1 h2
      have := tg_row hT zz b h1 h2
      have hbn : b.val ∉ Mset B T := fun hb => by have := hmax _ hb (h1.symm); omega
      have hb := notM T b hbn (by omega)
      have := eo_lt4 (T b)
      unfold t12; split_ifs <;> omega
    · intro a h1 h2
      have := tg_col hT a zz h1 h2
      have han : a.val ∉ Mset B T := fun ha => by have := hmin _ ha; omega
      have ha := notM T a han (by omega)
      unfold t12; split_ifs <;> omega
    · intro b h1 h2
      have := tg_col hT zz b h1 h2
      have := eo_lt4 (T b)
      unfold t12; split_ifs <;> omega
    · intro hd; exact absurd hd hzz.2
  · have hM : Mset B (iota B T) = Mset B T := by
      ext c
      by_cases hc : c ∈ B
      · rw [mem_Mset' _ ⟨c, hc⟩, mem_Mset' _ ⟨c, hc⟩, hi]
        have := congrFun heo ⟨c, hc⟩
        rw [this]
        by_cases hcz : (⟨c, hc⟩ : ↥B) = zz
        · rw [if_pos hcz, hcz]; unfold t12; split_ifs <;> omega
        · rw [if_neg hcz]
      · constructor <;> intro hh <;> exact absurd (mem_filter.1 hh).1 hc
    have h' : (Mset B (iota B T)).Nonempty := hM ▸ h
    have e1 : ∀ (T' : ↥B → Fin (1 + 1) × Bool) (h'' : (Mset B T').Nonempty),
        iota B T' = flipAt T' (pickTR _ h'') t12 := by
      intro T' h''; unfold iota; rw [dif_pos h'']
    have : iota B (iota B T) = flipAt (iota B T) zz.val t12 := by
      rw [e1 (iota B T) h', pickTR_congr hM h' h]
    rw [this, hi, flipAt_flipAt _ _ _ t12_lt t12_t12]
  · rw [hi]
    refine sg_flip T zz t12 t12_lt ?_
    unfold t12; split_ifs <;> omega

lemma iota_case2 {B : Finset Cell} {T : ↥B → Fin (1 + 1) × Bool} (hT : TabG D0 T)
    (h : ¬ (Mset B T).Nonempty) (hB : B.Nonempty) :
    TabG D0 (iota B T) ∧ iota B (iota B T) = T ∧ sg (iota B T) = - sg T := by
  obtain ⟨hzB, hmax, hmin⟩ := pickBL_spec B hB
  set zz : ↥B := ⟨pickBL B hB, hzB⟩ with hzzdef
  have hzv : zz.val = pickBL B hB := rfl
  rw [← hzv] at hmin hmax
  have hL := (tabG_iff_good D0 T).1 hT
  have hlz := eo_lt4 (T zz)
  have hM0 : ∀ a : ↥B, a.val.2 ≠ 0 → entryOrder (T a) = 0 ∨ entryOrder (T a) = 3 :=
    fun a ha2 => notM T a (fun hm => h ⟨_, hm⟩) ha2
  have hi : iota B T = flipAt T zz.val (if zz.val.2 = 0 then t13 else t03) := by
    unfold iota; rw [dif_neg h, dif_pos hB]
  have hii : ∀ T' : ↥B → Fin (1 + 1) × Bool, ¬ (Mset B T').Nonempty →
      iota B T' = flipAt T' zz.val (if zz.val.2 = 0 then t13 else t03) := by
    intro T' h'; unfold iota; rw [dif_neg h', dif_pos hB]
  have hleft : ∀ a : ↥B, a.val.1 = zz.val.1 → a.val.2 < zz.val.2 → False := fun a h1 h2 => by
    have := hmin _ a.2 h1; omega
  have hbelow : ∀ b : ↥B, zz.val.1 < b.val.1 → False := fun b h1 => by
    have := hmax _ b.2; omega
  by_cases hz0 : zz.val.2 = 0
  · rw [if_pos hz0] at hi hii
    have hodd := tg_diag hT zz hz0
    have heo := eo_flipAt T zz t13 t13_lt
    refine ⟨?_, ?_, ?_⟩
    · rw [hi, tabG_iff_good, heo]
      refine good_update hL zz _ ?_ ?_ ?_ ?_ ?_
      · intro a h1 h2; exact (hleft a h1 h2).elim
      · intro b h1 h2
        have := tg_row hT zz b h1 h2
        have hb := hM0 b (by omega)
        unfold t13; split_ifs <;> omega
      · intro a h1 h2
        have := tg_col hT a zz h1 h2
        have ha := hM0 a (by omega)
        unfold t13; split_ifs <;> omega
      · intro b h1 _; exact (hbelow b h1).elim
      · intro _; unfold t13; split_ifs <;> omega
    · have hn : ¬ (Mset B (iota B T)).Nonempty := by
        rintro ⟨c, hc⟩
        have hcB : c ∈ B := (mem_filter.1 hc).1
        rw [mem_Mset' _ ⟨c, hcB⟩, hi] at hc
        have := congrFun heo ⟨c, hcB⟩
        rw [this] at hc
        by_cases hcz : (⟨c, hcB⟩ : ↥B) = zz
        · have : c = zz.val := congrArg Subtype.val hcz
          exact hc.2 (show c.2 = 0 by rw [this]; exact hz0)
        · rw [if_neg hcz] at hc
          have := hM0 ⟨c, hcB⟩ hc.2
          omega
      rw [hii _ hn, hi, flipAt_flipAt _ _ _ t13_lt t13_t13]
    · rw [hi]
      refine sg_flip T zz t13 t13_lt ?_
      unfold t13; split_ifs <;> omega
  · rw [if_neg hz0] at hi hii
    have hz03 := hM0 zz hz0
    have heo := eo_flipAt T zz t03 t03_lt
    refine ⟨?_, ?_, ?_⟩
    · rw [hi, tabG_iff_good, heo]
      refine good_update hL zz _ ?_ ?_ ?_ ?_ ?_
      · intro a h1 h2; exact (hleft a h1 h2).elim
      · intro b h1 h2
        have := tg_row hT zz b h1 h2
        have hb := hM0 b (by omega)
        unfold t03; split_ifs <;> omega
      · intro a h1 h2
        have := tg_col hT a zz h1 h2
        have ha := hM0 a (by omega)
        unfold t03; split_ifs <;> omega
      · intro b h1 _; exact (hbelow b h1).elim
      · intro hd; exact absurd hd hz0
    · have hn : ¬ (Mset B (iota B T)).Nonempty := by
        rintro ⟨c, hc⟩
        have hcB : c ∈ B := (mem_filter.1 hc).1
        rw [mem_Mset' _ ⟨c, hcB⟩, hi] at hc
        have := congrFun heo ⟨c, hcB⟩
        rw [this] at hc
        by_cases hcz : (⟨c, hcB⟩ : ↥B) = zz
        · rw [if_pos hcz] at hc
          have h1 := hc.1
          rcases hz03 with h0 | h0 <;> (rw [h0] at h1; revert h1; decide)
        · rw [if_neg hcz] at hc
          have := hM0 ⟨c, hcB⟩ hc.2
          omega
      rw [hii _ hn, hi, flipAt_flipAt _ _ _ t03_lt t03_t03]
    · rw [hi]
      refine sg_flip T zz t03 t03_lt ?_
      unfold t03; split_ifs <;> omega

lemma iota_props {B : Finset Cell} (hB : B.Nonempty) {T : ↥B → Fin (1 + 1) × Bool}
    (hT : TabG D0 T) :
    TabG D0 (iota B T) ∧ iota B (iota B T) = T ∧ sg (iota B T) = - sg T := by
  by_cases h : (Mset B T).Nonempty
  · exact iota_case1 hT h
  · exact iota_case2 hT h hB

theorem canc_tab (B : Finset Cell) (hB : B.Nonempty) :
    ∑ T ∈ tabset D0 B (1 + 1), sg T = 0 := by
  refine Finset.sum_involution (fun T _ => iota B T) ?_ ?_ ?_ ?_
  · intro T hT
    rw [(iota_props hB ((mem_tabset D0 T).1 hT)).2.2]; ring
  · intro T hT hne heq
    have := (iota_props hB ((mem_tabset D0 T).1 hT)).2.2
    rw [heq] at this
    exact hne (by linarith)
  · intro T hT
    exact (mem_tabset D0 _).2 (iota_props hB ((mem_tabset D0 T).1 hT)).1
  · intro T hT
    exact (iota_props hB ((mem_tabset D0 T).1 hT)).2.1

lemma sg_eq {B : Finset Cell} (T : ↥B → Fin (1 + 1) × Bool) : sg T = (-1) ^ (cnt T 0) := by
  unfold sg cnt
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]

theorem hcanc_D0 : ∀ B : Finset Cell, B.Nonempty →
    ∑ B1 ∈ B.powerset.filter (fun B1 => Closed B B1),
      (-1 : ℤ) ^ B1.card * (wt D0 B1 : ℤ) * (wt D0 (B \ B1) : ℤ) = 0 := by
  intro B hB
  have hs := split_sum (D := D0) (n := 1) (r := 1) B (fun m => (-1 : ℤ) ^ (m 0))
  rw [← canc_tab B hB]
  unfold tabset
  simp_rw [sg_eq]
  rw [hs]
  refine Finset.sum_congr rfl (fun B1 _ => ?_)
  have e : ∀ (T1 : ↥B1 → Fin 1 × Bool) (T2 : ↥(B \ B1) → Fin 1 × Bool),
      (-1 : ℤ) ^ (Fin.append (cnt T1) (cnt T2) 0) = (-1) ^ B1.card := by
    intro T1 T2
    rw [show Fin.append (cnt T1) (cnt T2) 0 = cnt T1 0 from Fin.append_left _ _ 0, cnt_one]
  simp_rw [e]
  rw [Finset.sum_const, Finset.sum_const]
  unfold wt tabset
  simp only [nsmul_eq_mul]
  ring

end partC3

end

section
open MvPolynomial Finset OMA.S_mo_337891

section partD
open Classical

def Uc (B : Finset Cell) (c : Cell) : Prop := c.2 = 0 ∨ ∃ a ∈ B, a.1 = c.1 ∧ a.2 < c.2
def Pc (B : Finset Cell) (c : Cell) : Prop := ∃ b ∈ B, c.1 < b.1 ∧ c.1 + c.2 = b.1 + b.2

noncomputable def allowed (B : Finset Cell) (c : Cell) : Finset Bool :=
  univ.filter (fun x : Bool => (Uc B c → x = false) ∧ (Pc B c → x = true))

lemma one_row (x y : Fin 1 × Bool) :
    (entryOrder x ≤ entryOrder y ∧ (x = y → x.2 = false)) ↔ y.2 = false := by
  revert x y; decide

lemma one_col (x y : Fin 1 × Bool) :
    (entryOrder x ≤ entryOrder y ∧ (x = y → x.2 = true)) ↔ x.2 = true := by
  revert x y; decide

lemma tab1_iff {B : Finset Cell} (T : ↥B → Fin 1 × Bool) :
    TabG D0 T ↔ ∀ c : ↥B, (T c).2 ∈ allowed B c.val := by
  unfold TabG
  simp only [one_row, one_col, allowed, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩ c
    refine ⟨fun hu => ?_, fun hp => ?_⟩
    · rcases hu with hu | ⟨a, ha, ha1, ha2⟩
      · exact h3 c hu
      · exact h1 ⟨a, ha⟩ c ha1 ha2
    · obtain ⟨b, hb, hb1, hb2⟩ := hp
      exact h2 c ⟨b, hb⟩ hb1 hb2
  · intro h
    refine ⟨fun a b h1 h2 => (h b).1 (Or.inr ⟨a.val, a.2, h1, h2⟩),
      fun a b h1 h2 => (h a).2 ⟨b.val, b.2, h1, h2⟩, fun a h0 => (h a).1 (Or.inl h0)⟩

lemma wt_prod (B : Finset Cell) : wt D0 B = ∏ c ∈ B, (allowed B c).card := by
  unfold wt
  rw [← Finset.prod_coe_sort B (fun c => (allowed B c).card), ← Fintype.card_piFinset]
  refine Finset.card_nbij' (fun T c => (T c).2) (fun f c => (0, f c)) ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_coe, mem_tabset, tab1_iff] at hT
    rw [mem_coe, Fintype.mem_piFinset]
    exact hT
  · intro f hf
    rw [mem_coe, Fintype.mem_piFinset] at hf
    rw [mem_coe, mem_tabset, tab1_iff]
    exact hf
  · intro T _
    funext c
    exact Prod.ext (Subsingleton.elim _ _) rfl
  · intro f _
    rfl

lemma allowed_card (B : Finset Cell) (c : Cell) : (allowed B c).card =
    if Uc B c ∧ Pc B c then 0 else if Uc B c ∨ Pc B c then 1 else 2 := by
  unfold allowed
  by_cases hu : Uc B c <;> by_cases hp : Pc B c <;> simp [hu, hp] <;> decide

lemma wt_zero_of (B : Finset Cell) (c : Cell) (hc : c ∈ B) (hu : Uc B c) (hp : Pc B c) :
    wt D0 B = 0 := by
  rw [wt_prod]
  exact Finset.prod_eq_zero hc (by rw [allowed_card, if_pos ⟨hu, hp⟩])

lemma wt_pow (B : Finset Cell) (h : ∀ c ∈ B, ¬ (Uc B c ∧ Pc B c)) :
    wt D0 B = 2 ^ (B.filter (fun c => ¬ Uc B c ∧ ¬ Pc B c)).card := by
  rw [wt_prod, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun c hc => ?_)
  rw [allowed_card, if_neg (h c hc)]
  by_cases hu : Uc B c <;> by_cases hp : Pc B c <;> simp [hu, hp]

/-! Skew shapes of strict diagrams. -/

def LSet (X : Finset Cell) : Prop := ∀ i j i' j', (i, j) ∈ X → i' ≤ i → j' ≤ j → (i', j') ∈ X
def StP (X : Finset Cell) : Prop := ∀ i j, (i + 1, j) ∈ X → (i, j + 1) ∈ X

lemma stP_iter {X : Finset Cell} (h : StP X) : ∀ t i j, (i + t, j) ∈ X → (i, j + t) ∈ X := by
  intro t
  induction t with
  | zero => intro i j hx; simpa using hx
  | succ t ih =>
    intro i j hx
    have := ih (i + 1) j (by rw [show i + 1 + t = i + (t + 1) by omega]; exact hx)
    have := h i (j + t) this
    rw [show j + (t + 1) = j + t + 1 by omega]; exact this

section skew
variable {Lam Mu : Finset Cell} (hL1 : LSet Lam) (hL2 : StP Lam) (hM1 : LSet Mu) (hM2 : StP Mu)
include hL1 hL2 hM1 hM2

lemma skew_U {c : Cell} (hc : c ∈ Lam \ Mu) :
    Uc (Lam \ Mu) c ↔ c.2 = 0 ∨ (c.1, c.2 - 1) ∈ Lam \ Mu := by
  obtain ⟨i, j⟩ := c
  rw [mem_sdiff] at hc
  unfold Uc
  constructor
  · rintro (h | ⟨⟨a1, a2⟩, ha, h1, h2⟩)
    · exact Or.inl h
    · right
      simp only at h1 h2 ⊢
      subst h1
      rw [mem_sdiff] at ha ⊢
      refine ⟨hL1 _ _ _ _ hc.1 le_rfl (by omega), fun hm => ha.2 (hM1 _ _ _ _ hm le_rfl (by omega))⟩
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hj : j = 0
      · exact Or.inl hj
      · exact Or.inr ⟨(i, j - 1), h, rfl, by simp; omega⟩

lemma skew_P {c : Cell} (hc : c ∈ Lam \ Mu) :
    Pc (Lam \ Mu) c ↔ 1 ≤ c.2 ∧ (c.1 + 1, c.2 - 1) ∈ Lam \ Mu := by
  obtain ⟨i, j⟩ := c
  rw [mem_sdiff] at hc
  unfold Pc
  constructor
  · rintro ⟨⟨b1, b2⟩, hb, h1, h2⟩
    simp only at h1 h2 ⊢
    rw [mem_sdiff] at hb ⊢
    obtain ⟨t, rfl⟩ : ∃ t, b1 = i + 1 + t := ⟨b1 - (i + 1), by omega⟩
    refine ⟨by omega, ?_, ?_⟩
    · have := stP_iter hL2 t (i + 1) b2 hb.1
      have e : b2 + t = j - 1 := by omega
      rw [e] at this; exact this
    · intro hm
      have := hM2 i (j - 1) hm
      rw [show j - 1 + 1 = j by omega] at this
      exact hc.2 this
  · rintro ⟨h1, h2⟩
    exact ⟨(i + 1, j - 1), h2, by simp, by simp; omega⟩

lemma skew_conflict (h : ¬ Set.InjOn Prod.snd ((Lam \ Mu : Finset Cell) : Set Cell)) :
    wt D0 (Lam \ Mu) = 0 := by
  simp only [Set.InjOn, not_forall] at h
  obtain ⟨⟨i1, j1⟩, h1, ⟨i2, j2⟩, h2, he, hne⟩ := h
  simp only at he
  subst he
  simp only [coe_sdiff, Set.mem_diff, mem_coe] at h1 h2
  have hne' : i1 ≠ i2 := fun e => hne (by rw [e])
  -- wlog i1 < i2
  have key : ∀ a b, a < b → (a, j1) ∈ Lam → (a, j1) ∉ Mu → (b, j1) ∈ Lam →
      wt D0 (Lam \ Mu) = 0 := by
    intro a b hab ha1 ha2 hb1
    have hb' : (a + 1, j1) ∈ Lam := hL1 _ _ _ _ hb1 (by omega) le_rfl
    have hb'' : (a + 1, j1) ∉ Mu := fun hm => ha2 (hM1 _ _ _ _ (hM2 a j1 hm) le_rfl (by omega))
    have hc1 : (a, j1 + 1) ∈ Lam := hL2 a j1 hb'
    have hc2 : (a, j1 + 1) ∉ Mu := fun hm => ha2 (hM1 _ _ _ _ hm le_rfl (by omega))
    have hcB : (a, j1 + 1) ∈ Lam \ Mu := mem_sdiff.2 ⟨hc1, hc2⟩
    refine wt_zero_of _ _ hcB ?_ ?_
    · rw [skew_U hL1 hL2 hM1 hM2 hcB]
      right; simpa using mem_sdiff.2 ⟨ha1, ha2⟩
    · rw [skew_P hL1 hL2 hM1 hM2 hcB]
      exact ⟨by simp, by simpa using mem_sdiff.2 ⟨hb', hb''⟩⟩
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact key i1 i2 hlt h1.1 h1.2 h2.1
  · exact key i2 i1 hlt h2.1 h2.2 h1.1

lemma skew_free (hinj : Set.InjOn Prod.snd ((Lam \ Mu : Finset Cell) : Set Cell)) {c : Cell}
    (hc : c ∈ Lam \ Mu) :
    (¬ Uc (Lam \ Mu) c ∧ ¬ Pc (Lam \ Mu) c) ↔
      (0 < c.2 ∧ c.2 - 1 ∉ (Lam \ Mu).image Prod.snd) := by
  rw [skew_U hL1 hL2 hM1 hM2 hc, skew_P hL1 hL2 hM1 hM2 hc]
  obtain ⟨i, k⟩ := c
  simp only
  constructor
  · rintro ⟨hu, hp⟩
    push_neg at hu hp
    refine ⟨by omega, ?_⟩
    rw [mem_image]
    rintro ⟨⟨i', k'⟩, hb, hk⟩
    simp only at hk
    subst hk
    have hcB := hc
    rw [mem_sdiff] at hc hb
    rcases lt_trichotomy i' i with h | h | h
    · -- (i', k) ∈ B, same column as (i, k)
      have h1 : (i', k) ∈ Lam := hL1 _ _ _ _ hc.1 (by omega) le_rfl
      have h2 : (i', k) ∉ Mu := fun hm => hb.2 (hM1 _ _ _ _ hm le_rfl (by omega))
      have := hinj (show (i', k) ∈ ((Lam \ Mu : Finset Cell) : Set Cell) by
        simp [h1, h2]) (show (i, k) ∈ ((Lam \ Mu : Finset Cell) : Set Cell) by simp [hc.1, hc.2]) rfl
      simp at this; omega
    · subst h; exact hu.2 (mem_sdiff.2 hb)
    · rcases Nat.lt_or_ge (i + 1) i' with h' | h'
      · obtain ⟨t, ht⟩ : ∃ t, i' = i + 1 + (t + 1) := ⟨i' - i - 2, by omega⟩
        rw [ht] at hb
        have h1 := stP_iter hL2 (t + 1) (i + 1) (k - 1) hb.1
        have h1' : (i + 1, k) ∈ Lam := hL1 _ _ _ _ h1 le_rfl (by omega)
        have h2 : (i + 1, k) ∉ Mu := fun hm => hc.2 (hM1 _ _ _ _ (hM2 i k hm) le_rfl (by omega))
        have := hinj (show (i + 1, k) ∈ ((Lam \ Mu : Finset Cell) : Set Cell) by
          simp [h1', h2]) (show (i, k) ∈ ((Lam \ Mu : Finset Cell) : Set Cell) by
            simp [hc.1, hc.2]) rfl
        simp at this
      · have : i' = i + 1 := by omega
        subst this
        exact hp (by omega) (mem_sdiff.2 hb)
  · rintro ⟨h0, hn⟩
    refine ⟨fun hu => ?_, fun hp => ?_⟩
    · rcases hu with hu | hu
      · omega
      · exact hn (mem_image.2 ⟨(i, k - 1), hu, rfl⟩)
    · exact hn (mem_image.2 ⟨(i + 1, k - 1), hp.2, rfl⟩)

theorem skew_wt (hinj : Set.InjOn Prod.snd ((Lam \ Mu : Finset Cell) : Set Cell)) :
    wt D0 (Lam \ Mu) = 2 ^ (((Lam \ Mu).image Prod.snd).filter
      (fun k => 0 < k ∧ k - 1 ∉ (Lam \ Mu).image Prod.snd)).card := by
  rw [wt_pow]
  · congr 1
    refine Finset.card_bij (fun c _ => c.2) ?_ ?_ ?_
    · intro c hc
      rw [mem_filter] at hc ⊢
      exact ⟨mem_image_of_mem _ hc.1, (skew_free hL1 hL2 hM1 hM2 hinj hc.1).1 hc.2⟩
    · intro a ha b hb hab
      exact hinj (mem_coe.2 (mem_filter.1 ha).1) (mem_coe.2 (mem_filter.1 hb).1) hab
    · intro k hk
      rw [mem_filter] at hk
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hk.1
      exact ⟨c, mem_filter.2 ⟨hc, (skew_free hL1 hL2 hM1 hM2 hinj hc).2 hk.2⟩, rfl⟩
  · intro c hc ⟨hu, hp⟩
    rw [skew_U hL1 hL2 hM1 hM2 hc] at hu
    rw [skew_P hL1 hL2 hM1 hM2 hc] at hp
    obtain ⟨i, k⟩ := c
    simp only at hu hp
    rcases hu with hu | hu
    · omega
    · have := hinj (show (i, k - 1) ∈ ((Lam \ Mu : Finset Cell) : Set Cell) by simpa using hu)
        (show (i + 1, k - 1) ∈ ((Lam \ Mu : Finset Cell) : Set Cell) by simpa using hp.2) rfl
      simp at this

end skew
end partD

end

section
open MvPolynomial Finset OMA.S_mo_337891

section partE1
open Classical

lemma yd_lset (μ : YoungDiagram) : LSet μ.cells := by
  intro i j i' j' h hi hj
  rw [YoungDiagram.mem_cells] at h ⊢
  exact μ.up_left_mem hi hj h

lemma yd_stP (μ : YoungDiagram) (hμ : IsStrict μ) : StP μ.cells := by
  intro i j h
  rw [YoungDiagram.mem_cells] at h ⊢
  have h0 : (i + 1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) h
  have hlen : i + 1 < μ.rowLens.length := by
    rw [YoungDiagram.length_rowLens]; exact YoungDiagram.mem_iff_lt_colLen.1 h0
  have := List.pairwise_iff_getElem.1 hμ i (i + 1) (by omega) hlen (by omega)
  rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at this
  rw [YoungDiagram.mem_iff_lt_rowLen] at h ⊢
  omega

lemma yd_strict_of (μ : YoungDiagram) (h : StP μ.cells) : IsStrict μ := by
  unfold IsStrict
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens]
  rw [YoungDiagram.length_rowLens] at hb
  have hb0 : (b, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.2 hb
  have hpos : 0 < μ.rowLen b := YoungDiagram.mem_iff_lt_rowLen.1 hb0
  have hm : (b, μ.rowLen b - 1) ∈ μ.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega
  obtain ⟨t, rfl⟩ : ∃ t, b = a + t := ⟨b - a, by omega⟩
  have := stP_iter h t a _ hm
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at this
  show μ.rowLen (a + t) < μ.rowLen a
  omega

lemma closed_lset {Lam S1 : Finset Cell} (hL1 : LSet Lam) (hL2 : StP Lam) (hsub : S1 ⊆ Lam)
    (hC : Closed Lam S1) : LSet S1 := by
  -- first: row-closure
  have row : ∀ i j j', (i, j) ∈ S1 → j' ≤ j → (i, j') ∈ S1 := by
    intro i j j' h hj
    rcases Nat.lt_or_ge j' j with hlt | hge
    · exact hC _ h _ (hL1 _ _ _ _ (hsub h) le_rfl hj) (Or.inl ⟨rfl, hlt⟩)
    · have : j' = j := by omega
      subst this; exact h
  have up : ∀ t i j, (i + t, j) ∈ S1 → (i, j) ∈ S1 := by
    intro t
    induction t with
    | zero => intro i j h; simpa using h
    | succ t ih =>
      intro i j h
      have h1 : (i + t + 1, j) ∈ S1 := by rw [show i + t + 1 = i + (t + 1) by omega]; exact h
      have h2 : (i + t, j + 1) ∈ Lam := hL2 _ _ (hsub h1)
      have h3 : (i + t, j + 1) ∈ S1 :=
        hC _ h1 _ h2 (Or.inr ⟨by simp, by simp; omega⟩)
      exact ih i j (row _ _ _ h3 (by omega))
  intro i j i' j' h hi hj
  have := row _ _ _ h hj
  obtain ⟨t, rfl⟩ : ∃ t, i = i' + t := ⟨i - i', by omega⟩
  exact up t i' j' this

lemma closed_stP {Lam S1 : Finset Cell} (hL2 : StP Lam) (hsub : S1 ⊆ Lam)
    (hC : Closed Lam S1) : StP S1 := by
  intro i j h
  exact hC _ h _ (hL2 _ _ (hsub h)) (Or.inr ⟨by simp, by simp; omega⟩)

lemma closed_of {Lam Mu : Finset Cell} (hM1 : LSet Mu) (hM2 : StP Mu) : Closed Lam Mu := by
  intro a ha b _ hb
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2; subst h1
    exact hM1 _ _ _ _ ha le_rfl h2.le
  · simp only at h1 h2
    obtain ⟨t, rfl⟩ : ∃ t, i = i' + t := ⟨i - i', by omega⟩
    have := stP_iter hM2 t i' j ha
    rw [show j' = j + t by omega]; exact this

lemma mem_subdiagrams (lam μ : YoungDiagram) : μ ∈ subdiagrams lam ↔ μ.cells ⊆ lam.cells := by
  unfold subdiagrams
  simp only [mem_image, mem_attach, true_and]
  constructor
  · rintro ⟨⟨c, hc⟩, rfl⟩
    exact mem_powerset.1 (mem_filter.1 hc).1
  · intro h
    refine ⟨⟨μ.cells, mem_filter.2 ⟨mem_powerset.2 h, μ.isLowerSet⟩⟩, ?_⟩
    rfl

end partE1

end

section
open MvPolynomial Finset OMA.S_mo_337891

section partE2
open Classical

noncomputable def Ppoly (S : Finset Cell) (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∑ T ∈ tabset D0 S n, ∏ k : Fin n, X k ^ cnt T k

lemma prod_cells_eq {S : Finset Cell} {n : ℕ} (T : ↥S → Fin n × Bool) :
    ∏ a : ↥S, (X (T a).1 : MvPolynomial (Fin n) ℚ) = ∏ k : Fin n, X k ^ cnt T k := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun a => (T a).1)
    (fun _ _ => mem_univ _)]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [Finset.prod_congr rfl (fun a ha => by rw [(mem_filter.1 ha).2]), prod_const]
  unfold cnt
  congr

lemma schurP_eq (μ : YoungDiagram) (n : ℕ) : schurP μ n = Ppoly μ.cells n := by
  unfold schurP Ppoly
  refine Finset.sum_congr ?_ (fun T _ => prod_cells_eq T)
  ext T
  rw [mem_tabset]
  simp only [mem_filter, mem_univ, true_and]
  rfl

lemma d_eq (r : ℕ) (f : PolynomialFamily) (n : ℕ) : d r f n =
    coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin r => r - i.val))
      (Vd (MvPolynomial (Fin n) ℚ) r * sumRingEquiv ℚ (Fin r) (Fin n)
        (rename ((finSumFinEquiv (m := n) (n := r)).symm.trans (Equiv.sumComm _ _)) (f (n + r)))) := by
  unfold d Vd
  rfl

lemma phi_mono (n r : ℕ) (a : Fin n → ℕ) (b : Fin r → ℕ) :
    sumRingEquiv ℚ (Fin r) (Fin n)
      (rename ((finSumFinEquiv (m := n) (n := r)).symm.trans (Equiv.sumComm _ _))
        (∏ k : Fin (n + r), (X k : MvPolynomial (Fin (n + r)) ℚ) ^ Fin.append a b k)) =
    C (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℚ) ^ a i) * ∏ j : Fin r, X j ^ b j := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, map_mul, map_prod, map_pow, rename_X,
    Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, sumRingEquiv_X_inl, sumRingEquiv_X_inr]

theorem main_d (lam : YoungDiagram) (r n : ℕ) :
    d r (schurP lam) n = ∑ S1 ∈ lam.cells.powerset.filter (fun S1 => Closed lam.cells S1),
      (((if (lam.cells \ S1).card = r then (wt D0 (lam.cells \ S1) : ℤ) else 0 : ℤ) :
        MvPolynomial (Fin n) ℚ)) * Ppoly S1 n := by
  rw [d_eq, schurP_eq, Ppoly]
  unfold tabset
  rw [split_sum (D := D0) (n := n) (r := r) lam.cells
    (fun m => ∏ k : Fin (n + r), (X k : MvPolynomial (Fin (n + r)) ℚ) ^ m k)]
  simp only [map_sum, phi_mono]
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl (fun S1 _ => ?_)
  rw [Finset.mul_sum, coeff_sum, Ppoly, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun T1 _ => ?_)
  rw [Finset.mul_sum, coeff_sum]
  simp_rw [mul_left_comm _ (C _), coeff_C_mul, coeff_Vd, Sg_eq_H]
  rw [← Finset.mul_sum, ← Int.cast_sum]
  have := Dz_main D0 hcanc_D0 r (lam.cells \ S1)
  unfold Dz at this
  unfold tabset at this
  rw [this]
  ring

end partE2

end

section
open MvPolynomial Finset OMA.S_mo_337891

section partE3
open Classical

lemma term_eq (lam : YoungDiagram) (hlam : IsStrict lam) (r n : ℕ) (μ : YoungDiagram)
    (hμ : μ ∈ horizontalRemovals lam r) :
    C ((2 : ℚ) ^ stripStarts lam μ) * Ppoly μ.cells n =
      (((if (lam.cells \ μ.cells).card = r then (wt D0 (lam.cells \ μ.cells) : ℤ) else 0 : ℤ) :
        MvPolynomial (Fin n) ℚ)) * Ppoly μ.cells n := by
  unfold horizontalRemovals at hμ
  rw [mem_filter] at hμ
  obtain ⟨_, hstr, hcard, hcol⟩ := hμ
  rw [if_pos hcard]
  have hinj : Set.InjOn Prod.snd ((lam.cells \ μ.cells : Finset Cell) : Set Cell) := by
    apply Finset.card_image_iff.1
    unfold removedColumns at hcol
    rw [hcol, hcard]
  rw [skew_wt (yd_lset lam) (yd_stP lam hlam) (yd_lset μ) (yd_stP μ hstr) hinj]
  unfold stripStarts removedColumns
  push_cast
  rw [map_pow, map_ofNat]

theorem final (lam : YoungDiagram) (hlam : IsStrict lam) (r n : ℕ) :
    d r (schurP lam) n =
      ∑ μ ∈ horizontalRemovals lam r, C ((2 : ℚ) ^ stripStarts lam μ) * schurP μ n := by
  rw [main_d]
  simp_rw [schurP_eq]
  symm
  have hL1 := yd_lset lam
  have hL2 := yd_stP lam hlam
  refine Finset.sum_bij_ne_zero (fun μ _ _ => μ.cells) ?_ ?_ ?_ ?_
  · intro μ hμ _
    have hμ' := hμ
    unfold horizontalRemovals at hμ'
    rw [mem_filter] at hμ'
    obtain ⟨hsub, hstr, _, _⟩ := hμ'
    exact mem_filter.2 ⟨mem_powerset.2 ((mem_subdiagrams _ _).1 hsub),
      closed_of (yd_lset μ) (yd_stP μ hstr)⟩
  · intro μ1 _ _ μ2 _ _ h
    exact YoungDiagram.ext h
  · intro S1 hS1 hne
    rw [mem_filter, mem_powerset] at hS1
    obtain ⟨hsub, hC⟩ := hS1
    have hLS := closed_lset hL1 hL2 hsub hC
    have hSt := closed_stP hL2 hsub hC
    have hcard : (lam.cells \ S1).card = r := by
      by_contra h; apply hne; simp [h]
    have hwt : wt D0 (lam.cells \ S1) ≠ 0 := by
      intro h; apply hne; simp [h]
    have hinj : Set.InjOn Prod.snd ((lam.cells \ S1 : Finset Cell) : Set Cell) := by
      by_contra h; exact hwt (skew_conflict hL1 hL2 hLS hSt h)
    let μ : YoungDiagram := ⟨S1, fun a b hba ha => by
      rw [mem_coe] at ha ⊢
      exact hLS a.1 a.2 b.1 b.2 ha hba.1 hba.2⟩
    have hμ : μ ∈ horizontalRemovals lam r := by
      unfold horizontalRemovals
      refine mem_filter.2 ⟨(mem_subdiagrams lam μ).2 hsub, yd_strict_of μ hSt, hcard, ?_⟩
      unfold removedColumns
      rw [card_image_of_injOn hinj, hcard]
    refine ⟨μ, hμ, ?_, rfl⟩
    rw [term_eq lam hlam r n μ hμ]
    exact hne
  · intro μ hμ _
    exact term_eq lam hlam r n μ hμ

end partE3


end

end OMA.X_mo_337891
theorem OMA.solution : type_of% @OMA.S_mo_337891.main := by
  intro lam hlam r _
  funext n
  exact OMA.X_mo_337891.final lam hlam r n
