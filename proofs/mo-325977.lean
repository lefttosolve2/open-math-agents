import OMAStatements.S_mo_325977

namespace OMA.X_mo_325977

abbrev V (m : ℕ) := Fin 6 × Fin (m + 1) × Fin (m + 1)

def R {m : ℕ} (a b : V m) : Prop :=
  (a.1.val = 0 ∧ b.1.val = 1 ∧ b.2.1.val = a.2.1.val ∧ b.2.2.val = 0) ∨
  (a.1.val = 1 ∧ a.2.2.val = 0 ∧ b.1.val = 2 ∧ b.2.1.val = a.2.1.val) ∨
  (a.1.val = 2 ∧ b.1.val = 3 ∧ b.2.1.val = 0 ∧ b.2.2.val = 0) ∨
  (a.1.val = 3 ∧ a.2.1.val = 0 ∧ a.2.2.val = 0 ∧ b.1.val = 4) ∨
  (a.1.val = 4 ∧ b.1.val = 5 ∧ b.2.1.val = a.2.1.val ∧ b.2.2.val = 0)

lemma R_layer {m : ℕ} {a b : V m} (h : R a b) : b.1.val = a.1.val + 1 := by
  rcases h with h | h | h | h | h <;> omega

def GV (m : ℕ) : SimpleGraph (V m) where
  Adj a b := R a b ∨ R b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    rcases h with h | h <;> have := R_layer h <;> omega⟩

def hN {m : ℕ} (a : V m) : ℕ := a.2.1.val * (m + 1) + a.2.2.val

noncomputable def posV {m : ℕ} (a : V m) : ℝ × ℝ := ((a.1.val : ℝ), (hN a : ℝ))

lemma hlt (i j i' j' M : ℕ) (hj : j < M) (hj2 : j' < M) (h : i * M + j < i' * M + j') : i ≤ i' := by
  by_contra hc
  push Not at hc
  have : (i' + 1) * M ≤ i * M := Nat.mul_le_mul_right _ hc
  nlinarith

lemma eq_of {m : ℕ} {a c : V m} (h1 : a.1.val = c.1.val) (h2 : hN a = hN c) : a = c := by
  have ha := a.2.2.isLt
  have hc := c.2.2.isLt
  have hi : a.2.1.val = c.2.1.val := by
    unfold hN at h2
    apply le_antisymm
    · by_contra hh; push Not at hh
      have : (c.2.1.val + 1) * (m + 1) ≤ a.2.1.val * (m + 1) := Nat.mul_le_mul_right _ hh
      nlinarith
    · by_contra hh; push Not at hh
      have : (a.2.1.val + 1) * (m + 1) ≤ c.2.1.val * (m + 1) := Nat.mul_le_mul_right _ hh
      nlinarith
  have hj : a.2.2.val = c.2.2.val := by unfold hN at h2; rw [hi] at h2; omega
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext hi) (Fin.ext hj))

lemma posV_inj {m : ℕ} : Function.Injective (posV (m := m)) := by
  intro a c h
  simp only [posV, Prod.mk.injEq, Nat.cast_inj] at h
  exact eq_of h.1 h.2

lemma mono {m : ℕ} {a b c d : V m} (hab : R a b) (hcd : R c d) (hl : a.1.val = c.1.val)
    (hlt' : hN a < hN c) : hN b ≤ hN d := by
  have ha2 := a.2.2.isLt
  have hc2 := c.2.2.isLt
  have hb2 := b.2.2.isLt
  have hd2 := d.2.2.isLt
  unfold hN at *
  rcases hab with h | h | h | h | h <;> rcases hcd with h' | h' | h' | h' | h' <;>
    try omega
  · have := hlt _ _ _ _ _ ha2 hc2 hlt'
    rw [h.2.2.1, h.2.2.2, h'.2.2.1, h'.2.2.2]
    simpa using Nat.mul_le_mul_right (m + 1) this
  · rw [h.2.1, h'.2.1] at hlt'
    have hi : a.2.1.val < c.2.1.val := by
      by_contra hh; push Not at hh
      have := Nat.mul_le_mul_right (m + 1) hh
      omega
    rw [h.2.2.2, h'.2.2.2]
    have : (a.2.1.val + 1) * (m + 1) ≤ c.2.1.val * (m + 1) := Nat.mul_le_mul_right _ hi
    nlinarith
  · rw [h.2.2.1, h.2.2.2, h'.2.2.1, h'.2.2.2]
  · rw [h.2.1, h.2.2.1, h'.2.1, h'.2.2.1] at hlt'; simp at hlt'
  · have := hlt _ _ _ _ _ ha2 hc2 hlt'
    rw [h.2.2.1, h.2.2.2, h'.2.2.1, h'.2.2.2]
    simpa using Nat.mul_le_mul_right (m + 1) this

lemma mem_seg {x y1 y2 : ℝ} {z : ℝ × ℝ} (hz : z ∈ openSegment ℝ (x, y1) (x + 1, y2)) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ z.1 = x + s ∧ z.2 = y1 + s * (y2 - y1) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨b, hb, by linarith, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have : a = 1 - b := by linarith
    subst this; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have : a = 1 - b := by linarith
    subst this; ring

lemma core (x α β α' β' : ℝ) (h1 : α ≤ α') (h2 : β ≤ β') (h3 : α < α' ∨ β < β') :
    Disjoint (openSegment ℝ (x, α) (x + 1, β)) (openSegment ℝ (x, α') (x + 1, β')) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨s, hs0, hs1, hz1, hz2⟩ := mem_seg hz
  obtain ⟨s', hs0', hs1', hz1', hz2'⟩ := mem_seg hz'
  have hss : s = s' := by linarith
  subst hss
  rcases h3 with h | h
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hs1), mul_nonneg hs0.le (sub_nonneg.2 h2)]
  · nlinarith [mul_pos (sub_pos.2 h) hs0, mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hs1).le]

lemma posV_of_R {m : ℕ} {a b : V m} (h : R a b) :
    posV b = ((a.1.val : ℝ) + 1, (hN b : ℝ)) := by
  simp only [posV, R_layer h]; push_cast; rfl

lemma seg_x {m : ℕ} {a b : V m} (h : R a b) {z : ℝ × ℝ}
    (hz : z ∈ openSegment ℝ (posV a) (posV b)) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ z.1 = (a.1.val : ℝ) + s := by
  rw [posV_of_R h] at hz
  obtain ⟨s, h0, h1, h2, -⟩ := mem_seg (x := (a.1.val : ℝ)) hz
  exact ⟨s, h0, h1, h2⟩

lemma not_onR {m : ℕ} {a b : V m} (h : R a b) (c : V m) :
    posV c ∉ openSegment ℝ (posV a) (posV b) := by
  intro hc
  obtain ⟨s, h0, h1, h2⟩ := seg_x h hc
  simp only [posV] at h2
  rcases lt_trichotomy c.1.val a.1.val with hl | hl | hl
  · have : (c.1.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast hl
    linarith
  · rw [hl] at h2; linarith
  · have : (a.1.val : ℝ) + 1 ≤ c.1.val := by exact_mod_cast hl
    linarith

lemma disjR {m : ℕ} {a b c d : V m} (hab : R a b) (hcd : R c d) (hne : a ≠ c ∨ b ≠ d) :
    Disjoint (openSegment ℝ (posV a) (posV b)) (openSegment ℝ (posV c) (posV d)) := by
  by_cases hl : a.1.val = c.1.val
  · have hbd : b.1.val = d.1.val := by rw [R_layer hab, R_layer hcd, hl]
    have ea : posV a = ((a.1.val : ℝ), (hN a : ℝ)) := rfl
    have ec : posV c = ((a.1.val : ℝ), (hN c : ℝ)) := by simp [posV, hl]
    rw [ea, ec, posV_of_R hab, posV_of_R hcd, ← hl]
    rcases lt_trichotomy (hN a) (hN c) with h | h | h
    · have := mono hab hcd hl h
      exact core _ _ _ _ _ (by exact_mod_cast h.le) (by exact_mod_cast this)
        (Or.inl (by exact_mod_cast h))
    · have hac : a = c := eq_of hl h
      have hbd' : b ≠ d := by rcases hne with h' | h'; exact absurd hac h'; exact h'
      have hh : hN b ≠ hN d := fun hh => hbd' (eq_of hbd hh)
      rw [h]
      rcases lt_or_gt_of_ne hh with h2 | h2
      · exact core _ _ _ _ _ le_rfl (by exact_mod_cast h2.le) (Or.inr (by exact_mod_cast h2))
      · exact (core _ _ _ _ _ le_rfl (by exact_mod_cast h2.le)
          (Or.inr (by exact_mod_cast h2))).symm
    · have := mono hcd hab hl.symm h
      exact (core _ _ _ _ _ (by exact_mod_cast h.le) (by exact_mod_cast this)
        (Or.inl (by exact_mod_cast h))).symm
  · rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨s, h0, h1, h2⟩ := seg_x hab hz
    obtain ⟨s', h0', h1', h2'⟩ := seg_x hcd hz'
    rcases lt_or_gt_of_ne hl with h | h
    · have : (a.1.val : ℝ) + 1 ≤ c.1.val := by exact_mod_cast h
      linarith
    · have : (c.1.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast h
      linarith


lemma disjAdj {m : ℕ} {a b c d : V m} (hab : (GV m).Adj a b) (hcd : (GV m).Adj c d)
    (hne : s(a, b) ≠ s(c, d)) :
    Disjoint (openSegment ℝ (posV a) (posV b)) (openSegment ℝ (posV c) (posV d)) := by
  rcases hab with h1 | h1 <;> rcases hcd with h2 | h2
  · refine disjR h1 h2 ?_
    by_contra hh; push Not at hh; apply hne; rw [hh.1, hh.2]
  · rw [openSegment_symm ℝ (posV c)]
    refine disjR h1 h2 ?_
    by_contra hh; push Not at hh; apply hne; rw [hh.1, hh.2, Sym2.eq_swap]
  · rw [openSegment_symm ℝ (posV a)]
    refine disjR h1 h2 ?_
    by_contra hh; push Not at hh; apply hne; rw [← hh.1, ← hh.2, Sym2.eq_swap]
  · rw [openSegment_symm ℝ (posV a), openSegment_symm ℝ (posV c)]
    refine disjR h1 h2 ?_
    by_contra hh; push Not at hh; apply hne; rw [← hh.1, ← hh.2]

lemma planar (m : ℕ) :
    OMA.S_mo_325977.IsPlanar ((GV m).comap (Fintype.equivFin (V m)).symm) := by
  refine ⟨fun u => posV ((Fintype.equivFin (V m)).symm u), ?_, ?_, ?_⟩
  · exact posV_inj.comp (Equiv.injective _)
  · intro u v w huv
    simp only [SimpleGraph.comap_adj] at huv
    rcases huv with h | h
    · exact not_onR h _
    · rw [openSegment_symm]; exact not_onR h _
  · intro u v a b huv hab hne
    simp only [SimpleGraph.comap_adj] at huv hab
    refine disjAdj huv hab ?_
    intro hh
    apply hne
    have := congrArg (Sym2.map (Fintype.equivFin (V m))) hh
    simpa using this

abbrev T5 (m : ℕ) := Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1)

def c1 {m : ℕ} (π : T5 m) : Fin 6 → Fin (m + 1) :=
  ![π.1, π.1, π.1, 0, π.2.2.2.1, π.2.2.2.1]
def c2 {m : ℕ} (π : T5 m) : Fin 6 → Fin (m + 1) :=
  ![π.2.1, 0, π.2.2.1, 0, π.2.2.2.2, 0]
def pv {m : ℕ} (π : T5 m) (k : Fin 6) : V m := (k, c1 π k, c2 π k)

lemma pv_inj {m : ℕ} (π : T5 m) : Function.Injective (pv π) :=
  fun _ _ h => congrArg Prod.fst h

lemma pvR0 {m : ℕ} (π : T5 m) : R (pv π 0) (pv π 1) := by simp [R, pv, c1, c2]
lemma pvR1 {m : ℕ} (π : T5 m) : R (pv π 1) (pv π 2) := by simp [R, pv, c1, c2]
lemma pvR2 {m : ℕ} (π : T5 m) : R (pv π 2) (pv π 3) := by simp [R, pv, c1, c2]
lemma pvR3 {m : ℕ} (π : T5 m) : R (pv π 3) (pv π 4) := by simp [R, pv, c1, c2]
lemma pvR4 {m : ℕ} (π : T5 m) : R (pv π 4) (pv π 5) := by simp [R, pv, c1, c2]

noncomputable def pn {m : ℕ} (π : T5 m) (k : Fin 6) : Fin (Fintype.card (V m)) :=
  Fintype.equivFin (V m) (pv π k)

lemma isPath {m : ℕ} (π : T5 m) :
    OMA.S_mo_325977.IsVertexPath ((GV m).comap (Fintype.equivFin (V m)).symm) (pn π) := by
  refine ⟨(Equiv.injective _).comp (pv_inj π), ?_⟩
  intro i h
  simp only [SimpleGraph.comap_adj, pn, Equiv.symm_apply_apply]
  left
  have hi5 : i < 5 := by omega
  interval_cases i
  · exact pvR0 π
  · exact pvR1 π
  · exact pvR2 π
  · exact pvR3 π
  · exact pvR4 π

def VS {m : ℕ} (π : T5 m) : Finset (V m) := Finset.univ.image (pv π)

lemma mem_VS {m : ℕ} {π : T5 m} {q : V m} (h : q ∈ VS π) : q = pv π q.1 := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
  rfl

lemma det {m : ℕ} {Q : Finset (V m)} {π : T5 m} (hQ : Q ⊆ VS π) {q : V m} (hq : q ∈ Q) :
    q.2.1 = c1 π q.1 ∧ q.2.2 = c2 π q.1 := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hQ hq)
  subst hk
  exact ⟨rfl, rfl⟩

lemma img_le_one {m : ℕ} (S : Finset (T5 m)) (g : T5 m → Fin (m + 1)) (c : Fin (m + 1))
    (h : ∀ π ∈ S, g π = c) : (S.image g).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro a ha b hb
  obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨π', hπ', rfl⟩ := Finset.mem_image.1 hb
  rw [h π hπ, h π' hπ']

lemma img_le {m : ℕ} (S : Finset (T5 m)) (g : T5 m → Fin (m + 1)) :
    (S.image g).card ≤ m + 1 := by
  simpa using Finset.card_le_univ (S.image g)

lemma comb : ∀ L : Finset (Fin 6), L.card = 4 →
    (0 ∈ L ∧ 2 ∈ L) ∨ (0 ∈ L ∧ 4 ∈ L) ∨ (2 ∈ L ∧ 4 ∈ L) ∨ (0 ∈ L ∧ 1 ∈ L ∧ 5 ∈ L) ∨
      (1 ∈ L ∧ 2 ∈ L ∧ 5 ∈ L) ∨ (1 ∈ L ∧ 4 ∈ L) := by
  decide

lemma key {m : ℕ} (Q : Finset (V m)) (hQ : Q.card = 4) :
    (Finset.univ.filter (fun π : T5 m => Q ⊆ VS π)).card ≤ (m + 1) * (m + 1) := by
  set S := Finset.univ.filter (fun π : T5 m => Q ⊆ VS π) with hSdef
  have hS : ∀ π ∈ S, Q ⊆ VS π := fun π h => (Finset.mem_filter.1 h).2
  rcases S.eq_empty_or_nonempty with he | ⟨π0, h0⟩
  · rw [he]; simp
  have hL : (Q.image Prod.fst).card = 4 := by
    rw [Finset.card_image_of_injOn]
    · exact hQ
    intro q hq q' hq' hqq
    rw [mem_VS (hS π0 h0 (Finset.mem_coe.1 hq)), mem_VS (hS π0 h0 (Finset.mem_coe.1 hq'))]
    exact congrArg _ hqq
  have pres : ∀ k : Fin 6, k ∈ Q.image Prod.fst → ∃ q ∈ Q, q.1 = k := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨q, hq, rfl⟩
  have hsub : S ⊆ (S.image (fun π => π.1)) ×ˢ ((S.image (fun π => π.2.1)) ×ˢ
      ((S.image (fun π => π.2.2.1)) ×ˢ ((S.image (fun π => π.2.2.2.1)) ×ˢ
        (S.image (fun π => π.2.2.2.2))))) := by
    intro π hπ
    simp only [Finset.mem_product, Finset.mem_image]
    exact ⟨⟨π, hπ, rfl⟩, ⟨π, hπ, rfl⟩, ⟨π, hπ, rfl⟩, ⟨π, hπ, rfl⟩, ⟨π, hπ, rfl⟩⟩
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_product] at hcard
  have b1 := img_le S (fun π => π.1)
  have b2 := img_le S (fun π => π.2.1)
  have b3 := img_le S (fun π => π.2.2.1)
  have b4 := img_le S (fun π => π.2.2.2.1)
  have b5 := img_le S (fun π => π.2.2.2.2)
  have d0 : 0 ∈ Q.image Prod.fst →
      (S.image (fun π => π.1)).card ≤ 1 ∧ (S.image (fun π => π.2.1)).card ≤ 1 := by
    intro h
    obtain ⟨q, hq, hq0⟩ := pres 0 h
    constructor
    · refine img_le_one S _ q.2.1 (fun π hπ => ?_)
      have := (det (hS π hπ) hq).1
      rw [hq0] at this; simp [c1] at this; exact this.symm
    · refine img_le_one S _ q.2.2 (fun π hπ => ?_)
      have := (det (hS π hπ) hq).2
      rw [hq0] at this; simp [c2] at this; exact this.symm
  have d1 : 1 ∈ Q.image Prod.fst → (S.image (fun π => π.1)).card ≤ 1 := by
    intro h
    obtain ⟨q, hq, hq0⟩ := pres 1 h
    refine img_le_one S _ q.2.1 (fun π hπ => ?_)
    have := (det (hS π hπ) hq).1
    rw [hq0] at this; simp [c1] at this; exact this.symm
  have d2 : 2 ∈ Q.image Prod.fst →
      (S.image (fun π => π.1)).card ≤ 1 ∧ (S.image (fun π => π.2.2.1)).card ≤ 1 := by
    intro h
    obtain ⟨q, hq, hq0⟩ := pres 2 h
    constructor
    · refine img_le_one S _ q.2.1 (fun π hπ => ?_)
      have := (det (hS π hπ) hq).1
      rw [hq0] at this; simp [c1] at this; exact this.symm
    · refine img_le_one S _ q.2.2 (fun π hπ => ?_)
      have := (det (hS π hπ) hq).2
      rw [hq0] at this; simp [c2] at this; exact this.symm
  have d4 : 4 ∈ Q.image Prod.fst →
      (S.image (fun π => π.2.2.2.1)).card ≤ 1 ∧ (S.image (fun π => π.2.2.2.2)).card ≤ 1 := by
    intro h
    obtain ⟨q, hq, hq0⟩ := pres 4 h
    constructor
    · refine img_le_one S _ q.2.1 (fun π hπ => ?_)
      have := (det (hS π hπ) hq).1
      rw [hq0] at this; simp [c1] at this; exact this.symm
    · refine img_le_one S _ q.2.2 (fun π hπ => ?_)
      have := (det (hS π hπ) hq).2
      rw [hq0] at this; simp [c2] at this; exact this.symm
  have d5 : 5 ∈ Q.image Prod.fst → (S.image (fun π => π.2.2.2.1)).card ≤ 1 := by
    intro h
    obtain ⟨q, hq, hq0⟩ := pres 5 h
    refine img_le_one S _ q.2.1 (fun π hπ => ?_)
    have := (det (hS π hπ) hq).1
    rw [hq0] at this; simp [c1] at this; exact this.symm
  have ht : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  rcases comb _ hL with ⟨h0, h2⟩ | ⟨h0, h4⟩ | ⟨h2, h4⟩ | ⟨h0, h1, h5⟩ | ⟨h1, h2, h5⟩ | ⟨h1, h4⟩
  · obtain ⟨e1, e2⟩ := d0 h0; obtain ⟨-, e3⟩ := d2 h2
    calc S.card ≤ _ := hcard
      _ ≤ 1 * (1 * (1 * ((m + 1) * (m + 1)))) := by gcongr
      _ = _ := by ring
  · obtain ⟨e1, e2⟩ := d0 h0; obtain ⟨e4, e5⟩ := d4 h4
    calc S.card ≤ _ := hcard
      _ ≤ 1 * (1 * ((m + 1) * (1 * 1))) := by gcongr
      _ ≤ _ := by simpa using ht
  · obtain ⟨e1, e3⟩ := d2 h2; obtain ⟨e4, e5⟩ := d4 h4
    calc S.card ≤ _ := hcard
      _ ≤ 1 * ((m + 1) * (1 * (1 * 1))) := by gcongr
      _ ≤ _ := by simpa using ht
  · obtain ⟨e1, e2⟩ := d0 h0; have e4 := d5 h5
    calc S.card ≤ _ := hcard
      _ ≤ 1 * (1 * ((m + 1) * (1 * (m + 1)))) := by gcongr
      _ = _ := by ring
  · obtain ⟨e1, e3⟩ := d2 h2; have e4 := d5 h5
    calc S.card ≤ _ := hcard
      _ ≤ 1 * ((m + 1) * (1 * (1 * (m + 1)))) := by gcongr
      _ = _ := by ring
  · have e1 := d1 h1; obtain ⟨e4, e5⟩ := d4 h4
    calc S.card ≤ _ := hcard
      _ ≤ 1 * ((m + 1) * ((m + 1) * (1 * 1))) := by gcongr
      _ = _ := by ring

lemma cardV (m : ℕ) : Fintype.card (V m) = 6 * ((m + 1) * (m + 1)) := by
  simp [V, Fintype.card_prod]

lemma count {m C : ℕ} (hm : 6 * C < m + 1) (F : Finset (Finset (Fin (Fintype.card (V m)))))
    (hFc : F.card ≤ C * Fintype.card (V m)) (hF4 : ∀ Q ∈ F, Q.card = 4)
    (hP : ∀ π : T5 m, ∃ Q ∈ F, Q ⊆ Finset.univ.image (pn π)) : False := by
  set e := Fintype.equivFin (V m)
  have hcov : (Finset.univ : Finset (T5 m)) ⊆ F.biUnion
      (fun Q => Finset.univ.filter (fun π => Q.image e.symm ⊆ VS π)) := by
    intro π _
    obtain ⟨Q, hQ, hsub⟩ := hP π
    rw [Finset.mem_biUnion]
    refine ⟨Q, hQ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    intro q hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hsub hu)
    rw [← hk]
    simp [pn, VS, e]
  have h1 := Finset.card_le_card hcov
  have h2 := h1.trans Finset.card_biUnion_le
  have h3 : ∀ Q ∈ F, (Finset.univ.filter (fun π => Q.image e.symm ⊆ VS π)).card ≤
      (m + 1) * (m + 1) := by
    intro Q hQ
    refine key _ ?_
    rw [Finset.card_image_of_injective _ e.symm.injective]
    exact hF4 Q hQ
  have h4 := h2.trans (Finset.sum_le_sum h3)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at h4
  replace hFc : F.card ≤ C * (6 * ((m + 1) * (m + 1))) := by
    calc F.card ≤ C * Fintype.card (V m) := hFc
      _ = _ := by rw [cardV]
  have h5 : (m + 1) * ((m + 1) * ((m + 1) * ((m + 1) * (m + 1)))) ≤
      (C * (6 * ((m + 1) * (m + 1)))) * ((m + 1) * (m + 1)) :=
    h4.trans (Nat.mul_le_mul_right _ hFc)
  have hp : 0 < (m + 1) * (m + 1) * ((m + 1) * (m + 1)) := by positivity
  have h6 : (6 * C) * ((m + 1) * (m + 1) * ((m + 1) * (m + 1))) <
      (m + 1) * ((m + 1) * (m + 1) * ((m + 1) * (m + 1))) :=
    Nat.mul_lt_mul_of_pos_right hm hp
  nlinarith

end OMA.X_mo_325977

theorem OMA.solution : type_of% @OMA.S_mo_325977.main := by
  intro h
  obtain ⟨C, N, hCN⟩ := h 4 (by norm_num)
  obtain ⟨F, hFc, hF4, hFp⟩ := hCN (Fintype.card (OMA.X_mo_325977.V (6 * C + N)))
    (by rw [OMA.X_mo_325977.cardV]; nlinarith) _ (OMA.X_mo_325977.planar (6 * C + N))
  exact OMA.X_mo_325977.count (m := 6 * C + N) (C := C) (by omega) F hFc hF4
    (fun π => hFp _ (OMA.X_mo_325977.isPath π))
