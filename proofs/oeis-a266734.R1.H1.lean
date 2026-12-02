import OMAReductions.R_oeis_a266734_R1
import Mathlib

/-!
For a word with no increasing subsequence of length four, a transposed growth diagram has at
most three rows. Its two boundaries are paths of horizontal strips of sizes one and two.
The local rule is the conjugate column-insertion rule for dual RSK′
(C. Krattenthaler, *Growth diagrams, and increasing and decreasing chains in fillings of Ferrers
shapes*, §4, <https://arxiv.org/abs/math/0510676>).
-/

open scoped BigOperators

namespace A266734

private abbrev Shape := ℕ × ℕ × ℕ

private def size (s : Shape) : ℕ := s.1 + s.2.1 + s.2.2

private def partition (s : Shape) : Prop := s.2.2 ≤ s.2.1 ∧ s.2.1 ≤ s.1

private def strip (a b : Shape) : Prop :=
  a.1 ≤ b.1 ∧ b.2.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1 ∧ b.2.2 ≤ a.2.1 ∧ a.2.2 ≤ b.2.2

private def edge (a b : Shape) (k : ℕ) : Prop :=
  strip a b ∧ size b = size a + k

instance (a b : Shape) : Decidable (strip a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

instance (a b : Shape) (k : ℕ) : Decidable (edge a b k) :=
  inferInstanceAs (Decidable (strip a b ∧ size b = size a + k))

private theorem strip_left {a b : Shape} (h : strip a b) : partition a := by
  obtain ⟨_, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨h₄.trans h₃, h₂.trans h₁⟩

private theorem strip_right {a b : Shape} (h : strip a b) : partition b := by
  obtain ⟨h₀, h₁, h₂, h₃, _⟩ := h
  exact ⟨h₃.trans h₂, h₁.trans h₀⟩

private theorem strip_refl {a : Shape} (h : partition a) : strip a a :=
  ⟨le_rfl, h.2, le_rfl, h.1, le_rfl⟩

private theorem size_add (a b : Shape) : size (a + b) = size a + size b := by
  simp only [size, Prod.fst_add, Prod.snd_add]
  omega

private theorem strip_size {a b : Shape} (h : strip a b) : size a ≤ size b := by
  rcases h with ⟨h₀, _, h₁, _, h₂⟩
  unfold size
  omega

private theorem eq_of_strip_size {a b : Shape} (h : strip a b) (hs : size a = size b) :
    a = b := by
  rcases h with ⟨h₀, _, h₁, _, h₂⟩
  simp only [size] at hs
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private def box (i : ℕ) : Shape :=
  (if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0)

private theorem box_size {i : ℕ} (hi : i < 3) : size (box i) = 1 := by
  interval_cases i <;> rfl

private theorem edge_one {a b : Shape} (h : edge a b 1) :
    ∃ i < 3, b = a + box i := by
  rcases h with ⟨⟨h₀, _, h₁, _, h₂⟩, hs⟩
  simp only [size] at hs
  by_cases h0 : a.1 < b.1
  · exact ⟨0, by decide, Prod.ext (by simp [box]; omega)
      (Prod.ext (by simp [box]; omega) (by simp [box]; omega))⟩
  by_cases h1 : a.2.1 < b.2.1
  · exact ⟨1, by decide, Prod.ext (by simp [box]; omega)
      (Prod.ext (by simp [box]; omega) (by simp [box]; omega))⟩
  · exact ⟨2, by decide, Prod.ext (by simp [box]; omega)
      (Prod.ext (by simp [box]; omega) (by simp [box]; omega))⟩

private def width (s : Shape) : ℕ :=
  if 0 < s.2.2 then 3 else if 0 < s.2.1 then 2 else if 0 < s.1 then 1 else 0

/-- The transposed column-insertion rule follows consecutive occupied intervals until the
first gap. The column index 3 starts insertion at the top of the diagram. -/
private def bump (a b : Shape) (k : ℕ) : ℕ :=
  if 3 ≤ k ∧ 0 < a.2.2 then 3 else
  if 2 ≤ k ∧ b.2.2 < a.2.1 then 2 else
  if 1 ≤ k ∧ b.2.1 < a.1 then 1 else 0

private def localRule (a b c d : Shape) (m : ℕ) : Prop :=
  (c = a ∧ d = b ∧ m = 0) ∨
    ∃ k ≤ 3, (if k = 3 then c = a ∧ m = 1 else c = a + box k ∧ m = 0) ∧
      bump a b k < 3 ∧ d = b + box (bump a b k)

private theorem local_size {a b c d : Shape} {m : ℕ} (h : localRule a b c d m) :
    size d + size a = size b + size c + m ∧ m ≤ 1 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨k, hk, hkc, hl, rfl⟩
  · simp [Nat.add_comm]
  rw [size_add, box_size hl]
  split_ifs at hkc with he
  · rcases hkc with ⟨rfl, rfl⟩
    omega
  · rcases hkc with ⟨rfl, rfl⟩
    rw [size_add, box_size (by omega : k < 3)]
    omega

set_option maxHeartbeats 4000000 in
private theorem bump_spec {a b : Shape} (hab : strip a b) {k : ℕ} (hk : k ≤ 3)
    (hc : strip a (a + box k)) (hfit : k = 3 → a.2.2 = 0) :
    let l := bump a b k
    l < 3 ∧ strip b (b + box l) ∧ strip (a + box k) (b + box l) ∧
    width (b + box l) = (if k = 3 then max (width b) (width a + 1)
      else max (width b) (width (a + box k))) := by
  intro l
  dsimp only [l]
  have hb := strip_right hab
  have ha := strip_left hab
  obtain ⟨a₀, a₁, a₂⟩ := a
  obtain ⟨b₀, b₁, b₂⟩ := b
  simp only [strip, partition] at hab hc ha hb
  interval_cases k <;> simp [bump, box, strip] at * <;>
    (try split_ifs) <;> simp [width] at * <;>
    (try split_ifs) <;> omega

set_option maxHeartbeats 4000000 in
private theorem local_forward {a b c : Shape} {m t : ℕ}
    (hab : strip a b) (hac : edge a c t) (ht : t + m ≤ 1) (hfit : m = 1 → a.2.2 = 0) :
    ∃ d, localRule a b c d m ∧ strip c d ∧ edge b d (t + m) ∧
      width d = (if m = 1 then max (width b) (width a + 1) else max (width b) (width c)) := by
  have ha := strip_left hab
  have hb := strip_right hab
  rcases Nat.eq_zero_or_pos t with rfl | ht'
  · have hca : a = c := eq_of_strip_size hac.1 (by simpa using hac.2.symm)
    subst c
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · have hwidth : width a ≤ width b := by
        rcases hab with ⟨h₀, _, h₁, _, h₂⟩
        unfold width
        split_ifs <;> omega
      exact ⟨b, Or.inl ⟨rfl, rfl, rfl⟩, hab, ⟨strip_refl hb, by simp⟩,
        by simp [max_eq_left hwidth]⟩
    · have hm : m = 1 := by omega
      subst m
      have hh : a + box 3 = a := by simp [box]
      have h := bump_spec hab (k := 3) (by decide)
        (hh.symm ▸ strip_refl ha) (fun _ => hfit rfl)
      dsimp only at h
      rw [hh] at h
      refine ⟨_, Or.inr ⟨3, by decide, by simp, h.1, rfl⟩, h.2.2.1, ⟨h.2.1, ?_⟩, ?_⟩
      · rw [size_add, box_size h.1]
      · simpa using h.2.2.2
  · obtain rfl : t = 1 := by omega
    obtain rfl : m = 0 := by omega
    obtain ⟨k, hk, rfl⟩ := edge_one hac
    have h := bump_spec hab (Nat.le_of_lt hk) hac.1 (by omega)
    dsimp only at h
    have hne : k ≠ 3 := by omega
    exact ⟨_, Or.inr ⟨k, by omega, by simp [hne], h.1, rfl⟩, h.2.2.1,
      ⟨h.2.1, by rw [size_add, box_size h.1]⟩, by simpa [hne] using h.2.2.2⟩

private theorem local_unique {a b c d d' : Shape} {m : ℕ}
    (h : localRule a b c d m) (h' : localRule a b c d' m) : d = d' := by
  have hsize := (local_size h).1
  have hsize' := (local_size h').1
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨k, hk, hkc, hl, rfl⟩
  · rcases h' with ⟨_, rfl, _⟩ | ⟨l, hl, _, hl', rfl⟩
    · rfl
    · rw [size_add, box_size hl'] at hsize'
      omega
  · rcases h' with ⟨rfl, rfl, rfl⟩ | ⟨j, hj, hjc, hjl, rfl⟩
    · rw [size_add, box_size hl] at hsize
      omega
    suffices k = j by rw [this]
    interval_cases k <;> interval_cases j <;> simp [box, Prod.ext_iff] at hkc hjc ⊢ <;> omega

private def backIndex (b c : Shape) (l : ℕ) : ℕ :=
  if b.1 < c.1 ∨ b.2.1 < c.2.1 ∨ b.2.2 < c.2.2 then l else
  if l = 0 ∧ b.2.1 < c.1 then 0 else
  if l ≤ 1 ∧ b.2.2 < c.2.1 then 1 else
  if 0 < c.2.2 then 2 else 3

private def birth (k : ℕ) : ℕ := if k = 3 then 1 else 0

private theorem back_candidate {b c : Shape} {k l : ℕ} (hk : k ≤ 3) (hl : l < 3)
    (hab : strip (c - box k) b) (hac : strip (c - box k) c)
    (hc : c = (c - box k) + box k) (hbl : bump (c - box k) b k = l) :
    strip (c - box k) b ∧ strip (c - box k) c ∧
      localRule (c - box k) b c (b + box l) (birth k) := by
  refine ⟨hab, hac, Or.inr ⟨k, hk, ?_, by rwa [hbl], by rw [hbl]⟩⟩
  by_cases h : k = 3
  · subst k
    refine ⟨Prod.ext (by simp [box]) (Prod.ext (by simp [box]) (by simp [box])), rfl⟩
  · rw [if_neg h]
    exact ⟨hc, if_neg h⟩

set_option maxHeartbeats 6000000 in
private theorem back_spec {b c : Shape} {l : ℕ} (hl : l < 3)
    (hbd : strip b (b + box l)) (hcd : strip c (b + box l)) :
    let k := backIndex b c l
    let a := c - box k
    strip a b ∧ strip a c ∧ localRule a b c (b + box l) (birth k) := by
  dsimp only
  interval_cases l <;> unfold backIndex <;> split_ifs <;>
    apply back_candidate <;>
    simp [box, strip, Prod.ext_iff, bump] at * <;>
    (try split_ifs) <;> omega

private theorem local_backward {b c d : Shape} {t : ℕ}
    (hbd : edge b d t) (hcd : strip c d) (ht : t ≤ 1) :
    ∃ a m, strip a b ∧ strip a c ∧ localRule a b c d m := by
  rcases Nat.eq_zero_or_pos t with rfl | ht'
  · have h : b = d := eq_of_strip_size hbd.1 (by simpa using hbd.2.symm)
    subst d
    exact ⟨c, 0, hcd, strip_refl (strip_left hcd), Or.inl ⟨rfl, rfl, rfl⟩⟩
  · obtain rfl : t = 1 := by omega
    obtain ⟨l, hl, rfl⟩ := edge_one hbd
    exact ⟨_, _, back_spec hl hbd.1 hcd⟩

private theorem local_back_unique {a a' b c d : Shape} {m m' : ℕ}
    (hab : strip a b) (hac : strip a c) (hab' : strip a' b) (hac' : strip a' c)
    (h : localRule a b c d m) (h' : localRule a' b c d m') : a = a' := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨k, hk, hkc, hl, hd⟩
  · rcases h' with ⟨rfl, _, _⟩ | ⟨j, hj, hjc, hjl, hd'⟩
    · rfl
    · have he := congrArg size hd'
      rw [size_add, box_size hjl] at he
      omega
  · rcases h' with ⟨rfl, rfl, rfl⟩ | ⟨j, hj, hjc, hjl, hd'⟩
    · have he := congrArg size hd
      rw [size_add, box_size hl] at he
      omega
    · have he : bump a b k = bump a' b j := by
        generalize bump a b k = l at *
        generalize bump a' b j = l' at *
        have he := add_left_cancel (hd.symm.trans hd')
        interval_cases l <;> interval_cases l' <;> simp [box] at he ⊢
      interval_cases k <;> interval_cases j <;>
        simp [box, strip, bump, Prod.ext_iff] at * <;>
        (try split_ifs at he) <;> omega

private def fillRow {α : Type} (p : ℕ → α) (q : α) (f : ℕ → α → α → α → α) : ℕ → α
  | 0 => q
  | j + 1 => f j (p j) (p (j + 1)) (fillRow p q f j)

private def fill {α : Type} (p q : ℕ → α) (f : ℕ → ℕ → α → α → α → α) :
    ℕ → ℕ → α
  | 0 => p
  | i + 1 => fillRow (fill p q f i) (q (i + 1)) (f i)

private theorem fill_step {α : Type} (p q : ℕ → α) (f : ℕ → ℕ → α → α → α → α) (i j : ℕ) :
    fill p q f (i + 1) (j + 1) =
      f i j (fill p q f i j) (fill p q f i (j + 1)) (fill p q f (i + 1) j) := rfl

private theorem fill_left {α : Type} (p q : ℕ → α) (f : ℕ → ℕ → α → α → α → α)
    (h : p 0 = q 0) (i : ℕ) : fill p q f i 0 = q i := by
  cases i
  · exact h
  · rfl

/-- A strictly increasing chain of length `k` in the rectangle of positions below `i` and
letters below `j`. -/
private def chain (w : ℕ → ℕ) (i j : ℕ) : ℕ → Prop
  | 0 => True
  | k + 1 => ∃ t < i, w t < j ∧ chain w t (w t) k

private theorem chain_mono {w : ℕ → ℕ} {i j i' j' k : ℕ}
    (hi : i ≤ i') (hj : j ≤ j') (h : chain w i j k) : chain w i' j' k := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨t, ht, hwt, hk⟩ := h
    exact ⟨t, ht.trans_le hi, hwt.trans_le hj, hk⟩

private theorem chain_step (w : ℕ → ℕ) (i j k : ℕ) :
    chain w (i + 1) (j + 1) (k + 1) ↔
      chain w i (j + 1) (k + 1) ∨ chain w (i + 1) j (k + 1) ∨
        (w i = j ∧ chain w i j k) := by
  constructor
  · rintro ⟨t, ht, hw, hc⟩
    by_cases hti : t < i
    · exact Or.inl ⟨t, hti, hw, hc⟩
    by_cases hwj : w t < j
    · exact Or.inr (Or.inl ⟨t, ht, hwj, hc⟩)
    have hti' : t = i := by omega
    subst t
    obtain rfl : w i = j := by omega
    exact Or.inr (Or.inr ⟨rfl, hc⟩)
  · rintro (h | h | ⟨he, h⟩)
    · exact chain_mono (Nat.le_succ _) le_rfl h
    · exact chain_mono le_rfl (Nat.le_succ _) h
    · exact ⟨i, Nat.lt_succ_self _, by omega, he.symm ▸ h⟩

private def best (w : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fill (fun _ => 0) (fun _ => 0) fun i j a b c =>
    max b (if w i = j then max c (a + 1) else c)

private theorem best_spec (w : ℕ → ℕ) (i j k : ℕ) : k ≤ best w i j ↔ chain w i j k := by
  induction i generalizing j k with
  | zero => cases k <;> simp [best, fill, chain]
  | succ i ih =>
    induction j generalizing k with
    | zero => cases k <;> simp [best, fill, fillRow, chain]
    | succ j ihj =>
      cases k with
      | zero => simp [chain]
      | succ k =>
        rw [chain_step]
        simp only [best, fill_step, le_max_iff]
        change (k + 1 ≤ best w i (j + 1) ∨
          k + 1 ≤ (if w i = j then max (best w (i + 1) j) (best w i j + 1)
            else best w (i + 1) j)) ↔ _
        by_cases he : w i = j
        · simp [he, ih, ihj]
        · simp [he, ih, ihj]

private def mark (w : ℕ → ℕ) (i j : ℕ) : ℕ := if w i = j then 1 else 0

private def before (w : ℕ → ℕ) (i j : ℕ) : ℕ := if w i < j then 1 else 0

private theorem before_succ (w : ℕ → ℕ) (i j : ℕ) :
    before w i (j + 1) = before w i j + mark w i j := by
  unfold before mark
  split_ifs <;> omega

private theorem before_le (w : ℕ → ℕ) (i j : ℕ) : before w i j ≤ 1 := by
  unfold before
  split_ifs <;> omega

private theorem best_cell (w : ℕ → ℕ) (i j : ℕ) :
    best w (i + 1) (j + 1) = if mark w i j = 1 then
      max (best w i (j + 1)) (best w i j + 1)
      else max (best w i (j + 1)) (best w (i + 1) j) := by
  unfold best at ⊢
  rw [fill_step]
  change max (best w i (j + 1)) (if w i = j then
    max (best w (i + 1) j) (best w i j + 1) else best w (i + 1) j) =
      (if mark w i j = 1 then max (best w i (j + 1)) (best w i j + 1)
        else max (best w i (j + 1)) (best w (i + 1) j))
  by_cases he : w i = j
  · have hbc : best w (i + 1) j ≤ best w i (j + 1) := by
      apply (best_spec w i (j + 1) _).mpr
      have hh := (best_spec w (i + 1) j _).mp (le_refl _)
      cases hx : best w (i + 1) j with
      | zero => trivial
      | succ k =>
        rw [hx] at hh
        obtain ⟨t, ht, hwt, hk⟩ := hh
        have hne : t ≠ i := fun h => (ne_of_lt hwt) (h.symm ▸ he)
        exact ⟨t, lt_of_le_of_ne (Nat.le_of_lt_succ ht) hne, hwt.trans (Nat.lt_succ_self _), hk⟩
    simp only [mark, he, if_true]
    rw [← max_assoc, max_eq_left hbc]
  · simp [mark, he]

private noncomputable def forwardCell (a b c : Shape) (m : ℕ) : Shape := by
  classical
  exact if h : ∃ d, localRule a b c d m then h.choose else b

private theorem forwardCell_eq {a b c d : Shape} {m : ℕ} (h : localRule a b c d m) :
    forwardCell a b c m = d := by
  classical
  have hex : ∃ d', localRule a b c d' m := ⟨d, h⟩
  rw [forwardCell, dif_pos hex]
  exact local_unique hex.choose_spec h

private noncomputable def wordGrid (w : ℕ → ℕ) : ℕ → ℕ → Shape :=
  fill (fun _ => 0) (fun _ => 0) fun i j a b c => forwardCell a b c (mark w i j)

private def HGood (g : ℕ → ℕ → Shape) (i j : ℕ) : Prop :=
  ∀ k, j = k + 1 → strip (g i k) (g i j)

private def CellGood (g : ℕ → ℕ → Shape) (M : ℕ → ℕ → ℕ) (i j : ℕ) : Prop :=
  ∀ k l, i = k + 1 → j = l + 1 → localRule (g k l) (g k j) (g i l) (g i j) (M k l)

private theorem wordGrid_ok {w : ℕ → ℕ} {m n : ℕ} (havoid : ¬ chain w m n 4) :
    ∀ i ≤ m, ∀ j ≤ n,
      HGood (wordGrid w) i j ∧
      (∀ k, i = k + 1 → edge (wordGrid w k j) (wordGrid w i j) (before w k j)) ∧
      CellGood (wordGrid w) (mark w) i j ∧ width (wordGrid w i j) = best w i j := by
  have hz : strip (0 : Shape) 0 := by decide
  have hleft (i : ℕ) : wordGrid w i 0 = 0 := fill_left _ _ _ rfl i
  have htop (j : ℕ) : wordGrid w 0 j = 0 := rfl
  have hw0 : width (0 : Shape) = 0 := rfl
  intro i
  induction i with
  | zero =>
    intro hi j hj
    refine ⟨fun k hk => ?_, by omega, by intro k; omega, ?_⟩
    · simpa only [htop] using hz
    · simp [htop, hw0, best, fill]
  | succ i ih =>
    intro hi j
    induction j with
    | zero =>
      intro _
      refine ⟨by intro k hk; omega, ?_, by intro k l; omega, ?_⟩
      · intro k hk
        have hki : k = i := by omega
        subst k
        simpa [hleft, edge, before, size] using hz
      · rw [hleft, hw0]
        rfl
    | succ j ihj =>
      intro hj
      have hi' : i ≤ m := by omega
      have hj' : j ≤ n := by omega
      obtain ⟨hab, _, _, hwb⟩ := ih hi' (j + 1) hj
      obtain ⟨_, _, _, hwa⟩ := ih hi' j hj'
      obtain ⟨_, hac, _, hwc⟩ := ihj hj'
      have hfit : mark w i j = 1 → (wordGrid w i j).2.2 = 0 := by
        intro hm
        have he : w i = j := by
          by_contra hne
          simp [mark, hne] at hm
        by_contra hpos
        have hw : width (wordGrid w i j) = 3 := by simp [width, Nat.pos_of_ne_zero hpos]
        have hchain : chain w i j 3 := (best_spec w i j 3).mp (by omega)
        apply havoid
        exact ⟨i, by omega, by omega, he.symm ▸ hchain⟩
      obtain ⟨d, hd, hcd, hbd, hwidth⟩ := local_forward (hab j rfl) (hac i rfl)
        (by rw [← before_succ]; exact before_le _ _ _) hfit
      have he : wordGrid w (i + 1) (j + 1) = d := (fill_step _ _ _ i j).trans (forwardCell_eq hd)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hk
        obtain rfl : k = j := by omega
        simpa only [he] using hcd
      · intro k hk
        obtain rfl : k = i := by omega
        simpa only [he, before_succ] using hbd
      · intro k l hk hl
        obtain rfl : k = i := by omega
        obtain rfl : l = j := by omega
        simpa only [he] using hd
      · rw [he, hwidth, hwa, hwb, hwc]
        exact (best_cell w i j).symm

private structure Diagram (m n : ℕ) (g : ℕ → ℕ → Shape) (M : ℕ → ℕ → ℕ) : Prop where
  top : ∀ j ≤ n, g 0 j = 0
  left : ∀ i ≤ m, g i 0 = 0
  horiz : ∀ i ≤ m, ∀ j < n, strip (g i j) (g i (j + 1))
  vert : ∀ i < m, ∀ j ≤ n, strip (g i j) (g (i + 1) j) ∧ size (g (i + 1) j) ≤ size (g i j) + 1
  cell : ∀ i < m, ∀ j < n, localRule (g i j) (g i (j + 1)) (g (i + 1) j) (g (i + 1) (j + 1)) (M i j)

private theorem wordDiagram {w : ℕ → ℕ} {m n : ℕ} (havoid : ¬ chain w m n 4) :
    Diagram m n (wordGrid w) (mark w) := by
  have h := wordGrid_ok havoid
  refine ⟨fun _ _ => rfl, fun i _ => fill_left _ _ _ rfl i, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact (h i hi (j + 1) (by omega)).1 j rfl
  · intro i hi j hj
    obtain ⟨hs, he⟩ := (h (i + 1) (by omega) j hj).2.1 i rfl
    exact ⟨hs, he.trans_le (Nat.add_le_add_left (before_le _ _ _) _)⟩
  · intro i hi j hj
    exact (h (i + 1) (by omega) (j + 1) (by omega)).2.2.1 i j rfl rfl

private theorem vert_sum {m n : ℕ} {g M} (h : Diagram m n g M) {i : ℕ} (hi : i < m) :
    ∀ j ≤ n, size (g (i + 1) j) = size (g i j) + ∑ l ∈ Finset.range j, M i l := by
  intro j
  induction j with
  | zero => intro _; simp [h.left i (by omega), h.left (i + 1) (by omega), size]
  | succ j ih =>
    intro hj
    have hc := (local_size (h.cell i hi j (by omega))).1
    rw [Finset.sum_range_succ]
    have := ih (by omega : j ≤ n)
    omega

private theorem horiz_sum {m n : ℕ} {g M} (h : Diagram m n g M) {j : ℕ} (hj : j < n) :
    ∀ i ≤ m, size (g i (j + 1)) = size (g i j) + ∑ k ∈ Finset.range i, M k j := by
  intro i
  induction i with
  | zero => intro _; simp [h.top j (by omega), h.top (j + 1) (by omega), size]
  | succ i ih =>
    intro hi
    have hc := (local_size (h.cell i (by omega) j hj)).1
    rw [Finset.sum_range_succ]
    have := ih (by omega : i ≤ m)
    omega

private theorem diagram_forward_unique {m n : ℕ} {g g' M M'} (h : Diagram m n g M)
    (h' : Diagram m n g' M') (hm : ∀ i < m, ∀ j < n, M i j = M' i j) :
    ∀ i ≤ m, ∀ j ≤ n, g i j = g' i j := by
  intro i
  induction i with
  | zero => intro hi j hj; rw [h.top j hj, h'.top j hj]
  | succ i ih =>
    intro hi j
    induction j with
    | zero => intro hj; rw [h.left _ hi, h'.left _ hi]
    | succ j ihj =>
      intro hj
      have hi' : i < m := by omega
      have hj' : j < n := by omega
      have hh := h.cell i hi' j hj'
      rw [ih (by omega) j (by omega), ih (by omega) (j + 1) hj, ihj (by omega), hm i hi' j hj'] at hh
      exact local_unique hh (h'.cell i hi' j hj')

private theorem local_width {a b c d : Shape} {m : ℕ}
    (hab : strip a b) (hac : strip a c) (hmax : size d ≤ size b + 1)
    (h : localRule a b c d m) :
    width d = if m = 1 then max (width b) (width a + 1) else max (width b) (width c) := by
  have hs := (local_size h).1
  have ht := strip_size hac
  have ht' : (size c - size a) + m ≤ 1 := by omega
  have hf : m = 1 → a.2.2 = 0 := by
    intro hm
    subst m
    rcases h with ⟨_, _, he⟩ | ⟨k, hk, hkc, hl, _⟩
    · omega
    by_cases he : k = 3
    · subst k
      by_contra hne
      simp [bump, Nat.pos_of_ne_zero hne] at hl
    · simp [he] at hkc
  obtain ⟨d', hd', _, _, hw⟩ := local_forward hab ⟨hac, by omega⟩ ht' hf
  rwa [← local_unique h hd'] at hw

private theorem diagram_avoids {m n : ℕ} {g w} (h : Diagram m n g (mark w)) :
    ¬ chain w m n 4 := by
  have hw : ∀ i ≤ m, ∀ j ≤ n, width (g i j) = best w i j := by
    intro i
    induction i with
    | zero =>
      intro hi j hj
      rw [h.top j hj]
      rfl
    | succ i ih =>
      intro hi j
      induction j with
      | zero => intro hj; rw [h.left _ hi]; rfl
      | succ j ihj =>
        intro hj
        have hi' : i < m := by omega
        have hj' : j < n := by omega
        have hh := local_width (h.horiz i (by omega) j hj')
          (h.vert i hi' j (by omega)).1 (h.vert i hi' (j + 1) hj).2 (h.cell i hi' j hj')
        rw [hh, ih (by omega) (j + 1) hj, ih (by omega) j (by omega), ihj (by omega)]
        exact (best_cell w i j).symm
  intro hc
  have hk := (best_spec w m n 4).mpr hc
  rw [← hw m le_rfl n le_rfl] at hk
  unfold width at hk
  split_ifs at hk <;> omega

private def entry (a b c d : Shape) : ℕ := size d + size a - (size b + size c)

private theorem entry_eq {a b c d : Shape} {k : ℕ} (h : localRule a b c d k) :
    entry a b c d = k := by
  have hh := (local_size h).1
  unfold entry
  omega

private noncomputable def backwardCell (b c d : Shape) : Shape := by
  classical
  exact if h : ∃ a k, strip a b ∧ strip a c ∧ localRule a b c d k then h.choose else 0

private theorem backwardCell_spec {b c d : Shape} (hbd : strip b d) (hcd : strip c d)
    (hs : size d ≤ size b + 1) :
    let a := backwardCell b c d
    strip a b ∧ strip a c ∧ size c ≤ size a + 1 ∧ localRule a b c d (entry a b c d) := by
  classical
  have hdf := strip_size hbd
  have h := local_backward (t := size d - size b) ⟨hbd, by omega⟩ hcd (by omega)
  dsimp only
  rw [backwardCell, dif_pos h]
  obtain ⟨k, hab, hac, hk⟩ := h.choose_spec
  have hsize := (local_size hk).1
  exact ⟨hab, hac, by omega, entry_eq hk ▸ hk⟩

private noncomputable def reverseGrid (p q : ℕ → Shape) : ℕ → ℕ → Shape :=
  fill p q fun _ _ d c b => backwardCell b c d

private theorem reverseGrid_ok {m n : ℕ} {p q : ℕ → Shape}
    (hcorner : p 0 = q 0)
    (hp : ∀ j < n, strip (p (j + 1)) (p j))
    (hq : ∀ i < m, strip (q (i + 1)) (q i) ∧ size (q i) ≤ size (q (i + 1)) + 1) :
    ∀ i ≤ m, ∀ j ≤ n,
      (∀ k, j = k + 1 → strip (reverseGrid p q i j) (reverseGrid p q i k)) ∧
      (∀ k, i = k + 1 → strip (reverseGrid p q i j) (reverseGrid p q k j) ∧
        size (reverseGrid p q k j) ≤ size (reverseGrid p q i j) + 1) ∧
      (∀ k l, i = k + 1 → j = l + 1 →
        let a := reverseGrid p q i j
        let b := reverseGrid p q i l
        let c := reverseGrid p q k j
        let d := reverseGrid p q k l
        localRule a b c d (entry a b c d)) := by
  have hl (i : ℕ) : reverseGrid p q i 0 = q i := fill_left _ _ _ hcorner i
  intro i
  induction i with
  | zero =>
    intro hi j hj
    refine ⟨?_, by omega, by intro k; omega⟩
    intro k hk
    subst j
    exact hp k (by omega)
  | succ i ih =>
    intro hi j
    induction j with
    | zero =>
      intro _
      refine ⟨by omega, ?_, by intro k l; omega⟩
      intro k hk
      have hki : k = i := by omega
      subst k
      simpa only [hl] using hq i (by omega)
    | succ j ihj =>
      intro hj
      have hh := (ih (by omega) (j + 1) hj).1 j rfl
      obtain ⟨hv, hs⟩ := (ihj (by omega)).2.1 i rfl
      have hc := backwardCell_spec hv hh hs
      have he : reverseGrid p q (i + 1) (j + 1) =
          backwardCell (reverseGrid p q (i + 1) j) (reverseGrid p q i (j + 1))
            (reverseGrid p q i j) := rfl
      dsimp only at hc
      rw [← he] at hc
      refine ⟨fun k hk => ?_, fun k hk => ?_, fun k l hk hl' => ?_⟩
      · obtain rfl : k = j := by omega
        exact hc.1
      · obtain rfl : k = i := by omega
        exact ⟨hc.2.1, hc.2.2.1⟩
      · obtain rfl : k = i := by omega
        obtain rfl : l = j := by omega
        exact hc.2.2.2

private theorem eq_zero_of_strip {a : Shape} (h : strip a 0) : a = 0 := by
  have hs := strip_size h
  exact eq_of_strip_size h (by change size a ≤ 0 at hs; exact Nat.eq_zero_of_le_zero hs)

private theorem diagram_backward_unique {m n : ℕ} {g g' M M'} (h : Diagram m n g M)
    (h' : Diagram m n g' M') (hm : ∀ j ≤ n, g m j = g' m j)
    (hn : ∀ i ≤ m, g i n = g' i n) : ∀ i ≤ m, ∀ j ≤ n, g i j = g' i j := by
  suffices hh : ∀ i ≤ m, ∀ j ≤ n, g (m - i) (n - j) = g' (m - i) (n - j) by
    intro i hi j hj
    simpa [Nat.sub_sub_self hi, Nat.sub_sub_self hj] using
      hh (m - i) (Nat.sub_le _ _) (n - j) (Nat.sub_le _ _)
  intro i
  induction i with
  | zero => intro hi j hj; simpa using hm (n - j) (by omega)
  | succ i ih =>
    intro hi j
    induction j with
    | zero => intro hj; simpa using hn (m - (i + 1)) (by omega)
    | succ j ihj =>
      intro hj
      let k := m - (i + 1)
      let l := n - (j + 1)
      have hk : k < m := by dsimp [k]; omega
      have hl : l < n := by dsimp [l]; omega
      have hks : k + 1 = m - i := by dsimp [k]; omega
      have hls : l + 1 = n - j := by dsimp [l]; omega
      have hb : g k (l + 1) = g' k (l + 1) := by rw [hls]; exact ihj (by omega)
      have hc : g (k + 1) l = g' (k + 1) l := by rw [hks]; exact ih (by omega) _ hj
      have hd : g (k + 1) (l + 1) = g' (k + 1) (l + 1) := by
        rw [hks, hls]
        exact ih (by omega) _ (by omega)
      have h₁ := h.horiz k (by omega) l hl
      have h₂ := (h.vert k hk l (by omega)).1
      have h₃ := h.cell k hk l hl
      rw [hb] at h₁
      rw [hc] at h₂
      rw [hb, hc, hd] at h₃
      exact local_back_unique h₁ h₂ (h'.horiz k (by omega) l hl) (h'.vert k hk l (by omega)).1
        h₃ (h'.cell k hk l hl)

private theorem diagram_from_boundary {m n : ℕ} {p q : ℕ → Shape}
    (hcorner : p n = q m) (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hp : ∀ j < n, strip (p j) (p (j + 1)))
    (hq : ∀ i < m, edge (q i) (q (i + 1)) 1) :
    ∃ g M, Diagram m n g M ∧ (∀ j ≤ n, g m j = p j) ∧ (∀ i ≤ m, g i n = q i) := by
  let R := reverseGrid (fun j => p (n - j)) (fun i => q (m - i))
  have hR : ∀ i ≤ m, ∀ j ≤ n,
      (∀ k, j = k + 1 → strip (R i j) (R i k)) ∧
      (∀ k, i = k + 1 → strip (R i j) (R k j) ∧ size (R k j) ≤ size (R i j) + 1) ∧
      (∀ k l, i = k + 1 → j = l + 1 →
        localRule (R i j) (R i l) (R k j) (R k l) (entry (R i j) (R i l) (R k j) (R k l))) := by
    apply reverseGrid_ok
    · simpa using hcorner
    · intro j hj
      have hjs : n - (j + 1) + 1 = n - j := by omega
      simpa only [hjs] using hp (n - (j + 1)) (by omega)
    · intro i hi
      have his : m - (i + 1) + 1 = m - i := by omega
      obtain ⟨hstrip, hsize⟩ := hq (m - (i + 1)) (by omega)
      rw [his] at hstrip hsize
      exact ⟨hstrip, hsize.le⟩
  have hRtop : ∀ j ≤ n, R m j = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      dsimp [R, reverseGrid]
      rw [fill_left _ _ _ (by simpa using hcorner), Nat.sub_self, hq0]
    | succ j ih =>
      intro hj
      apply eq_zero_of_strip
      rw [← ih (by omega)]
      exact (hR m le_rfl _ hj).1 j rfl
  have hRleft : ∀ i ≤ m, R i n = 0 := by
    intro i
    induction i with
    | zero => intro _; change p (n - n) = 0; simpa using hp0
    | succ i ih =>
      intro hi
      apply eq_zero_of_strip
      rw [← ih (by omega)]
      exact ((hR _ hi n le_rfl).2.1 i rfl).1
  let g : ℕ → ℕ → Shape := fun i j => R (m - i) (n - j)
  let M : ℕ → ℕ → ℕ := fun i j => entry (g i j) (g i (j + 1)) (g (i + 1) j) (g (i + 1) (j + 1))
  have hdiff (a b : ℕ) (h : b < a) : a - b = (a - (b + 1)) + 1 := by omega
  refine ⟨g, M, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj; simpa [g] using hRtop (n - j) (by omega)
  · intro i hi; simpa [g] using hRleft (m - i) (by omega)
  · intro i hi j hj
    exact (hR _ (by omega) _ (by omega)).1 _ (hdiff n j hj)
  · intro i hi j hj
    exact (hR _ (by omega) _ (by omega)).2.1 _ (hdiff m i hi)
  · intro i hi j hj
    exact (hR _ (by omega) _ (by omega)).2.2 _ _ (hdiff m i hi) (hdiff n j hj)
  · intro j hj
    change R (m - m) (n - j) = p j
    rw [Nat.sub_self]
    change p (n - (n - j)) = p j
    rw [Nat.sub_sub_self hj]
  · intro i hi
    change R (m - i) (n - n) = q i
    rw [Nat.sub_self]
    dsimp [R, reverseGrid]
    rw [fill_left _ _ _ (by simpa using hcorner), Nat.sub_sub_self hi]

private abbrev Path (s : Shape) (r n : ℕ) :=
  {p : ℕ → Shape // p 0 = s ∧ (∀ j < n, edge (p j) (p (j + 1)) r) ∧
    ∀ j, n ≤ j → p j = p n}

private def pathEnd {s : Shape} {r n : ℕ} (p : Path s r n) : Shape := p.1 n

private theorem path_size {s : Shape} {r n : ℕ} (p : Path s r n) :
    ∀ i ≤ n, size (p.1 i) = size s + i * r := by
  intro i
  induction i with
  | zero => intro _; simp [p.2.1]
  | succ i ih =>
    intro hi
    rw [(p.2.2.1 i (by omega)).2, ih (by omega), Nat.succ_mul, add_assoc]

private def clamp (n : ℕ) (f : ℕ → Shape) (j : ℕ) : Shape := f (min j n)

private theorem clamp_of_le {n : ℕ} {f : ℕ → Shape} {j : ℕ} (h : j ≤ n) :
    clamp n f j = f j := by simp [clamp, min_eq_left h]

private def ofBoundary {s : Shape} {r n : ℕ} (f : ℕ → Shape) (h0 : f 0 = s)
    (h : ∀ j < n, edge (f j) (f (j + 1)) r) : Path s r n :=
  ⟨clamp n f, by simpa [clamp] using h0, fun j hj => by
      rw [clamp_of_le (by omega : j ≤ n), clamp_of_le (by omega : j + 1 ≤ n)]
      exact h j hj,
    fun j hj => by simp [clamp, min_eq_right hj]⟩

private abbrev PathPair (m n : ℕ) :=
  {pq : Path 0 1 m × Path 0 2 n // pathEnd pq.1 = pathEnd pq.2}

private def wordAt {m n : ℕ} (w : Fin m → Fin n) (i : ℕ) : ℕ :=
  if hi : i < m then (w ⟨i, hi⟩).val else n

private theorem wordAt_val {m n : ℕ} (w : Fin m → Fin n) (i : Fin m) :
    wordAt w i = (w i).val := dif_pos i.isLt

private def avoids {m n : ℕ} (w : Fin m → Fin n) : Prop :=
  ¬ ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ w i < w j ∧ w j < w k ∧ w k < w l

private abbrev Words (m n : ℕ) :=
  {w : Fin m → Fin n // (∀ v, (Finset.univ.filter fun i => w i = v).card = 2) ∧ avoids w}

private theorem word_chain {m n : ℕ} (w : Fin m → Fin n) :
    (¬ chain (wordAt w) m n 4) ↔ avoids w := by
  constructor
  · rintro h ⟨i, j, k, l, hij, hjk, hkl, hwi, hwj, hwk⟩
    apply h
    exact ⟨l.val, l.isLt, by simpa only [wordAt_val] using (w l).isLt,
      k.val, hkl, by simpa only [wordAt_val] using Fin.lt_def.mp hwk,
      j.val, hjk, by simpa only [wordAt_val] using Fin.lt_def.mp hwj,
      i.val, hij, by simpa only [wordAt_val] using Fin.lt_def.mp hwi, trivial⟩
  · rintro h ⟨l, hl, _, k, hk, hwk, j, hj, hwj, i, hi, hwi, _⟩
    let l' : Fin m := ⟨l, hl⟩
    let k' : Fin m := ⟨k, hk.trans hl⟩
    let j' : Fin m := ⟨j, hj.trans k'.isLt⟩
    let i' : Fin m := ⟨i, hi.trans j'.isLt⟩
    apply h
    refine ⟨i', j', k', l', hi, hj, hk, ?_, ?_, ?_⟩
    · change wordAt w (i' : ℕ) < wordAt w (j' : ℕ) at hwi
      exact Fin.lt_def.mpr (by simpa only [wordAt_val] using hwi)
    · change wordAt w (j' : ℕ) < wordAt w (k' : ℕ) at hwj
      exact Fin.lt_def.mpr (by simpa only [wordAt_val] using hwj)
    · change wordAt w (k' : ℕ) < wordAt w (l' : ℕ) at hwk
      exact Fin.lt_def.mpr (by simpa only [wordAt_val] using hwk)

private theorem mark_row {m n : ℕ} (w : Fin m → Fin n) {i : ℕ} (hi : i < m) :
    ∑ j ∈ Finset.range n, mark (wordAt w) i j = 1 := by
  have he : wordAt w i < n := by simp [wordAt, hi]
  rw [Finset.sum_eq_single (wordAt w i)]
  · simp [mark]
  · intro j _ hj
    simp [mark, Ne.symm hj]
  · intro hh
    exact (hh (Finset.mem_range.mpr he)).elim

private theorem mark_column {m n : ℕ} (w : Fin m → Fin n) {j : ℕ} (hj : j < n) :
    ∑ i ∈ Finset.range m, mark (wordAt w) i j =
      (Finset.univ.filter fun i => w i = ⟨j, hj⟩).card := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => mark (wordAt w) i j)]
  simp only [mark, wordAt_val, ← Fin.val_inj]
  rw [← Finset.sum_filter]
  simp

private theorem single_entry {f : ℕ → ℕ} {n : ℕ} (h : ∑ j ∈ Finset.range n, f j = 1) :
    ∃ j < n, ∀ k < n, f k = if j = k then 1 else 0 := by
  have hne : ∑ j ∈ Finset.range n, f j ≠ 0 := by omega
  obtain ⟨j, hj, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hjv : f j = 1 := by
    have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hj
    omega
  refine ⟨j, Finset.mem_range.mp hj, fun k hk => ?_⟩
  split_ifs with he
  · simpa [he] using hjv
  · have hin : k ∈ Finset.range n := Finset.mem_range.mpr hk
    have hsub : ({j, k} : Finset ℕ) ⊆ Finset.range n := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := f) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair he, h, hjv] at hle
    omega


private noncomputable def wordsPath {m n : ℕ} (w : Words m n) : PathPair m n := by
  let g := wordGrid (wordAt w.val)
  have hg : Diagram m n g (mark (wordAt w.val)) := wordDiagram ((word_chain w.val).mpr w.2.2)
  let p : Path 0 1 m := ofBoundary (fun i => g i n) (hg.top n le_rfl) fun i hi => by
    exact ⟨(hg.vert i hi n le_rfl).1, by rw [vert_sum hg hi n le_rfl, mark_row w.val hi]⟩
  let q : Path 0 2 n := ofBoundary (g m) (hg.left m le_rfl) fun j hj => by
    exact ⟨hg.horiz m le_rfl j hj,
      by rw [horiz_sum hg hj m le_rfl, mark_column w.val hj, w.2.1]⟩
  refine ⟨(p, q), ?_⟩
  change pathEnd p = pathEnd q
  dsimp only [pathEnd, p, q, ofBoundary]
  rw [clamp_of_le le_rfl, clamp_of_le le_rfl]

private theorem wordsPath_bijective (m n : ℕ) : Function.Bijective (wordsPath (m := m) (n := n)) := by
  constructor
  · intro u v huv
    have hu := wordDiagram ((word_chain u.val).mpr u.2.2)
    have hv := wordDiagram ((word_chain v.val).mpr v.2.2)
    have hh := diagram_backward_unique hu hv
      (fun j hj => by
        have h := congrArg (fun pq : PathPair m n => pq.val.2.val j) huv
        simpa [wordsPath, ofBoundary, clamp_of_le hj] using h)
      (fun i hi => by
        have h := congrArg (fun pq : PathPair m n => pq.val.1.val i) huv
        simpa [wordsPath, ofBoundary, clamp_of_le hi] using h)
    apply Subtype.ext
    funext i
    apply Fin.ext
    let j := (u.val i).val
    have hj : j < n := (u.val i).isLt
    have hu' := entry_eq (hu.cell i i.isLt j hj)
    have hv' := entry_eq (hv.cell i i.isLt j hj)
    rw [hh i i.isLt.le j hj.le, hh i i.isLt.le (j + 1) (by omega),
      hh (i + 1) (by omega : i.val + 1 ≤ m) j hj.le,
      hh (i + 1) (by omega : i.val + 1 ≤ m) (j + 1) (by omega), hv'] at hu'
    have hm : mark (wordAt v.val) i j = 1 := by
      simpa only [mark, wordAt_val, show (u.val i).val = j from rfl, if_true] using hu'
    by_contra he
    have hjne : (v.val i).val ≠ j := Ne.symm he
    simp [mark, wordAt_val, hjne] at hm
  · rintro ⟨⟨p, q⟩, he⟩
    change pathEnd p = pathEnd q at he
    obtain ⟨g, M, hg, hp, hq⟩ := diagram_from_boundary he.symm q.2.1 p.2.1
      (fun j hj => (q.2.2.1 j hj).1) p.2.2.1
    have hRows : ∀ i < m, ∑ j ∈ Finset.range n, M i j = 1 := by
      intro i hi
      have hh := vert_sum hg hi n le_rfl
      rw [hq i hi.le, hq (i + 1) (by omega)] at hh
      have hp := (p.2.2.1 i hi).2
      exact Nat.add_left_cancel (hh.symm.trans hp)
    classical
    let w : Fin m → Fin n := fun i =>
      ⟨(single_entry (hRows i i.isLt)).choose, (single_entry (hRows i i.isLt)).choose_spec.1⟩
    have hmark : ∀ i < m, ∀ j < n, M i j = mark (wordAt w) i j := by
      intro i hi j hj
      let i' : Fin m := ⟨i, hi⟩
      change M i j = mark (wordAt w) (i' : ℕ) j
      rw [mark, wordAt_val]
      exact (single_entry (hRows i hi)).choose_spec.2 j hj
    have hg' : Diagram m n g (mark (wordAt w)) :=
      ⟨hg.top, hg.left, hg.horiz, hg.vert, fun i hi j hj => hmark i hi j hj ▸ hg.cell i hi j hj⟩
    have haw := diagram_avoids hg'
    have hcount (j : Fin n) : (Finset.univ.filter fun i => w i = j).card = 2 := by
      have hh := horiz_sum hg' j.isLt m le_rfl
      rw [hp j j.isLt.le, hp (j + 1) (by omega : j.val + 1 ≤ n), mark_column w j.isLt] at hh
      have hb := (q.2.2.1 j j.isLt).2
      exact Nat.add_left_cancel (hh.symm.trans hb)
    let u : Words m n := ⟨w, hcount, (word_chain w).mp haw⟩
    have hg'' := wordDiagram haw
    have hh := diagram_forward_unique hg'' hg' (fun _ _ _ _ => rfl)
    refine ⟨u, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · funext i
      change clamp m (fun i => wordGrid (wordAt w) i n) i = p.val i
      rw [clamp, hh _ (Nat.min_le_right _ _) n le_rfl, hq _ (Nat.min_le_right _ _)]
      by_cases hi : i ≤ m
      · rw [min_eq_left hi]
      · rw [min_eq_right (by omega), p.2.2.2 i (by omega)]
    · funext j
      change clamp n (wordGrid (wordAt w) m) j = q.val j
      rw [clamp, hh m le_rfl _ (Nat.min_le_right _ _), hp _ (Nat.min_le_right _ _)]
      by_cases hj : j ≤ n
      · rw [min_eq_left hj]
      · rw [min_eq_right (by omega), q.2.2.2 j (by omega)]

private theorem finite_bounded_shape (B : ℕ) : Finite {s : Shape // size s ≤ B} := by
  let f (s : {s : Shape // size s ≤ B}) : Fin (B + 1) × Fin (B + 1) × Fin (B + 1) := by
    have hs := s.2
    unfold size at hs
    exact (⟨s.val.1, by omega⟩, ⟨s.val.2.1, by omega⟩, ⟨s.val.2.2, by omega⟩)
  apply Finite.of_injective f
  intro s t h
  exact Subtype.ext (Prod.ext
    (congrArg (fun u : Fin (B + 1) × Fin (B + 1) × Fin (B + 1) => u.1.val) h)
    (congrArg (fun u : Fin (B + 1) × Fin (B + 1) × Fin (B + 1) => (u.2.1.val, u.2.2.val)) h))

private noncomputable instance pathFintype (s : Shape) (r n : ℕ) : Fintype (Path s r n) := by
  letI := finite_bounded_shape (size s + n * r)
  refine @Fintype.ofFinite _ ?_
  let f (p : Path s r n) (i : Fin (n + 1)) : {u : Shape // size u ≤ size s + n * r} :=
    ⟨p.val i, (path_size p i (by omega)).trans_le
      (Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega)) _)⟩
  apply Finite.of_injective f
  intro p q h
  apply Subtype.ext
  funext i
  by_cases hi : i ≤ n
  · exact congrArg Subtype.val (congrFun h ⟨i, by omega⟩)
  · rw [p.2.2.2 i (by omega), q.2.2.2 i (by omega)]
    exact congrArg Subtype.val (congrFun h ⟨n, by omega⟩)

private noncomputable instance pathPairFintype (m n : ℕ) : Fintype (PathPair m n) := by
  classical
  infer_instance

private abbrev Next (s : Shape) (r : ℕ) := {u : Shape // edge s u r}

private noncomputable instance nextFintype (s : Shape) (r : ℕ) : Fintype (Next s r) := by
  letI := finite_bounded_shape (size s + r)
  refine @Fintype.ofFinite _ ?_
  exact Finite.of_injective (fun u : Next s r => (⟨u.val, u.2.2.le⟩ : {v : Shape // size v ≤ size s + r}))
    (fun _ _ h => Subtype.ext (congrArg (fun u : {v : Shape // size v ≤ size s + r} => u.val) h))

private instance path_zero (s : Shape) (r : ℕ) : Unique (Path s r 0) :=
  { default := ⟨fun _ => s, rfl, by omega, by simp⟩
    uniq := fun p => Subtype.ext (funext fun i => (p.2.2.2 i (Nat.zero_le _)).trans p.2.1) }

private def pathCons (s : Shape) (r n : ℕ) :
    Path s r (n + 1) ≃ Σ u : Next s r, Path u.val r n where
  toFun p :=
    ⟨⟨p.val 1, by simpa only [p.2.1] using p.2.2.1 0 (Nat.zero_lt_succ n)⟩,
      ⟨fun i => p.val (i + 1), rfl, fun i hi => p.2.2.1 (i + 1) (by omega),
        fun i hi => p.2.2.2 (i + 1) (by omega)⟩⟩
  invFun x := by
    let f : ℕ → Shape
      | 0 => s
      | i + 1 => x.2.val i
    refine ⟨f, rfl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => change edge s (x.2.val 0) r; rw [x.2.2.1]; exact x.1.2
      | succ i => exact x.2.2.2.1 i (by omega)
    · intro i hi
      cases i with
      | zero => omega
      | succ i => exact x.2.2.2.2 i (by omega)
  left_inv p := Subtype.ext (funext fun i => by cases i; exact p.2.1.symm; rfl)
  right_inv x := by
    obtain ⟨⟨u, hu⟩, ⟨f, h0, hf⟩⟩ := x
    change f 0 = u at h0
    subst u
    rfl

/-! Alternants of shifted shapes realize the two strip operators in the Laurent algebra. -/

private abbrev Laurent := AddMonoidAlgebra ℚ (ℤ × ℤ)

private def exponent (d : ℤ) (s : Shape) : ℤ × ℤ :=
  (d * ((s.1 : ℤ) - s.2.2), d * ((s.2.1 : ℤ) - s.2.2))

private theorem exponent_add (d : ℤ) (s t : Shape) :
    exponent d (s + t) = exponent d s + exponent d t := by
  apply Prod.ext <;> simp [exponent, Nat.cast_add] <;> ring

private noncomputable def mono (d : ℤ) (s : Shape) : Laurent :=
  AddMonoidAlgebra.single (exponent d s) 1

private theorem mono_add (d : ℤ) (s t : Shape) : mono d (s + t) = mono d s * mono d t := by
  simp [mono, exponent_add]

private def permShape (s : Shape) (i : Fin 6) : Shape :=
  ![s, (s.2.1, s.1, s.2.2), (s.1, s.2.2, s.2.1), (s.2.2, s.2.1, s.1),
    (s.2.1, s.2.2, s.1), (s.2.2, s.1, s.2.1)] i

private def sign (i : Fin 6) : ℚ := ![1, -1, -1, -1, 1, 1] i

private noncomputable def alt (d : ℤ) (s : Shape) : Laurent :=
  ∑ i : Fin 6, AddMonoidAlgebra.single (exponent d (permShape s i)) (sign i)

private theorem permShape_add (s t : Shape) (i : Fin 6) :
    permShape (s + t) i = permShape s i + permShape t i := by
  fin_cases i <;> rfl

private theorem alt_expand (d : ℤ) (a b c : ℕ) :
    alt d (a, b, c) = mono d (a, b, c) - mono d (b, a, c) - mono d (a, c, b) -
      mono d (c, b, a) + mono d (b, c, a) + mono d (c, a, b) := by
  simp [alt, Fin.sum_univ_succ, permShape, sign, mono, AddMonoidAlgebra.single_neg]
  abel

private theorem alt_swap₀₁ (d : ℤ) (a b c : ℕ) :
    alt d (a, b, c) = -alt d (b, a, c) := by
  simp only [alt_expand]
  abel

private theorem alt_swap₁₂ (d : ℤ) (a b c : ℕ) :
    alt d (a, b, c) = -alt d (a, c, b) := by
  simp only [alt_expand]
  abel

private theorem alt_zero₀₁ (d : ℤ) (s : Shape) (h : s.1 = s.2.1) : alt d s = 0 := by
  obtain ⟨a, b, c⟩ := s
  change a = b at h
  subst b
  simp only [alt_expand]
  abel

private theorem alt_zero₁₂ (d : ℤ) (s : Shape) (h : s.2.1 = s.2.2) : alt d s = 0 := by
  obtain ⟨a, b, c⟩ := s
  change b = c at h
  subst c
  simp only [alt_expand]
  abel

private def shift : Shape := (2, 1, 0)

private abbrev Choice (two : Bool) := Fin (if two then 6 else 3)

private abbrev amount (two : Bool) : ℕ := if two then 2 else 1

private def step : (two : Bool) → Choice two → Shape
  | false, i => ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i
  | true, i => ![(2, 0, 0), (0, 2, 0), (1, 1, 0), (0, 0, 2), (0, 1, 1), (1, 0, 1)] i

private theorem step_size (two : Bool) (i : Choice two) : size (step two i) = amount two := by
  cases two <;> fin_cases i <;> rfl

private theorem step_injective (two : Bool) : Function.Injective (step two) := by
  intro i j h
  cases two <;> fin_cases i <;> fin_cases j <;> simp [step] at h ⊢

private theorem step_exists (two : Bool) (s : Shape) (h : size s = amount two) :
    ∃ i : Choice two, step two i = s := by
  obtain ⟨a, b, c⟩ := s
  cases two <;> simp [size, amount] at h
  · have hh : a = 1 ∧ b = 0 ∧ c = 0 ∨ a = 0 ∧ b = 1 ∧ c = 0 ∨
        a = 0 ∧ b = 0 ∧ c = 1 := by omega
    rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · have hh : a = 2 ∧ b = 0 ∧ c = 0 ∨ a = 0 ∧ b = 2 ∧ c = 0 ∨ a = 1 ∧ b = 1 ∧ c = 0 ∨
        a = 0 ∧ b = 0 ∧ c = 2 ∨ a = 0 ∧ b = 1 ∧ c = 1 ∨ a = 1 ∧ b = 0 ∧ c = 1 := by omega
    rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private noncomputable def nextEquiv (s : Shape) (two : Bool) :
    {i : Choice two // strip s (s + step two i)} ≃ Next s (amount two) := by
  let f (i : {i : Choice two // strip s (s + step two i)}) : Next s (amount two) :=
    ⟨s + step two i.val, i.2, by rw [size_add, step_size]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (step_injective two (add_left_cancel (congrArg Subtype.val h)))
  · intro u
    have hu := u.2.1
    let t : Shape := u.val - s
    have ht : s + t = u.val := by
      obtain ⟨h₀, _, h₁, _, h₂⟩ := hu
      exact Prod.ext (by simp [t]; omega)
        (Prod.ext (by simp [t]; omega) (by simp [t]; omega))
    have hts : size t = amount two := by
      have hh := u.2.2
      rw [← ht, size_add] at hh
      omega
    obtain ⟨i, hi⟩ := step_exists two t hts
    have he : s + step two i = u.val := by rw [hi, ht]
    exact ⟨⟨i, he.symm ▸ hu⟩, Subtype.ext he⟩

private noncomputable def stripPoly (d : ℤ) (two : Bool) : Laurent :=
  ∑ i : Choice two, mono d (step two i)

private theorem stripPoly_perm (d : ℤ) (two : Bool) (i : Fin 6) :
    (∑ j : Choice two, mono d (permShape (step two j) i)) = stripPoly d two := by
  cases two <;> fin_cases i <;>
    simp [stripPoly, Choice, Fin.sum_univ_succ, step, permShape] <;> ac_rfl

private theorem stripPoly_alt (d : ℤ) (two : Bool) (s : Shape) :
    stripPoly d two * alt d s = ∑ j : Choice two, alt d (s + step two j) := by
  unfold alt
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← stripPoly_perm d two i, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp [mono, permShape_add, exponent_add, add_comm]

private theorem strip_step (s t : Shape) :
    strip s (s + t) ↔ s.2.1 + t.2.1 ≤ s.1 ∧ s.2.2 + t.2.2 ≤ s.2.1 := by
  simp [strip]

private noncomputable def shiftedAlt (d : ℤ) (s t : Shape) : Laurent :=
  alt d (s + shift + t)

private theorem pieri_single₁ (d : ℤ) (s : Shape) (h : partition s) :
    shiftedAlt d s (0, 1, 0) =
      (if s.2.1 < s.1 then shiftedAlt d s (0, 1, 0) else 0) := by
  split_ifs with he
  · rfl
  · have hh := h.2
    apply alt_zero₀₁
    change s.1 + 2 = s.2.1 + 1 + 1
    omega

private theorem pieri_single₂ (d : ℤ) (s : Shape) (h : partition s) (k : ℕ) :
    shiftedAlt d s (k, 0, 1) =
      (if s.2.2 < s.2.1 then shiftedAlt d s (k, 0, 1) else 0) := by
  split_ifs with he
  · rfl
  · have hh := h.1
    apply alt_zero₁₂
    change s.2.1 + 1 = s.2.2 + 1
    omega

private theorem pieri_pair₀₁ (d : ℤ) (s : Shape) (h : partition s) :
    shiftedAlt d s (0, 2, 0) + shiftedAlt d s (1, 1, 0) =
      (if s.2.1 + 2 ≤ s.1 then shiftedAlt d s (0, 2, 0) else 0) +
      (if s.2.1 < s.1 then shiftedAlt d s (1, 1, 0) else 0) := by
  obtain ⟨_, h⟩ := h
  by_cases h₂ : s.2.1 + 2 ≤ s.1
  · simp [h₂, show s.2.1 < s.1 by omega]
  by_cases h₁ : s.2.1 < s.1
  · have hz : shiftedAlt d s (0, 2, 0) = 0 := by
      apply alt_zero₀₁
      simp [shift]
      omega
    simp [h₂, h₁, hz]
  · have he : s.1 = s.2.1 := by omega
    have hs : shiftedAlt d s (0, 2, 0) = -shiftedAlt d s (1, 1, 0) := by
      change alt d (s.1 + 2, s.2.1 + 1 + 2, s.2.2) =
        -alt d (s.1 + 2 + 1, s.2.1 + 1 + 1, s.2.2)
      refine (alt_swap₀₁ d _ _ _).trans (congrArg (fun u => -alt d u) ?_)
      exact Prod.ext (show s.2.1 + 1 + 2 = s.1 + 2 + 1 by omega)
        (Prod.ext (show s.1 + 2 = s.2.1 + 1 + 1 by omega) rfl)
    simp [h₂, h₁, hs]

private theorem pieri_pair₁₂ (d : ℤ) (s : Shape) (h : partition s) :
    shiftedAlt d s (0, 0, 2) + shiftedAlt d s (0, 1, 1) =
      (if s.2.2 + 2 ≤ s.2.1 then shiftedAlt d s (0, 0, 2) else 0) +
      (if s.2.1 < s.1 ∧ s.2.2 < s.2.1 then shiftedAlt d s (0, 1, 1) else 0) := by
  obtain ⟨h₀, h₁⟩ := h
  by_cases hpos : s.2.2 < s.2.1
  · have hA : shiftedAlt d s (0, 0, 2) =
        (if s.2.2 + 2 ≤ s.2.1 then shiftedAlt d s (0, 0, 2) else 0) := by
      split_ifs with he
      · rfl
      · apply alt_zero₁₂
        simp [shift]
        omega
    have hB : shiftedAlt d s (0, 1, 1) =
        (if s.2.1 < s.1 then shiftedAlt d s (0, 1, 1) else 0) := by
      split_ifs with he
      · rfl
      · apply alt_zero₀₁
        simp [shift]
        omega
    simp only [hpos, and_true]
    exact congrArg₂ (· + ·) hA hB
  · have he : s.2.2 = s.2.1 := by omega
    have hs : shiftedAlt d s (0, 0, 2) = -shiftedAlt d s (0, 1, 1) := by
      change alt d (s.1 + 2, s.2.1 + 1, s.2.2 + 2) =
        -alt d (s.1 + 2, s.2.1 + 1 + 1, s.2.2 + 1)
      refine (alt_swap₁₂ d _ _ _).trans (congrArg (fun u => -alt d u) ?_)
      exact Prod.ext rfl (Prod.ext (show s.2.2 + 2 = s.2.1 + 1 + 1 by omega)
        (show s.2.1 + 1 = s.2.2 + 1 by omega))
    simp [hpos, show ¬ s.2.2 + 2 ≤ s.2.1 by omega, hs]

private theorem pieri (d : ℤ) (two : Bool) (s : Shape) (hs : partition s) :
    stripPoly d two * alt d (s + shift) = ∑ u : Next s (amount two), alt d (u.val + shift) := by
  classical
  rw [stripPoly_alt]
  rw [← (nextEquiv s two).sum_comp (fun u : Next s (amount two) => alt d (u.val + shift))]
  change (∑ i : Choice two, alt d (s + shift + step two i)) =
    ∑ i : {i : Choice two // strip s (s + step two i)}, alt d (s + step two i.val + shift)
  simp_rw [show ∀ x : Shape, s + x + shift = s + shift + x by intro x; ac_rfl]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Choice two => strip s (s + step two i)))
    (by intro i; simp) (fun i => alt d (s + shift + step two i)), Finset.sum_filter]
  change (∑ i : Choice two, shiftedAlt d s (step two i)) =
    ∑ i : Choice two, if strip s (s + step two i) then shiftedAlt d s (step two i) else 0
  rcases hs with ⟨h₀, h₁⟩
  cases two with
  | false =>
    simp [Choice, Fin.sum_univ_succ, step, strip_step, h₀, h₁]
    rw [← pieri_single₁ d s ⟨h₀, h₁⟩, ← pieri_single₂ d s ⟨h₀, h₁⟩ 0]
  | true =>
    simp [Choice, Fin.sum_univ_succ, step, strip_step, h₀, h₁]
    rw [← pieri_single₂ d s ⟨h₀, h₁⟩ 1]
    have hA := pieri_pair₀₁ d s ⟨h₀, h₁⟩
    have hB := pieri_pair₁₂ d s ⟨h₀, h₁⟩
    linear_combination hA + hB

private theorem pathEnd_partition {s : Shape} {r n : ℕ} (p : Path s r n)
    (hs : partition s) : partition (pathEnd p) := by
  cases n with
  | zero => simpa [pathEnd, p.2.1] using hs
  | succ n => exact strip_right (p.2.2.1 n (Nat.lt_succ_self _)).1

private theorem stripPoly_pow (d : ℤ) (two : Bool) (n : ℕ) (s : Shape) (hs : partition s) :
    (stripPoly d two)^n * alt d (s + shift) =
      ∑ p : Path s (amount two) n, alt d (pathEnd p + shift) := by
  classical
  induction n generalizing s with
  | zero =>
    simp [pathEnd, (default : Path s (amount two) 0).2.1]
  | succ n ih =>
    rw [pow_succ, mul_assoc, pieri d two s hs, Finset.mul_sum]
    rw [← (pathCons s (amount two) n).symm.sum_comp (fun p => alt d (pathEnd p + shift)),
      Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro u _
    exact ih u.val (strip_right u.2.1)

private def strictShape (a : Shape) : Prop := a.2.2 < a.2.1 ∧ a.2.1 < a.1

private theorem shift_strict {a : Shape} (h : partition a) : strictShape (a + shift) := by
  obtain ⟨h₁, h₂⟩ := h
  simp [strictShape, shift]
  omega

set_option maxHeartbeats 4000000 in
private theorem matching_terms {a b : Shape} (ha : strictShape a) (hb : strictShape b)
    (hs : size a = size b) (i j : Fin 6) :
    exponent 1 (permShape a i) + exponent (-1) (permShape b j) = 0 ↔ a = b ∧ i = j := by
  constructor
  · intro h
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    clear h
    obtain ⟨a₀, a₁, a₂⟩ := a
    obtain ⟨b₀, b₁, b₂⟩ := b
    fin_cases i <;> fin_cases j <;>
      simp [exponent, permShape, strictShape, size, Prod.ext_iff] at * <;> omega
  · rintro ⟨rfl, rfl⟩
    apply Prod.ext <;> simp [exponent, sub_eq_add_neg, add_assoc]

private noncomputable def ct : Laurent →ₗ[ℚ] ℚ :=
  (Finsupp.lapply (0, 0)).comp (AddMonoidAlgebra.coeffLinearEquiv ℚ (S := ℚ)
    (M := ℤ × ℤ)).toLinearMap

private theorem ct_single (a : ℤ × ℤ) (r : ℚ) :
    ct (AddMonoidAlgebra.single a r) = if a = 0 then r else 0 := by
  change (AddMonoidAlgebra.single a r).coeff (0, 0) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rfl

private theorem sign_square (i : Fin 6) : sign i * sign i = 1 := by
  fin_cases i <;> norm_num [sign]

private theorem alt_inner {a b : Shape} (ha : strictShape a) (hb : strictShape b)
    (hs : size a = size b) :
    ct (alt 1 a * alt (-1) b) = if a = b then 6 else 0 := by
  classical
  calc
    _ = ∑ i : Fin 6, ∑ j : Fin 6, if a = b ∧ i = j then sign i * sign j else 0 := by
      simp only [alt, Finset.sum_mul, Finset.mul_sum, map_sum, AddMonoidAlgebra.single_mul_single,
        ct_single, matching_terms ha hb hs]
      exact Finset.sum_comm
    _ = _ := by
      by_cases h : a = b
      · simp only [h, true_and, if_true]
        have he (i j : Fin 6) :
            (if i = j then sign i * sign j else 0) = if j = i then (1 : ℚ) else 0 := by
          by_cases h' : j = i
          · subst j
            simp [sign_square]
          · simp [h', Ne.symm h']
        simp_rw [he, Finset.sum_ite_eq']
        norm_num
      · simp [h]

private theorem scaled_paths (n : ℕ) :
    (1 / 6 : ℚ) * ct ((stripPoly 1 false)^(2 * n) * (stripPoly (-1) true)^n *
      (alt 1 shift * alt (-1) shift)) = (Fintype.card (PathPair (2 * n) n) : ℚ) := by
  classical
  have h0 : partition (0 : Shape) := ⟨le_rfl, le_rfl⟩
  rw [show (stripPoly 1 false) ^ (2 * n) * (stripPoly (-1) true) ^ n *
      (alt 1 shift * alt (-1) shift) =
      ((stripPoly 1 false) ^ (2 * n) * alt 1 (0 + shift)) *
      ((stripPoly (-1) true) ^ n * alt (-1) (0 + shift)) by simp only [zero_add]; ring]
  rw [stripPoly_pow 1 false _ _ h0, stripPoly_pow (-1) true _ _ h0]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  have hterm (p : Path 0 1 (2 * n)) (q : Path 0 2 n) :
      (1 / 6 : ℚ) * ct (alt 1 (pathEnd p + shift) * alt (-1) (pathEnd q + shift)) =
      if pathEnd p = pathEnd q then 1 else 0 := by
    have hsz : size (pathEnd p + shift) = size (pathEnd q + shift) := by
      rw [size_add, size_add]
      unfold pathEnd
      rw [path_size p _ le_rfl, path_size q _ le_rfl]
      omega
    rw [alt_inner (shift_strict (pathEnd_partition p h0)) (shift_strict (pathEnd_partition q h0)) hsz]
    have he : pathEnd p + shift = pathEnd q + shift ↔ pathEnd p = pathEnd q := by
      exact add_right_cancel_iff
    by_cases h : pathEnd p = pathEnd q
    · norm_num [h, he.mpr h]
    · norm_num [h, mt he.mp h]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  let matchEnd (pq : Path 0 1 (2 * n) × Path 0 2 n) : Prop :=
    pathEnd pq.1 = pathEnd pq.2
  calc
    _ = ∑ pq, if matchEnd pq then (1 : ℚ) else 0 :=
      (Fintype.sum_prod_type (fun pq => if matchEnd pq then (1 : ℚ) else 0)).symm
    _ = ∑ _ : PathPair (2 * n) n, (1 : ℚ) := by
      refine (Finset.sum_filter matchEnd (fun _ => (1 : ℚ))).symm.trans ?_
      exact Finset.sum_subtype _ (by intro pq; simp [matchEnd]) _
    _ = _ := by simp

private theorem mono_coords (d : ℤ) (a b c : ℕ) :
    mono d (a, b, c) = (mono d (1, 0, 0))^a * (mono d (0, 1, 0))^b * (mono d (0, 0, 1))^c := by
  simp only [mono, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  apply Prod.ext <;> simp [exponent, Prod.smul_mk] <;> ring

private theorem stripPoly_one (d : ℤ) :
    stripPoly d false = mono d (1, 0, 0) + mono d (0, 1, 0) + mono d (0, 0, 1) := by
  simp [stripPoly, Choice, Fin.sum_univ_succ, step, add_assoc]

private theorem stripPoly_two (d : ℤ) :
    let x := mono d (1, 0, 0)
    let y := mono d (0, 1, 0)
    let z := mono d (0, 0, 1)
    stripPoly d true = (x + y + z)^2 - (x*y + x*z + y*z) := by
  dsimp only
  change mono d (2, 0, 0) + (mono d (0, 2, 0) + (mono d (1, 1, 0) +
    (mono d (0, 0, 2) + (mono d (0, 1, 1) + (mono d (1, 0, 1) + 0))))) = _
  rw [mono_coords d 2 0 0, mono_coords d 0 2 0, mono_coords d 1 1 0,
    mono_coords d 0 0 2, mono_coords d 0 1 1, mono_coords d 1 0 1]
  ring

private theorem delta (d : ℤ) :
    let x := mono d (1, 0, 0)
    let y := mono d (0, 1, 0)
    let z := mono d (0, 0, 1)
    alt d shift = (x - y) * (x - z) * (y - z) := by
  dsimp only [shift]
  rw [alt_expand]
  rw [mono_coords d 2 1 0, mono_coords d 1 2 0, mono_coords d 2 0 1,
    mono_coords d 0 1 2, mono_coords d 1 0 2, mono_coords d 0 2 1]
  ring

private noncomputable def lx := mono 1 (1, 0, 0)
private noncomputable def ly := mono 1 (0, 1, 0)
private noncomputable def lz := mono 1 (0, 0, 1)

private theorem lx_eq : lx = AddMonoidAlgebra.single (1, 0) 1 := rfl
private theorem ly_eq : ly = AddMonoidAlgebra.single (0, 1) 1 := rfl
private theorem lz_eq : lz = AddMonoidAlgebra.single (-1, -1) 1 := rfl

private theorem xyz : lx * ly * lz = 1 := by
  rw [lx_eq, ly_eq, lz_eq]
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]
  change AddMonoidAlgebra.single (0 : ℤ × ℤ) 1 = (1 : Laurent)
  rfl

private theorem reverse_x : mono (-1) (1, 0, 0) = ly * lz := by
  rw [ly_eq, lz_eq, AddMonoidAlgebra.single_mul_single, mul_one]
  rfl

private theorem reverse_y : mono (-1) (0, 1, 0) = lx * lz := by
  rw [lx_eq, lz_eq, AddMonoidAlgebra.single_mul_single, mul_one]
  rfl

private theorem reverse_z : mono (-1) (0, 0, 1) = lx * ly := by
  rw [lx_eq, ly_eq, AddMonoidAlgebra.single_mul_single, mul_one]
  rfl

private theorem stripPoly_inv :
    stripPoly (-1) true = (lx * ly + lx * lz + ly * lz)^2 - (lx + ly + lz) := by
  have hxy : (ly * lz) * (lx * lz) = lz := calc
    _ = (lx * ly * lz) * lz := by ring
    _ = _ := by rw [xyz, one_mul]
  have hxz : (ly * lz) * (lx * ly) = ly := calc
    _ = (lx * ly * lz) * ly := by ring
    _ = _ := by rw [xyz, one_mul]
  have hyz : (lx * lz) * (lx * ly) = lx := calc
    _ = (lx * ly * lz) * lx := by ring
    _ = _ := by rw [xyz, one_mul]
  have h := stripPoly_two (-1)
  dsimp only at h
  rw [reverse_x, reverse_y, reverse_z, hxy, hxz, hyz] at h
  rw [h]
  ring

private noncomputable def weight : Laurent :=
  (-(1 / 6) : ℚ) • ((lx - ly)^2 * (lx - lz)^2 * (ly - lz)^2)

private theorem weight_alt :
    weight = (1 / 6 : ℚ) • (alt 1 shift * alt (-1) shift) := by
  have hd := delta 1
  have hdi := delta (-1)
  dsimp only at hd hdi
  change alt 1 shift = (lx - ly) * (lx - lz) * (ly - lz) at hd
  rw [reverse_x, reverse_y, reverse_z] at hdi
  have he : (ly * lz - lx * lz) * (ly * lz - lx * ly) * (lx * lz - lx * ly) =
      -((lx - ly) * (lx - lz) * (ly - lz)) := calc
    _ = -(lx * ly * lz) * ((lx - ly) * (lx - lz) * (ly - lz)) := by ring
    _ = _ := by rw [xyz, neg_one_mul]
  have hsq : (lx - ly)^2 * (lx - lz)^2 * (ly - lz)^2 =
      ((lx - ly) * (lx - lz) * (ly - lz)) * ((lx - ly) * (lx - lz) * (ly - lz)) := by
    simp only [pow_two]
    ac_rfl
  rw [he] at hdi
  rw [weight, hd, hdi, mul_neg, smul_neg, neg_smul, hsq]

private noncomputable def sub : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Laurent :=
  MvPolynomial.aeval (R := ℚ) fun i => if i = 0 then lx + ly + lz else lx*ly + lx*lz + ly*lz

private theorem ct_word_count (n : ℕ) :
    ct (weight * sub (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)^2 *
      (MvPolynomial.X (1 : Fin 2)^2 - MvPolynomial.X (0 : Fin 2)))^n)) =
      (OMA.S_oeis_a266734.a n : ℚ) := by
  classical
  have hx : sub (MvPolynomial.X (0 : Fin 2)) = stripPoly 1 false := by
    rw [stripPoly_one]
    simp [sub, lx, ly, lz]
  have hy : sub (MvPolynomial.X (1 : Fin 2)) = lx*ly + lx*lz + ly*lz := by
    simp [sub]
  have hx' : stripPoly 1 false = lx + ly + lz := stripPoly_one 1
  simp only [map_pow, map_mul, map_sub, hy, hx]
  rw [show (lx * ly + lx * lz + ly * lz)^2 - stripPoly 1 false = stripPoly (-1) true by
      rw [hx', stripPoly_inv],
    mul_pow, ← pow_mul, weight_alt, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [mul_comm (alt 1 shift * alt (-1) shift), scaled_paths]
  have hcard : Fintype.card (Words (2 * n) n) = OMA.S_oeis_a266734.a n := by
    rw [Fintype.card_subtype, OMA.S_oeis_a266734.a]
    congr 1
    ext w
    simp [avoids]
  rw [← Fintype.card_congr (Equiv.ofBijective _ (wordsPath_bijective (2 * n) n)), hcard]

end A266734

theorem OMA.solution : OMA.R_oeis_a266734_R1.H1 := by
  intro n
  exact A266734.ct_word_count n
