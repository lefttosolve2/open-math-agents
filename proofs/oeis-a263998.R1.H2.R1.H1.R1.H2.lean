import OMAReductions.R_oeis_a263998_R1_H2_R1_H1_R1

-- Step oeis-a263998.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a263998.R1.H2.R1.H1.R1
-- Credit: @manolosake
-- H2 := ∀ n r : ℕ, r ≤ n → 0 < r →     (((Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter       (fun xy ↦ xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ))).card : ℤ) =         4 * (((Finset.range (n.sqrt + 1) ×ˢ Finset.range (n.sqrt + 1)).filter           (fun xy ↦ (xy.1 : ℤ) ^ 2 + 2 * (xy.2 : ℤ) ^ 2 = (r : ℤ))).card : ℤ) -           2 * (if r.sqrt ^ 2 = r then 1 else 0) -           2 * (if 2 * (r / 2).sqrt ^ 2 = r then 1 else 0)


open Finset

-- Reflect the negative half onto the strictly positive half.
private lemma reflect_count {α : Type} (s : Finset α) (f : α → ℤ) (g : α → α)
    (keep : ∀ a ∈ s, g a ∈ s) (inv : ∀ a, g (g a) = a)
    (neg : ∀ a, f (g a) = -f a) :
    (s.card : ℤ) = 2 * ((s.filter fun a => 0 ≤ f a).card : ℤ) -
      ((s.filter fun a => f a = 0).card : ℤ) := by
  let u := s.filter fun a => 0 ≤ f a
  have split := card_filter_add_card_filter_not (s := s) (fun a => 0 ≤ f a)
  have split' := card_filter_add_card_filter_not (s := u) (fun a => f a = 0)
  have zeros : (u.filter fun a => f a = 0) = s.filter fun a => f a = 0 := by
    ext a
    simp only [u, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_of_eq h.2.symm⟩, h.2⟩⟩
  have pairs : (s.filter fun a => ¬ 0 ≤ f a).card =
      (u.filter fun a => ¬ f a = 0).card := by
    apply card_bij' (fun a _ => g a) (fun a _ => g a)
    · intro a ha
      obtain ⟨h, h'⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨keep a h, by rw [neg]; omega⟩, by rw [neg]; omega⟩
    · intro a ha
      obtain ⟨h, h'⟩ := mem_filter.mp ha
      obtain ⟨ha, hf⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨keep a ha, by rw [neg]; omega⟩
    · exact fun a _ => inv a
    · exact fun a _ => inv a
  rw [zeros] at split'
  rw [pairs] at split
  change (s.card : ℤ) = 2 * (u.card : ℤ) - _
  change u.card + _ = s.card at split
  omega

private noncomputable def signed (r : ℕ) :=
  (Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r).filter
    (fun a => a.1 ^ 2 + 2 * a.2 ^ 2 = (r : ℤ))

private lemma mem_signed (x y : ℤ) (r : ℕ) :
    (x,y) ∈ signed r ↔ x^2 + 2*y^2 = (r : ℤ) := by
  simp only [signed, mem_filter, mem_product, mem_Icc]
  have h (a : ℤ) : a ≤ a^2 ∧ -a ≤ a^2 := by
    rcases le_or_gt a 0 with hn | hp
    · by_cases hz : a = 0
      · simp [hz]
      have : a ≤ -1 := by omega
      constructor <;> nlinarith
    · have : 1 ≤ a := by omega
      constructor <;> nlinarith
  constructor
  · exact fun h => h.2
  · intro e
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, e⟩ <;> nlinarith [h x, h y, sq_nonneg x, sq_nonneg y]

private noncomputable def rightHalf (r : ℕ) := (signed r).filter fun a => 0 ≤ a.1
private noncomputable def quadrant (r : ℕ) := (rightHalf r).filter fun a => 0 ≤ a.2
private noncomputable def vertical (r : ℕ) := (signed r).filter fun a => a.1 = 0

private lemma signed_split (r : ℕ) :
    ((signed r).card : ℤ) = 2 * ((rightHalf r).card : ℤ) - ((vertical r).card : ℤ) := by
  apply reflect_count (signed r) Prod.fst (fun a => (-a.1, a.2))
  · rintro ⟨x, y⟩ h
    simpa [mem_signed] using h
  · rintro ⟨x,y⟩
    simp
  · intro a; rfl

private lemma vertical_split (s : Finset (ℤ × ℤ))
    (keep : ∀ x y, (x,y) ∈ s → (x,-y) ∈ s) :
    (s.card : ℤ) = 2 * ((s.filter fun a => 0 ≤ a.2).card : ℤ) -
      ((s.filter fun a => a.2 = 0).card : ℤ) := by
  apply reflect_count s Prod.snd (fun a => (a.1, -a.2))
  · rintro ⟨x,y⟩ h; exact keep x y h
  · rintro ⟨x,y⟩; simp
  · intro a; rfl

private lemma quadrant_card (n r : ℕ) (hr : r ≤ n) :
    (quadrant r).card =
      ((range (n.sqrt + 1) ×ˢ range (n.sqrt + 1)).filter
        (fun a => (a.1 : ℤ)^2 + 2*(a.2 : ℤ)^2 = (r : ℤ))).card := by
  apply card_bij' (α := ℤ × ℤ) (β := ℕ × ℕ) (fun a _ => (a.1.toNat, a.2.toNat))
    (fun a _ => ((a.1 : ℤ), (a.2 : ℤ)))
  · rintro ⟨x,y⟩ h
    simp only [quadrant, rightHalf, mem_filter, mem_signed] at h
    obtain ⟨⟨he, hx⟩, hy⟩ := h
    simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff, Nat.le_sqrt',
      Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
    refine ⟨⟨?_, ?_⟩, he⟩
    · have : x^2 ≤ (r : ℤ) := by nlinarith [sq_nonneg y]
      have h' : (x.toNat : ℤ)^2 ≤ (r : ℤ) := by simpa [hx] using this
      exact le_trans (by exact_mod_cast h') hr
    · have : y^2 ≤ (r : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg y]
      have h' : (y.toNat : ℤ)^2 ≤ (r : ℤ) := by simpa [hy] using this
      exact le_trans (by exact_mod_cast h') hr
  · rintro ⟨x,y⟩ h
    simp only [quadrant, rightHalf, mem_filter, mem_signed]
    exact ⟨⟨(mem_filter.mp h).2, by simp⟩, by simp⟩
  · rintro ⟨x,y⟩ h
    simp only [quadrant, rightHalf, mem_filter] at h
    simp [h.1.2, h.2]
  · rintro ⟨x,y⟩ h; simp

private lemma sqrt_unique (x : ℤ) (h : 0 ≤ x) (r : ℕ) (e : x^2 = (r : ℤ)) :
    r.sqrt ^ 2 = r ∧ x = (r.sqrt : ℤ) := by
  have k : (x.toNat : ℤ)^2 = (r : ℤ) := by simpa [h] using e
  have m : x.toNat^2 = r := by exact_mod_cast k
  have u : r.sqrt = x.toNat := by rw [← m, Nat.sqrt_eq']
  exact ⟨by rw [u, m], by rw [u, Int.toNat_of_nonneg h]⟩

private lemma horizontal_card (r : ℕ) :
    (((rightHalf r).filter fun a => a.2 = 0).card : ℤ) =
      (if r.sqrt ^ 2 = r then 1 else 0) := by
  let s := (rightHalf r).filter fun a => a.2 = 0
  have onlyPt : ∀ a ∈ s, r.sqrt ^ 2 = r ∧ a = ((r.sqrt : ℤ), (0 : ℤ)) := by
    rintro ⟨x,y⟩ h
    simp only [s, rightHalf, mem_filter, mem_signed] at h
    obtain ⟨⟨he, hx⟩, rfl⟩ := h
    obtain ⟨e, rfl⟩ := sqrt_unique x hx r (by simpa using he)
    exact ⟨e, rfl⟩
  change (s.card : ℤ) = _
  split
  next h =>
    have hs : s = {((r.sqrt : ℤ), (0 : ℤ))} := by
      ext a
      rw [mem_singleton]
      refine ⟨fun ha => (onlyPt a ha).2, ?_⟩
      rintro rfl
      simp [s, rightHalf, mem_signed, ← Nat.cast_pow, h]
    simp [hs]
  next h =>
    have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun a ha => h (onlyPt a ha).1)
    simp [hs]

private lemma vertical_card (r : ℕ) (pos : 0 < r) :
    ((vertical r).card : ℤ) =
      2 * (if 2 * (r / 2).sqrt ^ 2 = r then 1 else 0) := by
  rw [vertical_split (vertical r) (by
    intro x y h
    simpa [vertical, mem_signed] using h)]
  have empty : ((vertical r).filter fun a => a.2 = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ h
    simp only [vertical, mem_filter, mem_signed] at h
    obtain ⟨⟨he,rfl⟩,rfl⟩ := h
    simp at he
    omega
  rw [empty, card_empty, Nat.cast_zero, sub_zero]
  let s := (vertical r).filter fun a => 0 ≤ a.2
  have onlyPt : ∀ a ∈ s, 2 * (r/2).sqrt^2 = r ∧ a = (0, ((r/2).sqrt : ℤ)) := by
    rintro ⟨x,y⟩ h
    simp only [s, vertical, mem_filter, mem_signed] at h
    obtain ⟨⟨he, rfl⟩, hy⟩ := h
    have e : 2*y^2 = (r : ℤ) := by simpa using he
    have ex : y^2 = ((r/2 : ℕ) : ℤ) := by omega
    obtain ⟨hh, hu⟩ := sqrt_unique y hy (r/2) ex
    subst y
    exact ⟨by exact_mod_cast e, rfl⟩
  change 2 * (s.card : ℤ) = _
  split
  next h =>
    have hs : s = {(0, ((r/2).sqrt : ℤ))} := by
      ext a
      rw [mem_singleton]
      refine ⟨fun ha => (onlyPt a ha).2, ?_⟩
      rintro rfl
      have he : 2 * ((r/2).sqrt : ℤ)^2 = (r : ℤ) := by exact_mod_cast h
      simp [s, vertical, mem_signed, he]
    simp [hs]
  next h =>
    have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun a ha => h (onlyPt a ha).1)
    simp [hs]

private theorem allSigns (n r : ℕ) (hr : r ≤ n) (pos : 0 < r) :
    ((signed r).card : ℤ) =
        4 * (((range (n.sqrt + 1) ×ˢ range (n.sqrt + 1)).filter
          (fun a => (a.1 : ℤ)^2 + 2*(a.2 : ℤ)^2 = (r : ℤ))).card : ℤ) -
          2 * (if r.sqrt ^ 2 = r then 1 else 0) -
          2 * (if 2 * (r / 2).sqrt ^ 2 = r then 1 else 0) := by
  rw [signed_split, vertical_card r pos, ← quadrant_card n r hr]
  have h := vertical_split (rightHalf r) (by
    intro x y h
    simpa [rightHalf, mem_signed] using h)
  rw [horizontal_card] at h
  unfold quadrant
  omega

theorem OMA.solution : OMA.R_oeis_a263998_R1_H2_R1_H1_R1.H2 := by
  exact fun n r h hr => allSigns n r h hr
