import OMAStatements.S_mo_243955
import Mathlib

/-- If the number of edges reaches the degree bound, every left vertex has exactly
`n + 1 - k` neighbours; hence the non-neighbours of `a i j` are exactly the other
right endpoints of matching `i`, and every left vertex has two distinct neighbours. -/
lemma OMA.mo243955_key (n k m : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (E : Fin n → Fin n → Prop) (a b : Fin m → Fin k ↪ Fin n)
    (hinj : Function.Injective (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)))
    (hE : ∀ x y, E x y ↔ ∃ i j, (a i j, b i j) = (x, y))
    (hind : ∀ i j l, E (a i j) (b i l) ↔ j = l)
    (hcard : n * (n + 1 - k) ≤ m * k) :
    (∀ i j y, ¬ E (a i j) y → ∃ l, b i l = y) ∧
      (∀ x, ∃ y1 y2, y1 ≠ y2 ∧ E x y1 ∧ E x y2) := by
  classical
  -- the number of edges is `m * k`
  have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2)).card = m * k := by
    have himg : Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2)
        = Finset.univ.image (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
      exact hE x y
    rw [himg, Finset.card_image_of_injective _ hinj]
    simp
  -- double counting
  have h2 : (Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2)).card
      = ∑ x : Fin n, (Finset.univ.filter (fun y => E x y)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  -- complement count
  have hcompl : ∀ x : Fin n, (Finset.univ.filter (fun y => E x y)).card
      + (Finset.univ.filter (fun y => ¬ E x y)).card = n := by
    intro x
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun y => E x y)
    simpa using this
  -- the other right endpoints of a matching through `x` are non-neighbours
  have hsub : ∀ i j, (Finset.univ.erase j).image (b i)
      ⊆ Finset.univ.filter (fun y => ¬ E (a i j) y) := by
    intro i j z hz
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hz
    obtain ⟨l, hl, rfl⟩ := hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hind]
    exact fun h => hl h.symm
  have hsubcard : ∀ i j, ((Finset.univ.erase j).image (b i)).card = k - 1 := by
    intro i j
    rw [Finset.card_image_of_injective _ (b i).injective,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  -- degree bound
  have h3 : ∀ x : Fin n, (Finset.univ.filter (fun y => E x y)).card ≤ n + 1 - k := by
    intro x
    by_cases hx : ∃ y, E x y
    · obtain ⟨y, hy⟩ := hx
      obtain ⟨i, j, hij⟩ := (hE x y).1 hy
      have hxa : a i j = x := (Prod.ext_iff.1 hij).1
      have hc := Finset.card_le_card (hsub i j)
      rw [hsubcard, hxa] at hc
      have := hcompl x
      omega
    · have hemp : Finset.univ.filter (fun y => E x y) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro y _ hy
        exact hx ⟨y, hy⟩
      rw [hemp]
      simp
  -- equality everywhere
  have h4 : ∀ x : Fin n, (Finset.univ.filter (fun y => E x y)).card = n + 1 - k := by
    by_contra hne
    push_neg at hne
    obtain ⟨x0, hx0⟩ := hne
    have hlt : ∑ x : Fin n, (Finset.univ.filter (fun y => E x y)).card
        < ∑ _x : Fin n, (n + 1 - k) := by
      apply Finset.sum_lt_sum
      · intro x _
        exact h3 x
      · exact ⟨x0, Finset.mem_univ _, lt_of_le_of_ne (h3 x0) hx0⟩
    rw [← h2, h1] at hlt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  refine ⟨?_, ?_⟩
  · intro i j y hy
    have hc : (Finset.univ.filter (fun y => ¬ E (a i j) y)).card
        ≤ ((Finset.univ.erase j).image (b i)).card := by
      rw [hsubcard]
      have := hcompl (a i j)
      have := h4 (a i j)
      omega
    have heq := Finset.eq_of_subset_of_card_le (hsub i j) hc
    have hmem : y ∈ Finset.univ.filter (fun y => ¬ E (a i j) y) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy
    rw [← heq] at hmem
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
    obtain ⟨l, _, hl⟩ := hmem
    exact ⟨l, hl⟩
  · intro x
    have hc : 1 < (Finset.univ.filter (fun y => E x y)).card := by
      rw [h4 x]
      omega
    obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.1 hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    exact ⟨y1, y2, hne, hy1, hy2⟩

theorem OMA.solution : type_of% @OMA.S_mo_243955.main := by
  intro n k m hk hkn hdvd E a b hinj hE hind
  by_contra hlt
  have hcard : n * (n + 1 - k) ≤ m * k := not_lt.1 hlt
  obtain ⟨hL, hD⟩ := OMA.mo243955_key n k m (by omega) hkn E a b hinj hE hind hcard
  have hinj' : Function.Injective (fun p : Fin m × Fin k => (b p.1 p.2, a p.1 p.2)) := by
    intro p q hpq
    apply hinj
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨hpq.2, hpq.1⟩
  have hE' : ∀ x y, (fun x y => E y x) x y ↔ ∃ i j, (b i j, a i j) = (x, y) := by
    intro x y
    simp only [Prod.mk.injEq]
    rw [hE y x]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨i, j, h1, h2⟩
      exact ⟨i, j, h2, h1⟩
    · rintro ⟨i, j, h1, h2⟩
      exact ⟨i, j, h2, h1⟩
  have hind' : ∀ i j l, (fun x y => E y x) (b i j) (a i l) ↔ j = l := by
    intro i j l
    simp only
    rw [hind]
    exact eq_comm
  obtain ⟨hR, -⟩ := OMA.mo243955_key n k m (by omega) hkn (fun x y => E y x) b a
    hinj' hE' hind' hcard
  have hR' : ∀ i j x, ¬ E x (b i j) → ∃ l, a i l = x := hR
  have hn : 0 < n := by omega
  obtain ⟨y1, y2, hne, hy1, hy2⟩ := hD ⟨0, hn⟩
  obtain ⟨i1, j1, e1⟩ := (hE _ _).1 hy1
  obtain ⟨i2, j2, e2⟩ := (hE _ _).1 hy2
  have hx1 : a i1 j1 = ⟨0, hn⟩ := (Prod.ext_iff.1 e1).1
  have hb1 : b i1 j1 = y1 := (Prod.ext_iff.1 e1).2
  have hx2 : a i2 j2 = ⟨0, hn⟩ := (Prod.ext_iff.1 e2).1
  have hb2 : b i2 j2 = y2 := (Prod.ext_iff.1 e2).2
  have hi : i1 ≠ i2 := by
    intro h
    subst h
    have hj : j1 = j2 := (a i1).injective (hx1.trans hx2.symm)
    subst hj
    exact hne (hb1.symm.trans hb2)
  -- two further indices of matching `i1`
  have hc : 1 < (Finset.univ.erase j1).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨l, hl, l2, hl2, hll⟩ := Finset.one_lt_card.1 hc
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl hl2
  have hny : ¬ E (a i2 j2) (b i1 l) := by
    rw [hx2, ← hx1, hind]
    exact fun h => hl h.symm
  obtain ⟨l', hl'⟩ := hL i2 j2 _ hny
  have hny2 : ¬ E (a i2 j2) (b i1 l2) := by
    rw [hx2, ← hx1, hind]
    exact fun h => hl2 h.symm
  obtain ⟨l2', hl2'⟩ := hL i2 j2 _ hny2
  have h3 : ¬ E (a i1 l) (b i2 l2') := by
    rw [hl2', hind]
    exact hll
  obtain ⟨q, hq⟩ := hR' i2 l2' _ h3
  have h4 : E (a i2 q) (b i2 l') := by
    rw [hq, hl', hind]
  have h5 : q = l' := (hind _ _ _).1 h4
  subst h5
  have h6 : (i2, q) = (i1, l) := by
    apply hinj
    simp only [Prod.mk.injEq]
    exact ⟨hq, hl'⟩
  exact hi (Prod.ext_iff.1 h6).1.symm
