import OMAStatements.S_mo_138313

open Finset

lemma card_lt_aux (N t : ℕ) (h : t ≤ N) :
    (univ.filter (fun i : Fin N => i.val < t)).card = t := by
  rw [Fin.card_filter_val_lt]; omega

lemma event_iff (N n : ℕ) (hn : 1 ≤ n) (hm : 2 * n - 1 ≤ N) (X : Finset (Fin N)) :
    (∃ t ≤ N, n ≤ (X.filter (fun i => i.val < t)).card ∧
        ((univ.filter (fun i : Fin N => i.val < t)) \ X).card < n)
      ↔ n ≤ (X.filter (fun i => i.val < 2 * n - 1)).card := by
  have hsum : ∀ t ≤ N, (X.filter (fun i => i.val < t)).card
      + ((univ.filter (fun i : Fin N => i.val < t)) \ X).card = t := by
    intro t ht
    have h1 : (X ∩ univ.filter (fun i : Fin N => i.val < t)) = X.filter (fun i => i.val < t) := by
      ext i; simp [and_comm]
    have := card_sdiff_add_card_inter (univ.filter (fun i : Fin N => i.val < t)) X
    rw [inter_comm, h1, card_lt_aux N t ht] at this
    omega
  have hmono_r : ∀ s t, s ≤ t → (X.filter (fun i => i.val < s)).card ≤ (X.filter (fun i => i.val < t)).card := by
    intro s t hst
    apply card_le_card
    intro i; simp only [mem_filter]; intro h; exact ⟨h.1, by omega⟩
  have hmono_b : ∀ s t, s ≤ t → ((univ.filter (fun i : Fin N => i.val < s)) \ X).card
      ≤ ((univ.filter (fun i : Fin N => i.val < t)) \ X).card := by
    intro s t hst
    apply card_le_card
    intro i; simp only [mem_sdiff, mem_filter, mem_univ, true_and]; intro h; exact ⟨by omega, h.2⟩
  constructor
  · rintro ⟨t, ht, hr, hb⟩
    by_cases hc : t ≤ 2 * n - 1
    · exact le_trans hr (hmono_r _ _ hc)
    · have := hmono_b (2 * n - 1) t (by omega)
      have h2 := hsum (2 * n - 1) hm
      omega
  · intro h
    refine ⟨2 * n - 1, hm, h, ?_⟩
    have h2 := hsum (2 * n - 1) hm
    omega

lemma fiber_card (N R m j : ℕ) (hm : m ≤ N) (hj : j ≤ R) :
    ((powersetCard R (univ : Finset (Fin N))).filter
        (fun X => (X.filter (fun i => i.val < m)).card = j)).card
      = m.choose j * (N - m).choose (R - j) := by
  set P : Finset (Fin N) := univ.filter (fun i => i.val < m) with hP
  have hPc : P.card = m := card_lt_aux N m hm
  have hQc : (univ.filter (fun i : Fin N => ¬ i.val < m)).card = N - m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun i : Fin N => i.val < m)
    rw [card_lt_aux N m hm] at this
    simp at this ⊢
    omega
  have key : ((powersetCard R (univ : Finset (Fin N))).filter
        (fun X => (X.filter (fun i => i.val < m)).card = j)).card
      = (powersetCard j P ×ˢ powersetCard (R - j) (univ.filter (fun i : Fin N => ¬ i.val < m))).card := by
    apply card_nbij' (fun X => (X.filter (fun i => i.val < m), X.filter (fun i => ¬ i.val < m)))
      (fun p => p.1 ∪ p.2)
    · intro X hX
      simp only [Finset.mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hX
      simp only [Finset.mem_coe, mem_product, mem_powersetCard]
      have := card_filter_add_card_filter_not (s := X) (fun i : Fin N => i.val < m)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro i; simp only [mem_filter, hP]; intro h; exact ⟨mem_univ _, h.2⟩
      · exact hX.2
      · intro i; simp only [mem_filter]; intro h; simp [h.2]
      · omega
    · intro p hp
      simp only [Finset.mem_coe, mem_product, mem_powersetCard] at hp
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
      have hd : Disjoint p.1 p.2 := by
        rw [disjoint_left]
        intro i hi1 hi2
        have a := h1 hi1
        have b := h3 hi2
        simp [hP] at a b
        omega
      simp only [Finset.mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨by rw [card_union_of_disjoint hd]; omega, ?_⟩
      have : (p.1 ∪ p.2).filter (fun i => i.val < m) = p.1 := by
        ext i
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h | h, hl⟩
          · exact h
          · have := h3 h; simp at this; omega
        · intro h; have a := h1 h; simp [hP] at a; exact ⟨Or.inl h, a⟩
      rw [this, h2]
    · intro X hX
      ext i
      simp only [mem_union, mem_filter]
      tauto
    · intro p hp
      simp only [Finset.mem_coe, mem_product, mem_powersetCard] at hp
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
      ext i
      · simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h | h, hl⟩
          · exact h
          · have := h3 h; simp at this; omega
        · intro h; have a := h1 h; simp [hP] at a; exact ⟨Or.inl h, a⟩
      · simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h | h, hl⟩
          · have a := h1 h; simp [hP] at a; omega
          · exact h
        · intro h; have a := h3 h; simp at a; exact ⟨Or.inr h, by omega⟩
  rw [key, card_product, card_powersetCard, card_powersetCard, hPc, hQc]

lemma term_id (N R m j : ℕ) (hm : m ≤ N) (hR : R ≤ N) (hjR : j ≤ R) (hjm : j ≤ m) :
    ((m.choose j * (N - m).choose (R - j) : ℕ) : ℚ) * (N.choose m : ℚ)
      = (R.choose j : ℚ) * ((N - R).choose (m - j) : ℚ) * (N.choose R : ℚ) := by
  by_cases h3 : R - j ≤ N - m
  · have h4 : m - j ≤ N - R := by omega
    obtain ⟨b, rfl⟩ : ∃ b, R = j + b := ⟨R - j, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, m = j + c := ⟨m - j, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, N = j + b + c + d := ⟨N - (j + b + c), by omega⟩
    subst hd
    have e1 : j + b + c + d - (j + c) = b + d := by omega
    have e2 : j + b - j = b := by omega
    have e3 : j + b + c + d - (j + b) = c + d := by omega
    have e4 : j + c - j = c := by omega
    rw [e1, e2, e3, e4]
    have c1 := Nat.cast_add_choose ℚ (a := j) (b := c)
    have c2 := Nat.cast_add_choose ℚ (a := b) (b := d)
    have c3 := Nat.cast_add_choose ℚ (a := j + c) (b := b + d)
    have c4 := Nat.cast_add_choose ℚ (a := j) (b := b)
    have c5 := Nat.cast_add_choose ℚ (a := c) (b := d)
    have c6 := Nat.cast_add_choose ℚ (a := j + b) (b := c + d)
    have f1 : j + c + (b + d) = j + b + c + d := by ring
    have f2 : j + b + (c + d) = j + b + c + d := by ring
    rw [f1] at c3
    rw [f2] at c6
    push_cast
    rw [c1, c2, c3, c4, c5, c6]
    have := Nat.factorial_pos j
    have := Nat.factorial_pos b
    have := Nat.factorial_pos c
    have := Nat.factorial_pos d
    have : ((j + c).factorial : ℚ) ≠ 0 := by positivity
    have : ((b + d).factorial : ℚ) ≠ 0 := by positivity
    have : ((j + b).factorial : ℚ) ≠ 0 := by positivity
    have : ((c + d).factorial : ℚ) ≠ 0 := by positivity
    have : ((j + b + c + d).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · have : (N - m).choose (R - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h5 : (N - R).choose (m - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this, h5]

theorem OMA.solution : type_of% @OMA.S_mo_138313.main := by
  intro R B n hn hm
  set N := R + B with hN
  have hRN : R ≤ N := by omega
  have hmN : 2 * n - 1 ≤ N := hm
  have hS : (univ.filter (fun X : Finset (Fin N) =>
        X.card = R ∧ ∃ t ≤ N,
          n ≤ (X.filter (fun i => i.val < t)).card ∧
          ((univ.filter (fun i : Fin N => i.val < t)) \ X).card < n))
      = (powersetCard R (univ : Finset (Fin N))).filter
          (fun X => n ≤ (X.filter (fun i => i.val < 2 * n - 1)).card) := by
    ext X
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    rw [event_iff N n hn hmN X]
  rw [hS]
  have hmaps : Set.MapsTo (fun X : Finset (Fin N) => (X.filter (fun i => i.val < 2 * n - 1)).card)
      ↑((powersetCard R (univ : Finset (Fin N))).filter
          (fun X => n ≤ (X.filter (fun i => i.val < 2 * n - 1)).card))
      ↑(Ico n (2 * n)) := by
    intro X hX
    simp only [Finset.mem_coe, mem_filter, mem_Ico] at hX ⊢
    have : (X.filter (fun i => i.val < 2 * n - 1)).card ≤ (univ.filter (fun i : Fin N => i.val < 2 * n - 1)).card :=
      card_le_card (fun i => by simp only [mem_filter, mem_univ, true_and]; exact fun h => h.2)
    rw [card_lt_aux N _ hmN] at this
    exact ⟨hX.2, by omega⟩
  have hcard := card_eq_sum_card_fiberwise hmaps
  rw [hcard]
  have hch1 : (N.choose R : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hRN).ne'
  have hch2 : (N.choose (2 * n - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hmN).ne'
  rw [div_eq_div_iff hch1 hch2]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [mem_Ico] at hj
  have hfib : (({X ∈ (powersetCard R (univ : Finset (Fin N))).filter
          (fun X => n ≤ (X.filter (fun i => i.val < 2 * n - 1)).card) |
          (X.filter (fun i => i.val < 2 * n - 1)).card = j}).card)
      = ((powersetCard R (univ : Finset (Fin N))).filter
        (fun X => (X.filter (fun i => i.val < 2 * n - 1)).card = j)).card := by
    congr 1
    ext X
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, by omega⟩, c⟩
  rw [hfib]
  have hBR : N - R = B := by omega
  by_cases hjR : j ≤ R
  · rw [fiber_card N R (2 * n - 1) j hmN hjR]
    have := term_id N R (2 * n - 1) j hmN hRN hjR (by omega)
    rw [hBR] at this
    push_cast at this
    push_cast
    exact this
  · have h0 : ((powersetCard R (univ : Finset (Fin N))).filter
        (fun X => (X.filter (fun i => i.val < 2 * n - 1)).card = j)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro X hX
      rw [mem_powersetCard] at hX
      have : (X.filter (fun i => i.val < 2 * n - 1)).card ≤ X.card := card_filter_le _ _
      omega
    rw [h0]
    have : R.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]
