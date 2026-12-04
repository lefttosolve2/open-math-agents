import OMAStatements.S_mo_436831

open OMA.S_mo_436831

lemma chain_pairwise_aux {A : Type} {r : A → A → Prop}
    (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z) :
    ∀ l : List A, l.IsChain r → l.Pairwise r
  | [], _ => List.Pairwise.nil
  | x :: [], _ => by simp
  | x :: y :: l, h => by
    have hh : r x y ∧ (y :: l).IsChain r := List.isChain_cons_cons.mp h
    have ih := chain_pairwise_aux tr (y :: l) hh.2
    rw [List.pairwise_cons] at ih ⊢
    exact ⟨fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hh.1)
      (fun hz => tr hh.1 (ih.1 z hz)), List.pairwise_cons.mpr ih⟩

lemma path_length_aux {N : ℕ} {E : Fin N → Fin N → Prop}
    (h : ∀ x y, E x y → x < y) {p : List (Fin N)} (hp : Path E p) :
    p.length ≤ N := by
  classical
  have hc : p.IsChain (· < ·) := hp.2.imp (fun a b hab => h a b hab)
  have hs : p.Pairwise (· < ·) :=
    chain_pairwise_aux (r := (· < ·)) (fun {_ _ _} h₁ h₂ => lt_trans h₁ h₂) p hc
  have hn : p.Nodup := hs.imp (fun hlt => ne_of_lt hlt)
  have hcard := Finset.card_le_univ p.toFinset
  simpa [List.toFinset_card_of_nodup hn] using hcard

def row_aux {m n : ℕ} (a : Fin m → Fin n → Bool) (i : Fin m) : List (Inc a) :=
  ((Finset.univ : Finset {j : Fin n // a i j = true}).sort (· ≤ ·)).map
    (fun j => ⟨(i, j.val), j.property⟩)

lemma row_mem_aux {m n : ℕ} {a : Fin m → Fin n → Bool} {i : Fin m}
    {j : Fin n} (h : a i j = true) : (⟨(i, j), h⟩ : Inc a) ∈ row_aux a i := by
  apply List.mem_map.mpr
  exact ⟨⟨j, h⟩, by simp, rfl⟩

lemma row_path_aux {m n : ℕ} {a : Fin m → Fin n → Bool} {i : Fin m}
    (h : ∃ j, a i j = true) : Path edge (row_aux a i) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨?_, ?_⟩
  · intro he
    simpa [he] using row_mem_aux hj
  · let t : Finset {j : Fin n // a i j = true} := Finset.univ
    have hs : (t.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort t _
    have hn : (t.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have ht : (t.sort (· ≤ ·)).Pairwise (· < ·) :=
      (hs.and hn).imp (fun h => lt_of_le_of_ne h.1 h.2)
    apply List.Pairwise.isChain
    exact ht.map _ (fun x y hxy => ⟨rfl, hxy⟩)

lemma edge_head_aux {m n : ℕ} {a : Fin m → Fin n → Bool}
    {x : Inc a} {l : List (Inc a)} (hc : (x :: l).IsChain edge)
    {v : Inc a} (hv : v ∈ x :: l) : x.val.1 = v.val.1 := by
  have hp := chain_pairwise_aux (r := @edge m n a)
    (fun {_ _ _} h₁ h₂ => ⟨h₁.1.trans h₂.1, lt_trans h₁.2 h₂.2⟩) (x :: l) hc
  rcases List.mem_cons.mp hv with he | hm
  · subst v
    rfl
  · exact ((List.pairwise_cons.mp hp).1 v hm).1

theorem OMA.solution : type_of% @OMA.S_mo_436831.main := by
  classical
  constructor
  · intro N k b E h c
    constructor
    · rintro ⟨ps, hb, hp, hc⟩
      choose f hf hfc using hc
      let t := (Finset.univ : Finset (Fin k)).image f
      have hsub : t ⊆ ps.toFinset := by
        intro p hm
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
        simpa using hf i
      have htk : t.card ≤ k := by
        simpa [t] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f))
      have htb : t.card ≤ b :=
        (Finset.card_le_card hsub).trans ((List.toFinset_card_le ps).trans hb)
      refine ⟨t.toList, ?_, ?_, ?_⟩
      · simpa using le_min htb htk
      · intro p hm
        have hpp := hp p (List.mem_toFinset.mp (hsub (Finset.mem_toList.mp hm)))
        exact ⟨hpp, path_length_aux h hpp⟩
      · intro i
        exact ⟨f i, Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hfc i⟩
    · rintro ⟨ps, hb, hp, hc⟩
      exact ⟨ps, hb.trans (min_le_left _ _), fun p hm => (hp p hm).1, hc⟩
  · intro m n b a _
    constructor
    · rintro ⟨s, hb, hc⟩
      let t := s.filter (fun i => ∃ j, a i j = true)
      refine ⟨t.toList.map (row_aux a), ?_, ?_, ?_⟩
      · simpa using (Finset.card_le_card (Finset.filter_subset _ s)).trans hb
      · intro p hm
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
        exact row_path_aux (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
      · intro j
        obtain ⟨i, hi, hij⟩ := hc j
        have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, j, hij⟩
        exact ⟨row_aux a i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hit, rfl⟩,
          ⟨(i, j), hij⟩, row_mem_aux hij, rfl⟩
    · rintro ⟨ps, hb, hp, hc⟩
      let f : List (Inc a) → Option (Fin m) := fun p => p.head?.map (fun v => v.val.1)
      refine ⟨(ps.filterMap f).toFinset, ?_, ?_⟩
      · have hl : (ps.filterMap f).length ≤ ps.length := List.length_filterMap_le f ps
        exact (List.toFinset_card_le _).trans (hl.trans hb)
      · intro j
        obtain ⟨p, hm, v, hv, he⟩ := hc j
        cases p with
        | nil => simp at hv
        | cons x l =>
          have hx := edge_head_aux (hp _ hm).2 hv
          refine ⟨x.val.1, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨x :: l, hm, rfl⟩), ?_⟩
          rw [hx, ← he]
          exact v.property
