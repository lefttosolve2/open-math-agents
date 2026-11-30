import OMAStatements.S_mo_450815

private abbrev G := Equiv.Perm (Fin 3) × Multiplicative ℤ

private def height (g : G) : ℤ := g.2.toAdd

private lemma height_mul (x y : G) : height (x * y) = height x + height y := rfl

private def tail (n : ℤ) : Set G := {g | n < height g}

private def tailTopology : TopologicalSpace G where
  IsOpen s := s.Nonempty → ∃ n : ℤ, tail n ⊆ s
  isOpen_univ := fun _ => ⟨0, Set.subset_univ _⟩
  isOpen_inter := by
    intro s t hs ht h
    obtain ⟨m, hm⟩ := hs (h.mono Set.inter_subset_left)
    obtain ⟨n, hn⟩ := ht (h.mono Set.inter_subset_right)
    exact ⟨max m n, fun _ hx => ⟨hm ((le_max_left m n).trans_lt hx),
      hn ((le_max_right m n).trans_lt hx)⟩⟩
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨x, hx⟩ := h
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨n, hn⟩ := hS s hs ⟨x, hxs⟩
    exact ⟨n, hn.trans (Set.subset_sUnion_of_mem hs)⟩

private lemma open_with_tail [t : TopologicalSpace G] (ht : t = tailTopology)
    (s : Set G) (n : ℤ) (h : tail n ⊆ s) : IsOpen s := by
  subst t
  exact fun _ => ⟨n, h⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450815.main) := by
  intro h
  letI : TopologicalSpace G := tailTopology
  letI : T1Space G := ⟨fun x => by
    apply isOpen_compl_iff.mp
    exact open_with_tail rfl _ (height x) (fun y hy he => by
      change y = x at he
      subst y
      change height x < height x at hy
      exact (lt_irrefl _) hy)⟩
  letI : ContinuousMul G := ⟨by
    apply continuous_def.mpr
    intro s hs
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    let x := z.1
    let y := z.2
    change x * y ∈ s at hz
    obtain ⟨n, hn⟩ := hs ⟨x * y, hz⟩
    let m := |n| + |height x| + |height y|
    let U := {x} ∪ tail m
    let V := {y} ∪ tail m
    have hU : IsOpen U := open_with_tail rfl _ _ Set.subset_union_right
    have hV : IsOpen V := open_with_tail rfl _ _ Set.subset_union_right
    apply Filter.mem_of_superset ((hU.prod hV).mem_nhds ⟨Or.inl rfl, Or.inl rfl⟩)
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change a * b ∈ s
    rcases ha with (rfl | ha) <;> rcases hb with (rfl | hb)
    · exact hz
    all_goals
      apply hn
      change n < height (_ * _)
      rw [height_mul]
      try change m < height a at ha
      try change m < height b at hb
      dsimp [m] at *
      linarith [le_abs_self n, neg_abs_le (height x), neg_abs_le (height y),
        abs_nonneg n, abs_nonneg (height x), abs_nonneg (height y)]⟩
  let H : Subgroup G := (⊥ : Subgroup (Equiv.Perm (Fin 3))).prod ⊤
  have hd : Dense (H : Set G) := by
    apply dense_iff_inter_open.mpr
    intro s hs hne
    obtain ⟨n, hn⟩ := hs hne
    exact ⟨(1, Multiplicative.ofAdd (n + 1)), hn (by
      change n < n + 1
      omega), ⟨rfl, trivial⟩⟩
  have hc : ∀ a b : H, a * b = b * a := by
    intro a b
    apply Subtype.ext
    have ha : a.val.1 = 1 := a.property.1
    have hb : b.val.1 = 1 := b.property.1
    exact Prod.ext (by change a.val.1 * b.val.1 = b.val.1 * a.val.1; rw [ha, hb])
      (mul_comm _ _)
  have he := h G H hd hc (Equiv.swap 0 1, 1) (Equiv.swap 1 2, 1)
  have hp := congrArg (fun q : G => q.1 (0 : Fin 3)) he
  revert hp
  decide
