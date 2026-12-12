import OMAStatements.S_mo_412710

open OMA.S_mo_412710

private theorem neighbor_iff {d : ℕ} {gs : List (Generator d)} {u v : Vec d} :
    v ∈ neighbors gs u ↔
      (∃ g ∈ gs, applyColumns g.forward u = v) ∨
      (∃ g ∈ gs, applyColumns g.backward u = v) := by
  simp [neighbors]

private theorem neighbor_orbit {d : ℕ} {gs : List (Generator d)} {u v : Vec d}
    (h : v ∈ neighbors gs u) : SameOrbit gs u v := by
  rcases neighbor_iff.mp h with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · exact .rel _ _ ⟨g, hg, rfl⟩
  · exact .symm _ _ (.rel _ _ ⟨g, hg, g.rightInverse u⟩)

private theorem grows {d : ℕ} (gs : List (Generator d)) (s : Finset (Vec d)) :
    s ⊆ expand gs s := Finset.subset_union_left

private theorem explore_keeps {d : ℕ} (gs : List (Generator d)) (fuel : ℕ)
    (s : Finset (Vec d)) : s ⊆ explore gs fuel s := by
  induction fuel generalizing s with
  | zero => exact fun _ h => h
  | succ k ih =>
    simp only [explore]
    split
    · exact fun _ h => h
    · exact (grows gs s).trans (ih _)

private theorem explore_sound {d : ℕ} {gs : List (Generator d)} {x : Vec d}
    (fuel : ℕ) (s : Finset (Vec d)) (hs : ∀ u ∈ s, SameOrbit gs x u) :
    ∀ v ∈ explore gs fuel s, SameOrbit gs x v := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ k ih =>
    simp only [explore]
    split
    · exact hs
    · apply ih
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hs v hv
      · obtain ⟨u, hu, huv⟩ := Finset.mem_biUnion.mp hv
        exact .trans _ _ _ (hs u hu) (neighbor_orbit huv)

private theorem explore_closed {d : ℕ} (gs : List (Generator d)) (fuel : ℕ)
    (s : Finset (Vec d)) (enough : 2 ^ d ≤ s.card + fuel) :
    expand gs (explore gs fuel s) = explore gs fuel s := by
  have bound (t : Finset (Vec d)) : t.card ≤ 2 ^ d := by
    simpa [Vec] using t.card_le_univ
  induction fuel generalizing s with
  | zero =>
    change expand gs s = s
    exact (Finset.eq_of_subset_of_card_le (grows gs s) (by have := bound (expand gs s); omega)).symm
  | succ k ih =>
    simp only [explore]
    split
    · assumption
    · rename_i hne
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows gs s, Ne.symm hne⟩)
      exact ih _ (by omega)

private theorem found_iff {d : ℕ} (gs : List (Generator d)) (x y : Vec d) :
    y ∈ found gs x ↔ SameOrbit gs x y := by
  have hx : x ∈ found gs x := explore_keeps gs _ {x} (Finset.mem_singleton_self x)
  have closed : expand gs (found gs x) = found gs x :=
    explore_closed gs _ {x} (by omega)
  have next {u v : Vec d} (hu : u ∈ found gs x) (hv : v ∈ neighbors gs u) :
      v ∈ found gs x := by
    rw [← closed]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hv⟩)
  constructor
  · apply explore_sound _ {x}
    intro u hu
    obtain rfl := Finset.mem_singleton.mp hu
    exact .refl _
  · intro h
    suffices transport : ∀ a b, SameOrbit gs a b → (a ∈ found gs x ↔ b ∈ found gs x) by
      exact (transport x y h).mp hx
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨g, hg, rfl⟩ := h
      exact ⟨fun ha => next ha (neighbor_iff.mpr (.inl ⟨g, hg, rfl⟩)),
        fun hb => next hb (neighbor_iff.mpr (.inr ⟨g, hg, g.leftInverse a⟩))⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hab hbc => exact hab.trans hbc

private theorem rep_spec {d : ℕ} (gs : List (Generator d)) (x : Vec d) :
    SameOrbit gs x (representative gs x) ∧
    ∀ y, SameOrbit gs x y → representative gs x ≤ y := by
  have hn : (found gs x).Nonempty := ⟨x, (found_iff gs x x).mpr (.refl _)⟩
  simp only [representative, dif_pos hn]
  exact ⟨(found_iff gs x _).mp (Finset.min'_mem _ hn),
    fun y hy => Finset.min'_le _ y ((found_iff gs x y).mpr hy)⟩

theorem OMA.solution : type_of% @OMA.S_mo_412710.main := by
  intro d gs x
  obtain ⟨hx, minx⟩ := rep_spec gs x
  refine ⟨found_iff gs x, hx, minx, ?_⟩
  intro y
  obtain ⟨hy, miny⟩ := rep_spec gs y
  constructor
  · intro eq
    rw [eq] at hx
    exact .trans _ _ _ hx (.symm _ _ hy)
  · intro h
    exact le_antisymm (minx _ (.trans _ _ _ h hy))
      (miny _ (.trans _ _ _ (.symm _ _ h) hx))
