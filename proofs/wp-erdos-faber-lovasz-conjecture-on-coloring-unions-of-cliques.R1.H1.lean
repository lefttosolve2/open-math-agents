import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1

theorem OMA.solution : OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1.H1 := by
  intro V _ k C h _
  choose f p
  intro d
  let e i := Finset.equivFinOfCardEq (h i)
  let c v := e (f v) ⟨v, p v⟩
  have u v i (m : v ∈ C i) : c v = e i ⟨v, m⟩ := by
    obtain rfl : i = f v := by_contra fun n ↦ Finset.disjoint_left.1 (d _ _ n) m (p v)
    rfl
  use c
  rintro a b ⟨n, ⟨i, x, y⟩ | ⟨i, y, x⟩⟩ q <;> rw [u a i x, u b i y] at q <;>
    exact n (Subtype.mk.inj ((e i).injective q))
