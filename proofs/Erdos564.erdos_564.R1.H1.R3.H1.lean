import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3

/-!
# Erdos564 step `R1.H1.R3.H1`: the Ramsey-type property is monotone in the ground set.

If every colouring of the 3-subsets of `Fin m` has a `k`-element set all of whose 3-subsets are
monochromatic, then the same holds for `Fin n` for every `n >= m`: pull a colouring of the
3-subsets of `Fin n` back along the inclusion `Fin m ↪ Fin n`, and push the resulting set forward.
-/

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3.H1 := by
  intro m n k hmn h f
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
  obtain ⟨S, hScard, b, hb⟩ := h (fun e => f (e.map emb))
  refine ⟨S.map emb, ?_, b, ?_⟩
  · rw [Finset.card_map]
    exact hScard
  · intro e heS hecard
    have hpre : S.filter (fun i => emb i ∈ e) ⊆ S := Finset.filter_subset _ _
    have hmap : (S.filter (fun i => emb i ∈ e)).map emb = e := by
      apply Finset.Subset.antisymm
      · intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.mem_filter.mp hi).2
      · intro x hx
        obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp (heS hx)
        exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hx⟩, rfl⟩
    have hcard' : (S.filter (fun i => emb i ∈ e)).card = 3 := by
      rw [← Finset.card_map (f := emb), hmap, hecard]
    have := hb _ hpre hcard'
    rwa [hmap] at this

