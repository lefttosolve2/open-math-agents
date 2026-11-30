import OMAReductions.R_TuzaConjecture_tuza_conjecture_R2

-- Credit: @Oceanswave
/-!
# Tuza's conjecture for pairwise edge-disjoint triangles

Proves `TuzaConjecture.tuza_conjecture.R2.H1`: when all triangles of `G` form a packing `T`,
picking one edge from each triangle gives a triangle cover of size at most `|T| ≤ ν(G) ≤ 2ν(G)`.
-/

open scoped Classical
open TuzaConjecture

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R2.H1 := by
  intro V _ G hpack
  let T : Set (Finset V) := {t | G.IsNClique 3 t}
  rcases T.eq_empty_or_nonempty with hTe | ⟨t₀, ht₀⟩
  · rw [triangleCoverNumber_eq_zero G fun t ht ↦ (Set.mem_empty_iff_false t).mp (hTe ▸ (ht : t ∈ T))]
    exact Nat.zero_le _
  · have hex : ∀ t ∈ T, ∃ e ∈ G.edgeSet, ∀ x ∈ e, x ∈ t := fun t ht ↦ by
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [ht.card_eq]; omega)
      exact ⟨s(u, v), G.mem_edgeSet.mpr
        (ht.isClique (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv), Sym2.ball.mpr ⟨hu, hv⟩⟩
    obtain ⟨e₀, _, _⟩ := hex t₀ ht₀
    let pick : Finset V → Sym2 V := fun t ↦ if ht : t ∈ T then Classical.choose (hex t ht) else e₀
    have hcov : IsTriangleCover G (pick '' T) :=
      ⟨by rintro _ ⟨t, ht, rfl⟩; simp only [pick, dif_pos ht]; exact (Classical.choose_spec (hex t ht)).1,
        fun t ht ↦ ⟨pick t, ⟨t, ht, rfl⟩,
          by have htT : t ∈ T := ht; simp only [pick, dif_pos htT]; exact (Classical.choose_spec (hex t htT)).2⟩⟩
    have hτ : triangleCoverNumber G ≤ (pick '' T).ncard := Nat.sInf_le ⟨pick '' T, hcov, rfl⟩
    have him : (pick '' T).ncard ≤ T.ncard := Set.ncard_image_le (Set.toFinite T)
    have hν : T.ncard ≤ trianglePackingNumber G :=
      le_csSup ⟨Nat.card (Finset V), by rintro _ ⟨T', _, rfl⟩; exact Set.ncard_le_card T'⟩ ⟨T, hpack, rfl⟩
    omega
