import OMAReductions.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1

-- Credit: @Oceanswave

/-!
# A second Hamiltonian cycle from two universal vertices

If `G` has two distinct universal vertices `u ≠ w` and `H ≤ G` is a Hamiltonian cycle on `n ≥ 5`
vertices, then `K := H.comap (Equiv.swap u w)` is another Hamiltonian cycle in `G`. Every edge
incident to `u` or `w` lies in `G` by universality, while all other edges are unchanged. Moreover
`K ≠ H`, because swapping two vertices in `cycleGraph n` (`n ≥ 5`) cannot preserve all adjacencies
to the remaining `n - 2` vertices.
-/

open scoped Classical

private lemma not_swap_aut_cycleGraph {m : ℕ} {a b : Fin (m + 5)} (hab : a ≠ b)
    (h : ∀ z : Fin (m + 5), z ≠ a → z ≠ b →
      ((SimpleGraph.cycleGraph (m + 5)).Adj a z ↔ (SimpleGraph.cycleGraph (m + 5)).Adj b z)) :
    False := by
  have h1val : (1 : Fin (m + 5)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 5)]
  have h2val : ((1 : Fin (m + 5)) + 1).val = 2 := by rw [Fin.val_add_eq_of_add_lt] <;> omega
  have h3val : ((1 : Fin (m + 5)) + 1 + 1).val = 3 := by rw [Fin.val_add_eq_of_add_lt] <;> omega
  have h4val : ((1 : Fin (m + 5)) + 1 + 1 + 1).val = 4 := by rw [Fin.val_add_eq_of_add_lt] <;> omega
  have hzero : ∀ x : Fin (m + 5), x = 0 → x.val = 0 := fun x hx => by rw [hx, Fin.val_zero]
  have hadj : ∀ x y : Fin (m + 5),
      (SimpleGraph.cycleGraph (m + 5)).Adj x y ↔ y = x + 1 ∨ y = x - 1 := by
    intro x y
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    constructor
    · rintro (rfl | rfl)
      · right; abel
      · left; abel
    · rintro (rfl | rfl)
      · right; abel
      · left; abel
  have ha1 : a + 1 ≠ a := fun heq => by
    have : (1 : Fin (m + 5)) = 0 := by
      calc (1 : Fin (m + 5)) = (a + 1) - a := by abel
        _ = 0 := by rw [heq, sub_self]
    have := hzero _ this; omega
  have ha1' : a - 1 ≠ a := fun heq => by
    have : (1 : Fin (m + 5)) = 0 := by
      calc (1 : Fin (m + 5)) = a - (a - 1) := by abel
        _ = 0 := by rw [heq, sub_self]
    have := hzero _ this; omega
  have hapm : a - 1 ≠ a + 1 := fun heq => by
    have : (1 : Fin (m + 5)) + 1 = 0 := by
      calc (1 : Fin (m + 5)) + 1 = (a + 1) - (a - 1) := by abel
        _ = 0 := by rw [← heq, sub_self]
    have := hzero _ this; omega
  by_cases hb1 : b = a + 1
  · have hba := (h (a - 1) ha1' (by rw [hb1]; exact hapm)).mp ((hadj a (a - 1)).mpr (Or.inr rfl))
    rw [hb1, hadj] at hba
    rcases hba with heq | heq
    · have : (1 : Fin (m + 5)) + 1 + 1 = 0 := by
        calc (1 : Fin (m + 5)) + 1 + 1 = ((a + 1) + 1) - (a - 1) := by abel
          _ = 0 := by rw [← heq, sub_self]
      have := hzero _ this; omega
    · have : (1 : Fin (m + 5)) = 0 := by
        calc (1 : Fin (m + 5)) = ((a + 1) - 1) - (a - 1) := by abel
          _ = 0 := by rw [← heq, sub_self]
      have := hzero _ this; omega
  · by_cases hb2 : b = a - 1
    · have hba := (h (a + 1) ha1 (by rw [hb2]; exact hapm.symm)).mp ((hadj a (a + 1)).mpr (Or.inl rfl))
      rw [hb2, hadj] at hba
      rcases hba with heq | heq
      · have : (1 : Fin (m + 5)) = 0 := by
          calc (1 : Fin (m + 5)) = (a + 1) - ((a - 1) + 1) := by abel
            _ = 0 := by rw [← heq, sub_self]
        have := hzero _ this; omega
      · have : (1 : Fin (m + 5)) + 1 + 1 = 0 := by
          calc (1 : Fin (m + 5)) + 1 + 1 = (a + 1) - ((a - 1) - 1) := by abel
            _ = 0 := by rw [← heq, sub_self]
        have := hzero _ this; omega
    · have hp := (h (a + 1) ha1 (Ne.symm hb1)).mp ((hadj a (a + 1)).mpr (Or.inl rfl))
      have hm := (h (a - 1) ha1' (Ne.symm hb2)).mp ((hadj a (a - 1)).mpr (Or.inr rfl))
      rw [hadj] at hp hm
      have eq1 : a + 1 = b - 1 := hp.resolve_left fun heq => hab (add_right_cancel heq)
      have eq2 : a - 1 = b + 1 := hm.resolve_right fun heq => hab (by
        calc a = (a - 1) + 1 := by abel
          _ = (b - 1) + 1 := by rw [heq]
          _ = b := by abel)
      have h4 : (1 : Fin (m + 5)) + 1 + 1 + 1 = 0 := by
        calc (1 : Fin (m + 5)) + 1 + 1 + 1 = ((a + 1) - (a - 1)) + ((b + 1) - (b - 1)) := by abel
          _ = ((b - 1) - (b + 1)) + ((b + 1) - (b - 1)) := by rw [eq1, eq2]
          _ = 0 := by abel
      have := hzero _ h4; omega

theorem OMA.solution : OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1.H1 := by
  intro V _ G hn _ ⟨u, w, huw, hu, hw⟩ H hHG ⟨e⟩
  let σ : Equiv.Perm V := Equiv.swap u w
  let K : SimpleGraph V := H.comap σ
  refine ⟨K, ?_, ⟨(SimpleGraph.Iso.comap σ H).trans e⟩, ?_⟩
  · intro x y hxy
    have hne : x ≠ y := fun h => H.loopless.irrefl (σ x) (by rwa [← h] at hxy)
    by_cases hxu : x = u
    · rw [hxu] at hne; rw [hxu]; exact hu y hne.symm
    · by_cases hxw : x = w
      · rw [hxw] at hne; rw [hxw]; exact hw y hne.symm
      · by_cases hyu : y = u
        · rw [hyu] at hne; rw [hyu]; exact (hu x hne).symm
        · by_cases hyw : y = w
          · rw [hyw] at hne; rw [hyw]; exact (hw x hne).symm
          · have h1 : σ x = x := Equiv.swap_apply_of_ne_of_ne hxu hxw
            have h2 : σ y = y := Equiv.swap_apply_of_ne_of_ne hyu hyw
            dsimp only [K] at hxy
            rw [SimpleGraph.comap_adj, h1, h2] at hxy
            exact hHG hxy
  · intro hKH
    generalize Fintype.card V = n at hn e
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    refine not_swap_aut_cycleGraph (a := e u) (b := e w) (fun h => huw (e.injective h)) ?_
    intro z hzu hzw
    have hne1 : e.symm z ≠ u := fun h => hzu (by rw [← h, e.apply_symm_apply])
    have hne2 : e.symm z ≠ w := fun h => hzw (by rw [← h, e.apply_symm_apply])
    have hsw : σ w = u := Equiv.swap_apply_right u w
    have hfix : σ (e.symm z) = e.symm z := Equiv.swap_apply_of_ne_of_ne hne1 hne2
    calc (SimpleGraph.cycleGraph (m + 5)).Adj (e u) z
        ↔ (SimpleGraph.cycleGraph (m + 5)).Adj (e u) (e (e.symm z)) := by rw [e.apply_symm_apply]
      _ ↔ H.Adj u (e.symm z) := e.map_rel_iff
      _ ↔ K.Adj w (e.symm z) := by dsimp only [K]; rw [SimpleGraph.comap_adj, hsw, hfix]
      _ ↔ H.Adj w (e.symm z) := by rw [hKH]
      _ ↔ (SimpleGraph.cycleGraph (m + 5)).Adj (e w) (e (e.symm z)) := e.map_rel_iff.symm
      _ ↔ (SimpleGraph.cycleGraph (m + 5)).Adj (e w) z := by rw [e.apply_symm_apply]
