import OMAStatements.S_mo_408944

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by
  intro V E _ _ _ G _ src dst hG he _ hb
  dsimp
  let H := univ.filter (fun v => 3 ≤ G.degree v)
  let out (v : V) := #{e : E | src e = v}
  change ∃ S : Set V, (G.induce S).Connected ∧
    (∑ v ∈ H, (out v + #{e : E | dst e = v})) ≤
      2 * #H * Nat.card {e : E // src e ∈ S ∧ dst e ∉ S}
  have hsingle (v : V) : (G.induce ({v} : Set V)).Connected := by
    refine { nonempty := ⟨⟨v, by simp⟩⟩, preconnected := ?_ }
    intro a b
    have he : a = b := Subtype.ext
      ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)
    subst b
    exact ⟨SimpleGraph.Walk.nil⟩
  by_cases hH : H.Nonempty
  · obtain ⟨v, _, hv⟩ := exists_max_image H out hH
    refine ⟨{v}, hsingle v, ?_⟩
    have hcard : Nat.card {e : E // src e ∈ ({v} : Set V) ∧ dst e ∉ ({v} : Set V)} = out v := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      apply congrArg Finset.card
      ext e
      simp only [mem_filter, mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨And.left, fun hs => ⟨hs, fun hd => (he e).ne (hs.trans hd.symm)⟩⟩
    rw [hcard]
    calc
      (∑ w ∈ H, (out w + #{e : E | dst e = w})) ≤ ∑ _w ∈ H, (out v + out v) := by
        apply Finset.sum_le_sum
        intro w hw
        rw [← hb w]
        exact Nat.add_le_add (hv w hw) (hv w hw)
      _ = 2 * #H * out v := by simp [Nat.mul_add] <;> ring
  · obtain ⟨v⟩ := hG.nonempty
    exact ⟨{v}, hsingle v, by simp [Finset.not_nonempty_iff_eq_empty.mp hH]⟩
