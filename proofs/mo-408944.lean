import OMAStatements.S_mo_408944

-- Problem: Connected sets with large boundary in a multigraph
-- Upstream: formal-conjectures statements/mo-408944.lean:0 (declaration OMA.S_mo_408944.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

namespace OMA.P408944

theorem singleton_connected {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  exact ⟨fun a b => Subsingleton.elim a b ▸ SimpleGraph.Reachable.refl _⟩

end OMA.P408944

open OMA.P408944 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by
  intro V E _ _ _ G _ src dst hG hadj _ hbal H N
  have hcard : ∀ v : V, Nat.card {e : E // src e ∈ ({v} : Set V) ∧ dst e ∉ ({v} : Set V)} =
      #{e : E | src e = v} := by
    intro v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext e
    simp only [Set.mem_singleton_iff, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun h' => (hadj e).ne (h.trans h'.symm)⟩
  by_cases hH : H.Nonempty
  · obtain ⟨v, hvH, hmax⟩ := H.exists_max_image (fun w => #{e : E | src e = w}) hH
    refine ⟨{v}, singleton_connected G v, ?_⟩
    rw [hcard]
    calc N = ∑ w ∈ H, 2 * #{e : E | src e = w} := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← hbal w]; ring
      _ ≤ ∑ w ∈ H, 2 * #{e : E | src e = v} :=
            Finset.sum_le_sum fun w hw => Nat.mul_le_mul_left 2 (hmax w hw)
      _ = 2 * #H * #{e : E | src e = v} := by rw [Finset.sum_const, smul_eq_mul]; ring
  · obtain ⟨v⟩ := hG.nonempty
    refine ⟨{v}, singleton_connected G v, ?_⟩
    have : H = ∅ := Finset.not_nonempty_iff_eq_empty.1 hH
    have hN : N = 0 := by simp [N, this]
    rw [hN]
    exact Nat.zero_le _
