import OMAStatements.S_mo_266591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  classical
  intro V _ _ G _ D v hdeg hwalk
  let B : ℕ → Finset V := fun i => Finset.univ.filter (fun w => ∃ p : G.Walk v w, p.length ≤ i)
  have hB : ∀ i, (B (i + 1)).card ≤ 1 + 3 * (B i).card := by
    intro i
    have hsub : B (i + 1) ⊆ insert v ((B i).biUnion (fun u => G.neighborFinset u)) := by
      intro w hw
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p, hp⟩ := hw
      rw [Finset.mem_insert, Finset.mem_biUnion]
      obtain ⟨r, hr⟩ : ∃ r, r = p.reverse := ⟨_, rfl⟩
      have hlen : r.length = p.length := by rw [hr, SimpleGraph.Walk.length_reverse]
      cases r with
      | nil => exact Or.inl rfl
      | cons h q =>
        right
        refine ⟨_, ?_, (G.mem_neighborFinset _ _).2 h.symm⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨q.reverse, ?_⟩
        rw [SimpleGraph.Walk.length_reverse]
        rw [SimpleGraph.Walk.length_cons] at hlen
        omega
    calc (B (i + 1)).card ≤ (insert v ((B i).biUnion (fun u => G.neighborFinset u))).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + ((B i).biUnion (fun u => G.neighborFinset u)).card := by
          rw [add_comm]
          exact Finset.card_insert_le _ _
      _ ≤ 1 + ∑ u ∈ B i, (G.neighborFinset u).card := by
          gcongr
          exact Finset.card_biUnion_le
      _ ≤ 1 + 3 * (B i).card := by
          gcongr
          calc ∑ u ∈ B i, (G.neighborFinset u).card ≤ ∑ _u ∈ B i, 3 :=
                Finset.sum_le_sum fun u _ => by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
            _ = 3 * (B i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hind : ∀ i, (B i).card ≤ ∑ j ∈ Finset.range (i + 1), 3 ^ j := by
    intro i
    induction i with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero]
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨p, hp⟩ := ha
      obtain ⟨p', hp'⟩ := hb
      have e1 := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)
      have e2 := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp')
      rw [← e1, ← e2]
    | succ i ih =>
      calc (B (i + 1)).card ≤ 1 + 3 * (B i).card := hB i
        _ ≤ 1 + 3 * ∑ j ∈ Finset.range (i + 1), 3 ^ j := by gcongr
        _ = ∑ j ∈ Finset.range (i + 1 + 1), 3 ^ j := by
          rw [Finset.sum_range_succ' _ (i + 1), Finset.mul_sum]
          simp only [pow_succ, pow_zero]
          rw [add_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
  have huniv : B D = Finset.univ := by
    refine Finset.eq_univ_of_forall fun w => ?_
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hwalk w
  rw [← Finset.card_univ, ← huniv]
  exact hind D
