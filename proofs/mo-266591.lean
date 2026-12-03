import OMAStatements.S_mo_266591

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v hdeg hwalk
  let W : ℕ → Finset V := fun i => Nat.rec {v} (fun _ S => S.biUnion (fun u => G.neighborFinset u)) i
  have hW0 : W 0 = {v} := rfl
  have hWs : ∀ i, W (i + 1) = (W i).biUnion (fun u => G.neighborFinset u) := fun i => rfl
  have hcard : ∀ i, (W i).card ≤ 3 ^ i := by
    intro i
    induction i with
    | zero => simp [hW0]
    | succ i ih =>
      rw [hWs]
      calc ((W i).biUnion (fun u => G.neighborFinset u)).card
          ≤ ∑ u ∈ W i, (G.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ W i, 3 := Finset.sum_le_sum fun u _ => by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
        _ = 3 * (W i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 3 * 3 ^ i := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (i + 1) := by ring
  have hreach : ∀ (a w : V) (p : G.Walk a w) (i : ℕ), a ∈ W i → w ∈ W (i + p.length) := by
    intro a w p
    induction p with
    | nil => intro i h; simpa using h
    | cons hadj p ih =>
      intro i h
      have h' := ih (i + 1) (by
        rw [hWs, Finset.mem_biUnion]
        exact ⟨_, h, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩)
      rw [SimpleGraph.Walk.length_cons]
      rw [show i + (p.length + 1) = i + 1 + p.length by ring]
      exact h'
  have hcover : (Finset.univ : Finset V) ⊆ (Finset.range (D + 1)).biUnion W := by
    intro w _
    obtain ⟨p, hp⟩ := hwalk w
    rw [Finset.mem_biUnion]
    refine ⟨p.length, Finset.mem_range.mpr (by omega), ?_⟩
    have := hreach v w p 0 (by simp [hW0])
    simpa using this
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ ((Finset.range (D + 1)).biUnion W).card := Finset.card_le_card hcover
    _ ≤ ∑ i ∈ Finset.range (D + 1), (W i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i := Finset.sum_le_sum fun i _ => hcard i
