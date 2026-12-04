import OMAStatements.S_mo_42850

-- Problem: formulate edge length problem as convex optimization problem
-- Upstream: formal-conjectures statements/mo-42850.lean:0 (declaration OMA.S_mo_42850.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Refutation: n = 1 with both segments equal to the same nondegenerate segment [0, v].
-- The constant path at 0 is critical with t = 0, yet the constant paths at 0 and at v
-- are two distinct minimax solutions, so the minimax solution is not unique.

open OMA.S_mo_42850 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro h
  obtain ⟨v, hv⟩ : ∃ v : Plane, v ≠ 0 := exists_ne 0
  have key := h 1 one_pos (fun _ => (0 : Plane)) (fun _ => v) (by
    intro i h0 h1
    exfalso
    have hi : i = 0 ∨ i = Fin.last 1 := by
      rcases i with ⟨k, hk⟩
      simp only [Fin.ext_iff, Fin.val_last]
      simp only [Fin.val_zero]
      omega
    rcases hi with hi | hi
    · exact h0 hi
    · exact h1 hi)
  have hlow : ∀ (p : Fin (1 + 1) → Plane) (t : ℝ),
      bounded (fun _ => (0 : Plane)) (fun _ => v) p t → (0 : ℝ) ≤ t := by
    intro p t hb
    exact le_trans dist_nonneg (hb.2 0)
  have f0 : fits (fun _ : Fin (1 + 1) => (0 : Plane)) (fun _ => v) (fun _ => (0 : Plane)) := by
    intro i
    exact ⟨0, ⟨le_refl _, zero_le_one⟩, by simp⟩
  have f1 : fits (fun _ : Fin (1 + 1) => (0 : Plane)) (fun _ => v) (fun _ => v) := by
    intro i
    exact ⟨1, ⟨zero_le_one, le_refl _⟩, by simp⟩
  have m0 : minimax (fun _ : Fin (1 + 1) => (0 : Plane)) (fun _ => v)
      ((fun _ => (0 : Plane)), (0 : ℝ)) := by
    refine ⟨⟨f0, ?_⟩, hlow⟩
    intro i
    simp [edgeLength]
  have m1 : minimax (fun _ : Fin (1 + 1) => (0 : Plane)) (fun _ => v)
      ((fun _ => v), (0 : ℝ)) := by
    refine ⟨⟨f1, ?_⟩, hlow⟩
    intro i
    simp [edgeLength]
  have hc : ∃ p t, critical (fun _ : Fin (1 + 1) => (0 : Plane)) (fun _ => v) p t := by
    refine ⟨fun _ => (0 : Plane), 0, f0, ?_, ?_⟩
    · intro i
      simp [edgeLength]
    · intro other hb i
      exact le_antisymm (hb.2 i) dist_nonneg
  obtain ⟨q, _, huniq⟩ := key.mpr hc
  have e := (huniq _ m0).trans (huniq _ m1).symm
  have e2 : (fun _ : Fin (1 + 1) => (0 : Plane)) = (fun _ => v) := congrArg Prod.fst e
  exact hv (congrFun e2 0).symm
