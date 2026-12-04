import OMAStatements.S_mo_42850

open OMA.S_mo_42850

namespace OMA.P_mo_42850
end OMA.P_mo_42850

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro h
  obtain ⟨B, hB0⟩ : ∃ B : Plane, (0 : Plane) ≠ B := by
    refine ⟨EuclideanSpace.single 0 1, fun h0 => ?_⟩
    have := congrArg (fun x : Plane => x 0) h0
    simp at this
  have key := h 1 one_pos (fun _ => 0) (fun _ => B) (fun _ _ _ => hB0)
  have hmm : ∀ c : Plane, (∃ s ∈ Set.Icc (0:ℝ) 1, c = (1 - s) • (0:Plane) + s • B) →
      minimax (n := 1) (fun _ => 0) (fun _ => B) ((fun _ => c), 0) := by
    intro c hc
    refine ⟨⟨fun _ => hc, fun i => by simp [edgeLength]⟩, fun p t hp => ?_⟩
    have h1 : edgeLength p 0 ≤ t := hp.2 0
    have h2 : 0 ≤ edgeLength p 0 := dist_nonneg
    exact h2.trans h1
  have h0 := hmm 0 ⟨0, by simp, by simp⟩
  have h1 := hmm B ⟨1, by simp, by simp⟩
  have hcrit : ∃ p t, critical (n := 1) (fun _ => 0) (fun _ => B) p t :=
    ⟨fun _ => 0, 0, fun _ => ⟨0, by simp, by simp⟩, fun i => by simp [edgeLength],
      fun other hb i => le_antisymm (hb.2 i) dist_nonneg⟩
  obtain ⟨q, -, huniq⟩ := key.mpr hcrit
  have e := (huniq _ h0).trans (huniq _ h1).symm
  have := congrFun (congrArg Prod.fst e) 0
  exact hB0 this
