import OMAStatements.S_mse_69325

open OMA.S_mse_69325

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  constructor
  · let g : Option (ZMod 5) → Golfer → ZMod 5 := fun d p =>
      match d with
      | none => p.1
      | some m => p.2 + m * p.1
    refine ⟨g, ?_⟩
    unfold valid
    decide
  · intro D inst g hg
    classical
    let p : Golfer := (0, 0)
    let A : D → Finset Golfer := fun d =>
      (Finset.univ.filter fun q => g d q = g d p).erase p
    have hA (d : D) : (A d).card = 4 := by
      have hp : p ∈ Finset.univ.filter (fun q => g d q = g d p) := by
        simp
      change ((Finset.univ.filter (fun q => g d q = g d p)).erase p).card = 4
      rw [Finset.card_erase_of_mem hp, hg.1 d (g d p)]
    have hdisj : ∀ d ∈ (Finset.univ : Finset D),
        ∀ e ∈ (Finset.univ : Finset D), d ≠ e → Disjoint (A d) (A e) := by
      intro d _ e _ hde
      rw [Finset.disjoint_left]
      intro q hqd hqe
      have hqd' : q ≠ p ∧ g d q = g d p := by
        simpa [A] using hqd
      have hqe' : q ≠ p ∧ g e q = g e p := by
        simpa [A] using hqe
      have hpq : p = q :=
        hg.2 d e hde p q hqd'.2.symm hqe'.2.symm
      exact hqd'.1 hpq.symm
    have hcard : (Finset.univ.biUnion A).card = Fintype.card D * 4 := by
      rw [Finset.card_biUnion hdisj]
      simp [hA]
    have hsub : Finset.univ.biUnion A ⊆ Finset.univ.erase p := by
      intro q hq
      simp only [Finset.mem_biUnion] at hq
      obtain ⟨d, _, hqd⟩ := hq
      have hqd' : q ≠ p ∧ g d q = g d p := by
        simpa [A] using hqd
      simp [hqd'.1]
    have hbound : Fintype.card D * 4 ≤ 24 := by
      rw [← hcard]
      calc
        (Finset.univ.biUnion A).card ≤ (Finset.univ.erase p).card :=
          Finset.card_le_card hsub
        _ = 24 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p)]
          simp
    omega
