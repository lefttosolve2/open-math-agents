import OMAReductions.R_mo_508996_R1

-- Proof of mo-508996.R1.H2
-- Counts triples lying in a subgroup H by partitioning them according to their generated subgroup.

theorem OMA.solution : OMA.R_mo_508996_R1.H2 := by
  classical
  intro G _ _ _ C H
  have hnat :
      (∏ i : Fin 3, Nat.card {x : G // x ∈ C i ∧ x ∈ H}) =
      ∑ K : Subgroup G, if K ≤ H then
        Nat.card {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K}
        else 0 := by
    let T := {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) ≤ H}
    have hlhs : (∏ i : Fin 3, Nat.card {x : G // x ∈ C i ∧ x ∈ H}) = Nat.card T := by
      let e1 : (∀ i : Fin 3, {x : G // x ∈ C i ∧ x ∈ H}) ≃ T :=
        { toFun := fun f => ⟨fun i => (f i).val,
            fun i => (f i).property.1,
            (Subgroup.closure_le H).mpr (by rintro _ ⟨i, rfl⟩; exact (f i).property.2)⟩
          invFun := fun s i => ⟨s.val i, s.property.1 i,
            s.property.2 (Subgroup.subset_closure ⟨i, rfl⟩)⟩
          left_inv := fun f => by funext i; rfl
          right_inv := fun s => by ext i; rfl }
      rw [← Nat.card_congr e1]
      simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
    let e2 : T ≃ Σ K : {K : Subgroup G // K ≤ H},
        {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K.val} :=
      { toFun := fun s => ⟨⟨Subgroup.closure (Set.range s.val), s.property.2⟩,
          ⟨s.val, s.property.1, rfl⟩⟩
        invFun := fun p => ⟨p.2.val, p.2.property.1, p.2.property.2.symm ▸ p.1.property⟩
        left_inv := fun s => by ext i; rfl
        right_inv := by
          rintro ⟨⟨K, hKH⟩, ⟨s, hsC, hsK⟩⟩
          dsimp only at hsK
          subst hsK
          rfl }
    rw [hlhs, Nat.card_congr e2]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsub :
        (∑ K : {K : Subgroup G // K ≤ H},
          Fintype.card {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K.val}) =
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => K ≤ H),
          Fintype.card {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K} := by
      symm
      exact Finset.sum_subtype (Finset.univ.filter (fun K : Subgroup G => K ≤ H))
        (fun K => by simp)
        (fun K => Fintype.card {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K})
    rw [hsub, Finset.sum_filter]
  have hcast1 :
      (∏ i : Fin 3, (Nat.card {x : G // x ∈ C i ∧ x ∈ H} : ℤ)) =
      ((∏ i : Fin 3, Nat.card {x : G // x ∈ C i ∧ x ∈ H} : ℕ) : ℤ) := by
    push_cast
    rfl
  have hcast2 :
      (∑ K : Subgroup G, if K ≤ H then
        (Nat.card {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K} : ℤ)
        else 0) =
      ((∑ K : Subgroup G, if K ≤ H then
        Nat.card {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K}
        else 0 : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast1, hcast2, hnat]
