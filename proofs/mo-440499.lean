import OMAStatements.S_mo_440499

open OMA.S_mo_440499

theorem OMA.solution : type_of% @OMA.S_mo_440499.main := by
  classical
  intro T rank a D order hD hsym hmono
  have ht (j : ℕ) (u : RankFiber rank j) :
      number order u.val = (order j u).val := by
    rcases u with ⟨v, hv⟩
    revert hv
    change ∀ hv : rank v = j, number order v = (order j ⟨v, hv⟩).val
    intro hv
    subst j
    rfl
  have hit (b j : ℕ) : (∃ t, rank t = j ∧ number order t = b) ↔ b < a j := by
    constructor
    · rintro ⟨t, rfl, rfl⟩
      exact (order _ ⟨t, rfl⟩).isLt
    · intro hb
      let t := (order j).symm ⟨b, hb⟩
      refine ⟨t.val, t.property, ?_⟩
      rw [ht j t]
      exact congrArg Fin.val ((order j).apply_symm_apply ⟨b, hb⟩)
  have fold (j : ℕ) (hj : j ≤ D) : a j = a (min j (D - j)) := by
    by_cases h : j ≤ D - j
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega)]
      exact hsym j hj
  refine ⟨?_, ?_, ?_⟩
  · intro t u hr hn
    have sameRank (j : ℕ) (t u : RankFiber rank j)
        (h : number order t.val = number order u.val) : t = u := by
      apply (order j).injective
      exact Fin.ext ((ht j t).symm.trans (h.trans (ht j u)))
    exact congrArg Subtype.val (sameRank (rank t) ⟨t, rfl⟩ ⟨u, hr.symm⟩ hn)
  · intro b hb
    have hex : ∃ l, l ≤ D / 2 ∧ b < a l := ⟨D / 2, le_rfl, hb⟩
    let l := Nat.find hex
    obtain ⟨hl, hbl⟩ := Nat.find_spec hex
    refine ⟨l, hl, fun j => ?_⟩
    constructor
    · intro hj
      have hlt := (hit b j).mp hj
      obtain ⟨t, rfl, _⟩ := hj
      have hfold : min (rank t) (D - rank t) ≤ D / 2 := by omega
      have hmin : l ≤ min (rank t) (D - rank t) :=
        Nat.find_min' hex ⟨hfold, (fold (rank t) (hD t)) ▸ hlt⟩
      have hbound := hD t
      omega
    · rintro ⟨hj₁, hj₂⟩
      have hj : j ≤ D := by omega
      have hs : l ≤ min j (D - j) := by omega
      have he : min j (D - j) ≤ D / 2 := by omega
      exact (hit b j).mpr (by rw [fold j hj]; exact hbl.trans_le (hmono _ _ hs he))
  · intro t
    have hlt := (order (rank t) ⟨t, rfl⟩).isLt
    change number order t < a (rank t) at hlt
    have he : min (rank t) (D - rank t) ≤ D / 2 := by omega
    exact hlt.trans_le (by rw [fold (rank t) (hD t)]; exact hmono _ _ he le_rfl)
