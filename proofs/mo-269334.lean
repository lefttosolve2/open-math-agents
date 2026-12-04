import OMAStatements.S_mo_269334

open OMA.S_mo_269334 Finset

theorem OMA.solution : type_of% @OMA.S_mo_269334.main := by
  intro m n N E k
  let T := (univ : Finset ((Fin m → Finset (Fin N)) × (Fin n → Finset (Fin N)))).filter
    (fun labels => E ⊆ induced labels.1 labels.2)
  change T.inf (fun labels => ((induced labels.1 labels.2 \ E).card : WithTop ℕ)) ≤ (k : WithTop ℕ) ↔ _
  have hmin := Finset.inf_le_iff (s := T)
    (f := fun labels => ((induced labels.1 labels.2 \ E).card : WithTop ℕ))
    (WithTop.coe_lt_top k)
  refine hmin.trans ?_
  constructor
  · rintro ⟨⟨l,r⟩, hl, hk⟩
    have hE := (mem_filter.mp hl).2
    refine ⟨induced l r, fun i => univ.filter (fun a => i ∈ l a),
      fun i => univ.filter (fun b => i ∈ r b), hE, ?_, ?_⟩
    · exact WithTop.coe_le_coe.mp hk
    · ext e
      simp [induced, mem_biUnion, Finset.Nonempty]
  · rintro ⟨F, A, B, hE, hk, hF⟩
    let l (a : Fin m) := univ.filter (fun i => a ∈ A i)
    let r (b : Fin n) := univ.filter (fun i => b ∈ B i)
    have he : induced l r = F := by
      rw [hF]
      ext e
      simp [induced, l, r, mem_biUnion, Finset.Nonempty]
    refine ⟨(l,r), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa [he] using hE
    · change ((induced l r \ E).card : WithTop ℕ) ≤ k
      rw [he]
      exact_mod_cast hk
