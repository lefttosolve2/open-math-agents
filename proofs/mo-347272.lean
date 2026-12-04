import OMAStatements.S_mo_347272
open OMA.S_mo_347272

theorem OMA.solution : type_of% @OMA.S_mo_347272.main := by
  intro n k l hk hl
  have tr (j : ℕ) (hj : j ≤ n) : (D n j).trace = (j : ℂ) := by
    have hc : (Finset.univ.filter fun x : Fin n => x.val < j).card = j := by
      let emb : Fin j ↪ Fin n := ⟨fun x => ⟨x.val, lt_of_lt_of_le x.isLt hj⟩,
        by intro a b h; exact Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩
      have he : Finset.univ.filter (fun x : Fin n => x.val < j) = Finset.univ.map emb := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hx; exact ⟨⟨x.val,hx⟩, Fin.ext rfl⟩
        · rintro ⟨a, rfl⟩; exact a.isLt
      rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simpa [D, Matrix.trace_diagonal] using congrArg (fun t : ℕ => (t : ℂ)) hc
  constructor
  · intro i j; by_cases h : i=j
    · subst j; by_cases hi : i.val < k <;> simp [D, hi]
    · simp [D, h]
  constructor
  · exact tr k hk
  · intro X Y hYX hsim
    have htr : (D n l).trace = (D n k).trace := by
      rw [hsim, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hYX, one_mul]
    rw [tr l hl, tr k hk] at htr
    exact_mod_cast htr.symm