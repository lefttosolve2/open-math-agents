import OMAStatements.S_mo_247822

/-! Cantor's theorem rules out an infinite backwards tower by well-foundedness
of the cardinal numbers. For a subsingleton parameter the tower is 2-periodic. -/

theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  classical
  intro S
  constructor
  · rintro ⟨X, hX⟩
    by_contra hn
    have hS : Nontrivial S := not_subsingleton_iff_nontrivial.mp hn
    obtain ⟨n, hn'⟩ := WellFounded.not_rel_apply_succ (r := (· < ·))
      (fun i : ℕ => Cardinal.mk (X i))
    apply hn'
    obtain ⟨e⟩ := hX n
    rw [Cardinal.mk_congr e, Cardinal.mk_arrow]
    simpa using Cardinal.cantor' (Cardinal.mk (X (n+1))) (Cardinal.one_lt_iff_nontrivial.mpr hS)
  · intro hS
    letI : Subsingleton S := hS
    letI : Unique (S → S) := ⟨⟨id⟩, fun _ => Subsingleton.elim _ _⟩
    refine ⟨fun n => if Even n then S else (S → S), ?_⟩
    intro n
    by_cases h : Even n
    · simp only [Nat.even_add_one, h, not_true_eq_false, if_false, if_true]
      exact ⟨(Equiv.funUnique (S → S) S).symm⟩
    · simp only [Nat.even_add_one, h, not_false_eq_true, if_true, if_false]
      exact ⟨Equiv.refl _⟩
