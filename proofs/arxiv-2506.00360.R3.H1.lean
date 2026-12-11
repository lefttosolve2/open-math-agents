import OMAReductions.R_arxiv_2506_00360_R3

/-! Credit: @bigdegenenergy. Step H1 of reduction R3 for arxiv-2506.00360:
the counting obstruction (a tile has cardinality dividing `n!`). -/

theorem OMA.tile_card_dvd_aux {n : ℕ} (T : Set (Equiv.Perm (Fin n)))
    (h : OMA.S_arxiv_2506_00360.Tiles T) : T.ncard ∣ n.factorial := by
  obtain ⟨_, Y, _, hY⟩ := h
  let f : (↥T × ↥Y) → Equiv.Perm (Fin n) := fun p => p.1.1 * p.2.1
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      obtain ⟨_, _, huniq⟩ := hY (f p)
      have e1 := huniq (p.1.1, p.2.1) ⟨p.1.2, p.2.2, rfl⟩
      have e2 := huniq (q.1.1, q.2.1) ⟨q.1.2, q.2.2, hpq.symm⟩
      have e := e1.trans e2.symm
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
    · intro g
      obtain ⟨ty, ⟨h1, h2, h3⟩, _⟩ := hY g
      exact ⟨(⟨ty.1, h1⟩, ⟨ty.2, h2⟩), h3⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),
    Fintype.card_perm, Fintype.card_fin, Nat.card_coe_set_eq] at hc
  exact ⟨_, hc.symm⟩

theorem OMA.solution : OMA.R_arxiv_2506_00360_R3.H1 := by
  intro n _ hnd ht
  exact hnd (OMA.tile_card_dvd_aux _ ht)
