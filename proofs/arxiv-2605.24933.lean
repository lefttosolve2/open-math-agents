import OMAStatements.S_arxiv_2605_24933
-- Credit: @Oceanswave

/-! Maximum linear forest edges equal `|V|` minus path covering number via path-cover counting. -/

open OMA.S_arxiv_2605_24933 (PathCover pathCoveringNumber)

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_24933.main := by
  intro V _ _ G
  have hsum : ∀ C : PathCover G, (∑ i, C.length i) + C.count = Fintype.card V := fun C => by
    have h := Fintype.card_congr C.vertices
    simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
    exact h
  let e := Fintype.equivFin V
  let C0 : PathCover G :=
    ⟨Fintype.card V, fun _ => 0,
      ⟨fun p => e.symm p.1, fun v => ⟨e v, ⟨0, Nat.zero_lt_one⟩⟩,
        fun ⟨i, ⟨j, hj⟩⟩ => by
          obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
          exact Sigma.ext (e.apply_symm_apply i) (heq_of_eq (Fin.ext rfl)),
        fun v => e.symm_apply_apply v⟩,
      fun _ j => j.elim0⟩
  obtain ⟨Cmin, hCmin⟩ := csInf_mem
    (⟨C0.count, C0, rfl⟩ : {p | ∃ C : PathCover G, p = C.count}.Nonempty)
  have hmax : IsGreatest {n | ∃ C : PathCover G, n = ∑ i, C.length i}
      (Fintype.card V - pathCoveringNumber G) := by
    refine ⟨⟨Cmin, ?_⟩, ?_⟩
    · have := hsum Cmin; rw [pathCoveringNumber, hCmin]; omega
    · rintro n ⟨C, rfl⟩
      have hle : pathCoveringNumber G ≤ C.count := csInf_le' ⟨C, rfl⟩
      have := hsum C; omega
  exact hmax.isLUB.csSup_eq ⟨_, hmax.1⟩
