import OMAStatements.S_arxiv_2504_00260

-- Proof of pending statement arxiv-2504.00260 (pull request 141533), faithful to
-- Edward Frenkel and David Hernandez, Proposition 4.2.
-- For B = T.toAddMonoidHom.comp (rootMap C q d), injectivity of B yields antisymmetry of
-- Precedes B (since c1, c2 <= 0 and B (c1 + c2) = 0 forces c1 = 0), while c = 0 and c1 + c2
-- give reflexivity and transitivity. Transport along T follows from T.symm (y - x) = T.symm y - T.symm x.

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d independent T
  let A := OMA.S_arxiv_2504_00260.rootMap C q d
  let B := T.toAddMonoidHom.comp A
  have hB_inj : Function.Injective B := T.injective.comp independent
  let ord : PartialOrder (OMA.S_arxiv_2504_00260.Monomial I) := {
    le := OMA.S_arxiv_2504_00260.Precedes B
    lt := fun a b => OMA.S_arxiv_2504_00260.Precedes B a b ∧ ¬ OMA.S_arxiv_2504_00260.Precedes B b a
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_refl := fun x => ⟨0, fun _ => le_rfl, by simp⟩
    le_trans := fun x y z ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ =>
      ⟨c₁ + c₂, fun i => add_nonpos (hc₁ i) (hc₂ i), by
        rw [map_add, ← h1, ← h2]
        abel⟩
    le_antisymm := fun x y ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ => by
      have hsum : B (c₁ + c₂) = B 0 := by
        rw [map_add, ← h1, ← h2, map_zero]
        abel
      have hc0 : c₁ + c₂ = 0 := hB_inj hsum
      have hc1_zero : c₁ = 0 := by
        ext i
        have hi : c₁ i + c₂ i = 0 := by
          have := congrArg (fun f : OMA.S_arxiv_2504_00260.Monomial I => f i) hc0
          simpa using this
        have h1i := hc₁ i
        have h2i := hc₂ i
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [hc1_zero, map_zero] at h1
      exact (sub_eq_zero.mp h1).symm
  }
  refine ⟨ord, fun x y => ⟨Iff.rfl, ?_⟩⟩
  constructor
  · rintro ⟨c, hc, heq⟩
    refine ⟨c, hc, ?_⟩
    have h := congrArg T.symm heq
    rw [map_sub] at h
    simpa [B] using h
  · rintro ⟨c, hc, heq⟩
    refine ⟨c, hc, ?_⟩
    have h := congrArg T heq
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply] at h
    exact h
