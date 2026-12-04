import OMAStatements.S_arxiv_2504_00260

open OMA.S_arxiv_2504_00260

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d hA_inj T
  let A := rootMap C q d
  let B : Monomial I →+ Monomial I := T.toAddMonoidHom.comp A
  have hB_inj : Function.Injective B := T.injective.comp hA_inj
  let po : PartialOrder (Monomial I) :=
    { le := Precedes B
      lt := fun a b => Precedes B a b ∧ ¬ Precedes B b a
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun x => ⟨0, fun _ => le_rfl, by rw [sub_self, map_zero]⟩
      le_trans := fun x y z ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩ =>
        ⟨c1 + c2, fun i => add_nonpos (hc1 i) (hc2 i), by
          rw [map_add, ← h1, ← h2]; abel⟩
      le_antisymm := fun x y ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩ => by
        have hsum : B (c1 + c2) = 0 := by
          rw [map_add, ← h1, ← h2]; abel
        have hc0 : c1 + c2 = 0 := hB_inj (hsum.trans (map_zero B).symm)
        have hc1_zero : c1 = 0 := by
          ext i
          have hi : c1 i + c2 i = 0 := by
            have := congrArg (fun f : Monomial I => f i) hc0
            simpa using this
          have hle1 : c1 i ≤ 0 := by simpa using hc1 i
          have hle2 : c2 i ≤ 0 := by simpa using hc2 i
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        rw [hc1_zero, map_zero] at h1
        exact (sub_eq_zero.mp h1).symm }
  refine ⟨po, fun x y => ⟨Iff.rfl, ?_⟩⟩
  constructor
  · rintro ⟨c, hc, hxy⟩
    refine ⟨c, hc, ?_⟩
    have h1 := congrArg T.symm hxy
    simp only [B, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply, map_sub] at h1
    exact h1
  · rintro ⟨c, hc, hxy⟩
    refine ⟨c, hc, ?_⟩
    have h1 := congrArg T hxy
    simp only [map_sub, AddEquiv.apply_symm_apply] at h1
    exact h1
