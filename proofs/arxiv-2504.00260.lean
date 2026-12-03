import OMAStatements.S_arxiv_2504_00260

open OMA.S_arxiv_2504_00260 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d hinj T
  dsimp only
  set A := rootMap C q d
  set B := T.toAddMonoidHom.comp A with hB
  have hBinj : Function.Injective B := T.injective.comp hinj
  refine ⟨{ le := Precedes B,
             lt := fun a b => Precedes B a b ∧ ¬ Precedes B b a,
             lt_iff_le_not_ge := fun _ _ => Iff.rfl,
             le_refl := fun x => ⟨0, fun i => le_rfl, by simp⟩,
             le_trans := by
               rintro x y z ⟨c1, h1, e1⟩ ⟨c2, h2, e2⟩
               refine ⟨c1 + c2, fun i => ?_, ?_⟩
               · simp only [Finsupp.add_apply]; linarith [h1 i, h2 i]
               · rw [map_add, ← e1, ← e2]; abel,
             le_antisymm := by
               rintro x y ⟨c1, h1, e1⟩ ⟨c2, h2, e2⟩
               have hsum : B (c1 + c2) = 0 := by rw [map_add, ← e1, ← e2]; abel
               have hc : c1 + c2 = 0 := hBinj (by rw [hsum, map_zero])
               have hc1 : c1 = 0 := by
                 ext i
                 have := congrArg (· i) hc
                 simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this
                 simp only [Finsupp.coe_zero, Pi.zero_apply]
                 linarith [h1 i, h2 i]
               rw [hc1, map_zero, sub_eq_zero] at e1
               exact e1.symm }, fun x y => ⟨Iff.rfl, ?_⟩⟩
  constructor
  · rintro ⟨c, hc, e⟩
    refine ⟨c, hc, ?_⟩
    rw [← map_sub, e]
    simp [B]
  · rintro ⟨c, hc, e⟩
    refine ⟨c, hc, ?_⟩
    have := congrArg T e
    rw [map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at this
    rw [this]
    rfl
