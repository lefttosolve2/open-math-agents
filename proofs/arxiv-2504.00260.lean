import OMAStatements.S_arxiv_2504_00260

open OMA.S_arxiv_2504_00260

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d independent T A
  let B := T.toAddMonoidHom.comp A
  have hB : Function.Injective B := T.injective.comp independent
  let order : PartialOrder (Monomial I) :=
    { le := Precedes B
      lt := fun x y => Precedes B x y ∧ ¬Precedes B y x
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := by
        intro x
        exact ⟨0, fun i => le_rfl, by rw [sub_self, map_zero]⟩
      le_trans := by
        intro x y z hxy hyz
        obtain ⟨c, hc, hxy⟩ := hxy
        obtain ⟨d, hd, hyz⟩ := hyz
        refine ⟨c + d, fun i => ?_, ?_⟩
        · rw [Finsupp.add_apply]
          exact add_nonpos (hc i) (hd i)
        · rw [map_add, ← hxy, ← hyz]
          abel
      le_antisymm := by
        intro x y hxy hyx
        obtain ⟨c, hc, hxy⟩ := hxy
        obtain ⟨d, hd, hyx⟩ := hyx
        have hcd : c + d = 0 := hB (by
          rw [map_add, map_zero, ← hxy, ← hyx]
          abel)
        have hc_zero : c = 0 := by
          ext i
          have hsum : c i + d i = 0 := by
            simpa only [Finsupp.add_apply, Finsupp.zero_apply] using
              congrArg (fun u : Monomial I => u i) hcd
          have hc_nonpos := hc i
          have hd_nonpos := hd i
          rw [Finsupp.zero_apply]
          omega
        rw [hc_zero, map_zero] at hxy
        exact (sub_eq_zero.mp hxy).symm }
  refine ⟨order, ?_⟩
  intro x y
  change (Precedes B x y ↔ Precedes B x y) ∧
    (Precedes B x y ↔ Precedes A (T.symm x) (T.symm y))
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    change y - x = T (A c) at h
    simpa only [map_sub, AddEquiv.symm_apply_apply] using congrArg T.symm h
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    change y - x = T (A c)
    simpa only [map_sub, AddEquiv.apply_symm_apply] using congrArg T h
