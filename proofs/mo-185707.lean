import OMAStatements.S_mo_185707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185707.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V W _ _ _ pair hnd ε m1 m2 m3 d1 d2 d3 h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro H x
      apply hnd
      intro w
      have := H w x
      rw [h1, h1] at this
      exact this
    · intro H w x
      rw [h1, h1, H, map_zero]
    · intro H x y
      apply hnd
      intro w
      have := H w x y
      simp only [h1, h2] at this
      simpa [map_sub] using this
    · intro H w x y
      simp only [h1, h2]
      have := congrArg (pair w) (H x y)
      simpa [map_sub] using this
    · intro H x y z
      apply hnd
      intro w
      have := H w x y z
      simp only [h1, h2, h3] at this
      simpa [map_sub, map_add] using this
    · intro H w x y z
      simp only [h1, h2, h3]
      have := congrArg (pair w) (H x y z)
      simpa [map_sub, map_add] using this
  · intro R V _ _ _ v0 α1 α2 α3 ha hb hc hd he hf
    dsimp only
    refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_, fun x => ?_, fun x y => ?_, fun x y z => ?_⟩
    all_goals simp [map_add, map_sub, map_smul, map_neg, ha, hb, hc, hd, he, hf]
  · intro R V _ _ ε m1 m2 m3 H1 H2 H3
    dsimp only
    refine ⟨fun p => ?_, fun p q => ?_, fun p q r => ?_, fun v => ?_, fun u v => ?_,
      fun u v w => ?_, fun p => ?_, fun p q => ?_, fun p q r => ?_, fun v => ?_,
      fun p => ?_, fun p => ?_, fun v => ?_, fun p => ?_⟩
    all_goals simp [H1, H2, H3]
  · intro V _ ε m1 m2 f2 he hm hme hl
    dsimp only
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · simp only [map_add, hl, hm, hme, he, map_neg, map_zero, AddMonoidHom.add_apply,
        AddMonoidHom.neg_apply, AddMonoidHom.zero_apply]
      abel
    · abel
    · rw [map_neg]
      abel
