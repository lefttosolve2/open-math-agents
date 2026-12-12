import OMAStatements.S_mo_185707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185707.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V W _ _ _ pair hnd ε m1 m2 m3 d1 d2 d3 h1 h2 h3
    have k2 : ∀ w x y, d2 (d1 w) x y - d2 w (m1 x) y - d2 w (ε x) (m1 y) =
        pair w (m1 (m2 x y) - m2 (m1 x) y - m2 (ε x) (m1 y)) := by
      intro w x y
      simp only [h2, h1, map_sub]
    have k3 : ∀ w x y z, d2 w (m2 x y) z - d2 w x (m2 y z) +
          d3 (d1 w) x y z + d3 w (m1 x) y z +
          d3 w (ε x) (m1 y) z + d3 w (ε x) (ε y) (m1 z) =
        pair w (m2 (m2 x y) z - m2 x (m2 y z) +
          m1 (m3 x y z) + m3 (m1 x) y z +
          m3 (ε x) (m1 y) z + m3 (ε x) (ε y) (m1 z)) := by
      intro w x y z
      simp only [h2, h3, h1, map_sub, map_add]
    refine ⟨⟨fun h x => hnd _ (fun w => ?_), fun h w x => ?_⟩,
      ⟨fun h x y => hnd _ (fun w => ?_), fun h w x y => ?_⟩,
      ⟨fun h x y z => hnd _ (fun w => ?_), fun h w x y z => ?_⟩⟩
    · rw [← h1, ← h1]; exact h w x
    · rw [h1, h1, h x, map_zero]
    · rw [← k2]; exact h w x y
    · rw [k2, h, map_zero]
    · rw [← k3]; exact h w x y z
    · rw [k3, h, map_zero]
  · intro R V _ _ _ v0 α1 α2 α3 a1 a2l a2r a3a a3b a3c
    intro f1 f2 f3 g1 g2 g3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp [f1, g1, a1]
    · intro x y
      simp [f1, f2, g1, g2, a1, a2l, a2r]
    · intro x y z
      simp [f1, f2, f3, g1, g2, g3, a1, a2l, a2r, a3a, a3b, a3c]
    · intro x
      simp [f1, g1, a1]
    · intro x y
      simp [f1, f2, g1, g2, a1, a2l, a2r]
    · intro x y z
      simp [f1, f2, f3, g1, g2, g3, a1, a2l, a2r, a3a, a3b, a3c]
  · intro R V _ _ ε m1 m2 m3 hm hL hA
    intro εS m1S m2S m3S ι π h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      simp [m1S, hm]
    · intro p q
      exact ⟨hL _ _, rfl⟩
    · intro p q r
      exact hA _ _ _
    · intro v; rfl
    · intro u v; rfl
    · intro u v w; rfl
    · intro p; rfl
    · intro p q; rfl
    · intro p q r; rfl
    · intro v; rfl
    · intro p
      simp [m1S, h, ι, π]
    · intro p; rfl
    · intro v; rfl
    · intro p; rfl
  · intro V _ ε m1 m2 f2 hε hm hme hL
    intro m2'
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [m2', map_add, hm, hme, hL, hε, map_zero, map_neg, AddMonoidHom.zero_apply,
        AddMonoidHom.neg_apply]
      abel
    · intro x y
      simp only [m2']
      abel
    · intro x y
      simp only [m2', map_neg, AddMonoidHom.neg_apply]
      abel
