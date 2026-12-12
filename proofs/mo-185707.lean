import OMAStatements.S_mo_185707
import Mathlib.Tactic
/-- Each dual identity equals the pairing against the corresponding A∞ identity (nondegeneracy); the rest is direct expansion. -/
theorem OMA.solution : type_of% @OMA.S_mo_185707.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V W _ _ _ pair hnd ε m1 m2 m3 d1 d2 d3 h1 h2 h3
    have k1 : ∀ w x, pair (d1 (d1 w)) x = pair w (m1 (m1 x)) := by
      intro w x; rw [h1, h1]
    have k2 : ∀ w x y, d2 (d1 w) x y - d2 w (m1 x) y - d2 w (ε x) (m1 y) =
        pair w (m1 (m2 x y) - m2 (m1 x) y - m2 (ε x) (m1 y)) := by
      intro w x y; simp only [h2, h1, map_sub]
    have k3 : ∀ w x y z,
        d2 w (m2 x y) z - d2 w x (m2 y z) +
          d3 (d1 w) x y z + d3 w (m1 x) y z +
          d3 w (ε x) (m1 y) z + d3 w (ε x) (ε y) (m1 z) =
        pair w (m2 (m2 x y) z - m2 x (m2 y z) +
          m1 (m3 x y z) + m3 (m1 x) y z +
          m3 (ε x) (m1 y) z + m3 (ε x) (ε y) (m1 z)) := by
      intro w x y z; simp only [h2, h3, h1, map_sub, map_add]
    refine ⟨⟨fun H x => hnd _ fun w => by rw [← k1]; exact H w x,
        fun H w x => by rw [k1, H, map_zero]⟩,
      ⟨fun H x y => hnd _ fun w => by rw [← k2]; exact H w x y,
        fun H w x y => by rw [k2, H, map_zero]⟩,
      ⟨fun H x y z => hnd _ fun w => by rw [← k3]; exact H w x y z,
        fun H w x y z => by rw [k3, H, map_zero]⟩⟩
  · intro R V _ _ _ v0 α1 α2 α3 e1 e2 e3 e4 e5 e6
    simp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp [map_add, map_sub, map_smul, map_neg, e1, e2, e3, e4, e5, e6]
  · intro R V _ _ ε m1 m2 m3 hm1 hm2 hm3
    simp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp [hm1, hm2, hm3]
  · intro V _ ε m1 m2 f2 hεε hm1 hm1ε hm2
    simp only
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · simp only [map_add, hm1, hm1ε, hm2, hεε, map_zero, map_neg, AddMonoidHom.zero_apply,
        AddMonoidHom.neg_apply, AddMonoidHom.add_apply]
      abel
    · abel
    · simp only [map_neg]
      abel
