import OMAStatements.S_mo_371128
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_371128.main := by
  intro V _ _; dsimp
  constructor
  · intro x; ext <;> simp
  constructor
  · intro x y; simp; ring
  constructor
  · intro x y; simp; ring
  constructor
  · intro x y; simp; ring
  · intro α g h; constructor
    · intro y; rw [h]; simp; ring
    · intro X hX
      have hz : X.1 = g.2 := by
        let d : V := X.1 - g.2
        have e := hX (0, d); rw [h] at e; dsimp at e
        have ez : inner ℝ d d = 0 := by
          calc
            inner ℝ d d = inner ℝ X.1 d - inner ℝ g.2 d := by dsimp [d]; rw [inner_sub_left]
            _ = 0 := by simpa using sub_eq_zero.mpr e
        have he : d = 0 := real_inner_self_nonpos.mp (le_of_eq ez)
        dsimp [d] at he; exact sub_eq_zero.mp he
      have hz' : X.2 = -g.1 := by
        let d : V := X.2 + g.1
        have e := hX (d, 0); rw [h] at e; dsimp at e
        have ez : inner ℝ d d = 0 := by
          have ee : inner ℝ X.2 d = - inner ℝ g.1 d := by
            have ee' := congrArg Neg.neg e
            simpa using ee'
          calc
            inner ℝ d d = inner ℝ X.2 d + inner ℝ g.1 d := by
              dsimp [d]; rw [inner_add_left, inner_add_right]
            _ = 0 := by rw [ee]; ring
        have he : d = 0 := real_inner_self_nonpos.mp (le_of_eq ez)
        dsimp [d] at he; exact eq_neg_of_add_eq_zero_left he
      ext <;> simp [hz, hz']
