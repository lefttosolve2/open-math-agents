import OMAStatements.S_oeis_a078522

open OMA.S_oeis_a078522

def xz : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 => (3 * (xz i).1 + 2 * (xz i).2 + 1, 4 * (xz i).1 + 3 * (xz i).2 + 2)

theorem X (i : ℕ) : (xz i).2 ^ 2 = (xz i).1 ^ 2 + ((xz i).1 + 1) ^ 2 := by
  induction i <;> simp only [xz] <;> nlinarith

theorem E (m i : ℕ) : p m i = (m : ℤ) ^ 2 * (2 * (xz i).1 * ((xz i).1 + 1)) ∧
    p m (i + 1) = (m : ℤ) ^ 2 * (2 * (xz (i + 1)).1 * ((xz (i + 1)).1 + 1)) := by
  induction i with
  | zero => simp [p, xz]; ring
  | succ i ih =>
    have hz : ((xz i).2 : ℤ) ^ 2 = (xz i).1 ^ 2 + ((xz i).1 + 1) ^ 2 := by exact_mod_cast X i
    refine ⟨ih.2, ?_⟩
    rw [show i + 1 + 1 = i + 2 from rfl, p, ih.1, ih.2]
    simp only [xz]
    push_cast
    linear_combination (-(m : ℤ) ^ 2 * 16) * hz

theorem OMA.solution : type_of% @OMA.S_oeis_a078522.main := fun m i =>
  ⟨2 * m * (xz i).1, 2 * m * (xz i).2,
    by rw [show 2 * m * (xz i).1 + 2 * m = 2 * m * ((xz i).1 + 1) by ring, mul_pow (2 * m) (xz i).2, X]; ring,
    by rw [(E m i).1]; push_cast; ring⟩
