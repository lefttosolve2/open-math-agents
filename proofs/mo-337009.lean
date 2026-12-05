import OMAStatements.S_mo_337009

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hker x y
  have preimage (z : G) : ∃ a : Multiplicative ℤ, f a = z := by
    have hz : z ∈ g.ker := by
      change g z = 1
      exact hg z
    exact hker hz
  obtain ⟨a, rfl⟩ := preimage x
  obtain ⟨b, rfl⟩ := preimage y
  calc
    f a * f b = f (a * b) := (f.map_mul a b).symm
    _ = f (b * a) := congrArg f (mul_comm a b)
    _ = f b * f a := f.map_mul b a
