import OMAStatements.S_mo_188699

open OMA.S_mo_188699


theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  have hcomm : ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by
    intro x y
    obtain ⟨a, ha⟩ := hf x
    obtain ⟨b, hb⟩ := hf y
    calc
      x * y = f a * f b := by rw [ha, hb]
      _ = f (a * b) := (f.map_mul a b).symm
      _ = f (b * a) := by rw [mul_comm]
      _ = f b * f a := f.map_mul b a
      _ = y * x := by rw [ha, hb]
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1)
    (hcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2))
