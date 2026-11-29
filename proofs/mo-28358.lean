import OMAStatements.S_mo_28358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_28358.main := by
  intro n hn V hV
  obtain ⟨hd, hpm, -⟩ := hV
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let J : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of (fun _ _ => 1)
  have hA : V.map f = J - 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [hd, f, J]
    · have hm : ((-1 : ℤ) : ZMod 2) = 1 := by decide
      rcases hpm i j h with h1 | h1
      · simp [h1, f, J, Matrix.one_apply_ne h]
      · simp only [Matrix.map_apply, h1, f, J, Matrix.sub_apply, Matrix.of_apply,
          Matrix.one_apply_ne h, sub_zero]
        exact hm
  have hn2 : (n : ZMod 2) = 0 := by
    obtain ⟨k, rfl⟩ := hn
    push_cast
    rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hJ : J * J = 0 := by
    ext i j
    simp [J, Matrix.mul_apply, hn2]
  have hJJ : J + J = 0 := by
    ext i j
    simp [J]
    rfl
  have hsq : V.map f * V.map f = 1 := by
    rw [hA, sub_mul, mul_sub, mul_sub, hJ, mul_one, one_mul, mul_one]
    rw [show (0 : Matrix (Fin n) (Fin n) (ZMod 2)) - J - (J - 1) = 1 - (J + J) by abel, hJJ,
      sub_zero]
  have hdet : (V.map f).det * (V.map f).det = 1 := by
    rw [← Matrix.det_mul, hsq, Matrix.det_one]
  have key : ∀ x : ZMod 2, x * x = 1 → x = 1 := by decide
  have hdet' : f V.det = 1 := by
    rw [RingHom.map_det]
    exact key _ hdet
  rcases Int.even_or_odd V.det with he | ho
  · exfalso
    obtain ⟨k, hk⟩ := he
    rw [hk, map_add, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul] at hdet'
    exact zero_ne_one hdet'
  · exact ho
