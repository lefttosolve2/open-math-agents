import OMAStatements.S_mo_77022
import Mathlib

namespace OMA.P77022

theorem fam (n : ℕ) (s : ℚ) :
    (let t : ℚ := 1 - s
     let x : ℚ := t * (s ^ n + t ^ n)
     let y : ℚ := s * (s ^ n + t ^ n)
     x ^ n + y ^ n = (x + y) ^ (n + 1)) := by
  intro t x y
  have h1 : x + y = s ^ n + t ^ n := by
    show t * (s ^ n + t ^ n) + s * (s ^ n + t ^ n) = _
    have : s + t = 1 := by show s + (1 - s) = 1; ring
    calc t * (s ^ n + t ^ n) + s * (s ^ n + t ^ n) = (s + t) * (s ^ n + t ^ n) := by ring
      _ = _ := by rw [this, one_mul]
  rw [h1]
  show (t * (s ^ n + t ^ n)) ^ n + (s * (s ^ n + t ^ n)) ^ n = _
  rw [mul_pow, mul_pow, pow_succ]
  ring

end OMA.P77022

theorem OMA.solution : type_of% @OMA.S_mo_77022.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro n s
  exact OMA.P77022.fam n s
