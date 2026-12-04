import OMAStatements.S_mo_446096
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_446096.main := by
  intro p hp
  refine ⟨fun A B _ _ q hq inj φ ψ d e hd he => ?_, fun δ h ha => ?_⟩
  · have h x : (p : A) * (d x - e x) = φ x - ψ x := by rw [hd, he]; ring
    refine ⟨fun x y => by beta_reduce; rw [← map_add]; congr 1; apply inj; simp only [mul_add, h, map_add]; ring, fun x y => ?_⟩
    beta_reduce
    rw [inj (show (p : A) * (d (x * y) - e (x * y)) = p * (φ x * (d y - e y) + ψ y * (d x - e x)) by simp only [mul_add, mul_left_comm (p : A), h, map_mul]; ring)]
    simp [hd, he, hq]
  have h1 : δ 1 = 0 := by simpa [hp.ne_zero] using h 1
  have h2 : δ 2 = 0 := by simpa [h1] using ha 1 1
  have := h 2
  have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hp.two_le
  simp [h2] at *
  linarith
