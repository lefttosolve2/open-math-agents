import OMAReductions.R_Exponentials_four_exponentials_conjecture_R1
import Mathlib

/-!
For Q-linearly independent pairs (x 0, x 1) and (y 0, y 1), put w = x 0 * y 0, α = x 1 / x 0 and
β = y 1 / y 0. Then w ≠ 0 and α, β are irrational, and the four numbers w, α w, β w, α β w are
the four products x i * y j.
-/

namespace FourExpBridge

theorem pair_facts (x : Fin 2 → ℂ) (hx : LinearIndependent ℚ x) :
    x 0 ≠ 0 ∧ ∀ q : ℚ, x 1 / x 0 ≠ (q : ℂ) := by
  have hx' : LinearIndependent ℚ ![x 0, x 1] := by
    have e : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact hx
  rw [LinearIndependent.pair_iff] at hx'
  have h0 : x 0 ≠ 0 := by
    intro h
    have h1 := (hx' 1 0 (by simp [h])).1
    exact one_ne_zero h1
  refine ⟨h0, fun q hq => ?_⟩
  have h2 : x 1 = (q : ℂ) * x 0 := by
    rw [← hq]
    field_simp
  have h3 := (hx' (-q) 1 (by
    rw [h2]
    simp only [Rat.smul_def, one_smul]
    push_cast
    ring)).2
  exact one_ne_zero h3

end FourExpBridge

open Complex in
theorem OMA.solution : OMA.R_Exponentials_four_exponentials_conjecture_R1.H1 := by
  intro h x y hx hy
  obtain ⟨hx0, hxq⟩ := FourExpBridge.pair_facts x hx
  obtain ⟨hy0, hyq⟩ := FourExpBridge.pair_facts y hy
  have e1 : x 1 / x 0 * (x 0 * y 0) = x 1 * y 0 := by field_simp
  have e2 : y 1 / y 0 * (x 0 * y 0) = x 0 * y 1 := by field_simp
  have e3 : x 1 / x 0 * (y 1 / y 0) * (x 0 * y 0) = x 1 * y 1 := by field_simp
  rcases h (x 0 * y 0) (x 1 / x 0) (y 1 / y 0) (mul_ne_zero hx0 hy0) hxq hyq with
    h1 | h2 | h3 | h4
  · exact ⟨0, 0, h1⟩
  · rw [e1] at h2
    exact ⟨1, 0, h2⟩
  · rw [e2] at h3
    exact ⟨0, 1, h3⟩
  · rw [e3] at h4
    exact ⟨1, 1, h4⟩
