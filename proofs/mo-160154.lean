import OMAStatements.S_mo_160154
import Mathlib

-- Problem: mo-160154
-- Upstream: https://mathoverflow.net/questions/160154
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux160154

open Matrix in
theorem aux (n : ℕ) (hn : 2 ≤ n) (R : Type) [CommRing R] [Nontrivial R]
    (φ : Matrix (Fin n) (Fin n) ℂ →+* R) : False := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have h1 : φ (single i i (1:ℂ)) = φ (single j j (1:ℂ)) := by
    have a : single i i (1:ℂ) = single i j 1 * single j i 1 := by simp
    have b : single j j (1:ℂ) = single j i 1 * single i j 1 := by simp
    rw [a, b, map_mul, map_mul, mul_comm]
  have h2 : φ (single i i (1:ℂ)) * φ (single j j (1:ℂ)) = 0 := by
    rw [← map_mul, single_mul_single_of_ne (h := hij), map_zero]
  have h3 : φ (single i i (1:ℂ)) = 0 := by
    have a : single i i (1:ℂ) = single i i 1 * single i i 1 := by simp
    rw [a, map_mul]
    nth_rewrite 2 [h1]
    exact h2
  have h4 : ∀ k : Fin n, φ (single k k (1:ℂ)) = 0 := by
    intro k
    have a : single k k (1:ℂ) = single k i 1 * single i i 1 * single i k 1 := by simp
    rw [a, map_mul, map_mul, h3]; simp
  have h5 : (1 : Matrix (Fin n) (Fin n) ℂ) = ∑ k, single k k (1:ℂ) := by
    ext a b
    rcases eq_or_ne a b with rfl | h
    · simp [Matrix.sum_apply, single_apply]
    · have : ∀ x : Fin n, ¬ (x = a ∧ x = b) := fun x hx => h (hx.1.symm.trans hx.2)
      simp [Matrix.sum_apply, one_apply, h, this]
  have h6 : φ 1 = 0 := by
    rw [h5, map_sum]; simp [h4]
  rw [map_one] at h6
  exact one_ne_zero h6

end OMA.Aux160154

theorem OMA.solution : type_of% @OMA.S_mo_160154.main := by
  intro n hn R _ _
  exact ⟨fun φ => OMA.Aux160154.aux n hn R φ⟩
