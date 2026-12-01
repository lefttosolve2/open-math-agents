import OMAStatements.S_mo_264313
import Mathlib

-- Problem: lines in a hypersurface through a nonsingular point (MathOverflow 264313)
-- Counterexample: n = 4, f = x₀² + x₁² - x₂² + x₃ over ℚ, x = 0 (nonsingular: ∂f/∂x₃ = 1).
-- The lines through 0 in the directions v_s = (1 - s², 2s, 1 + s², 0), s = 0, 1, 2, ..., lie on
-- the cone x₀² + x₁² = x₂², x₃ = 0, so they lie in X; they are pairwise non-proportional and span
-- a subspace W ⊆ {x₃ = 0} of dimension < 4. But v₀ + v₁ = (1, 2, 3, 0) ∈ W has f = -4 ≠ 0.

namespace OMA.P264313

open MvPolynomial

noncomputable def f : MvPolynomial (Fin 4) ℚ := X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 + X 3

def vec (s : ℕ) : Fin 4 → ℚ := ![1 - (s : ℚ) ^ 2, 2 * s, 1 + (s : ℚ) ^ 2, 0]

theorem eval_f (y : Fin 4 → ℚ) : eval y f = y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 + y 3 := by
  simp [f]

theorem vec_noncol (i j : ℕ) (hij : i ≠ j) (c : ℚ) : vec i ≠ c • vec j := by
  intro h
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp [vec] at e1 e2
  have key : ((i : ℚ) - j) * (1 - i * j) = 0 := by
    linear_combination (-(j : ℚ)) * e2 + (1 + (j : ℚ) ^ 2) / 2 * e1
  rcases mul_eq_zero.1 key with h1 | h1
  · exact hij (by exact_mod_cast sub_eq_zero.1 h1)
  · have h2 : (i : ℚ) * j = 1 := by linarith
    have h3 : i * j = 1 := by exact_mod_cast h2
    have hi : i = 1 := Nat.eq_one_of_mul_eq_one_right h3
    have hj : j = 1 := Nat.eq_one_of_mul_eq_one_left h3
    exact hij (hi.trans hj.symm)

end OMA.P264313

open OMA.P264313 MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264313.main) := by
  intro hmain
  obtain ⟨N₀, hN⟩ := hmain 4 f.totalDegree
  set N := N₀ + 2
  let v : Fin N → (Fin 4 → ℚ) := fun j => vec j.val
  set W : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ (Set.range v) with hW
  have hWle : W ≤ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) 3) := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp [v, vec]
  have hWlt : W < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => ?_
    have hm : (Pi.single 3 1 : Fin 4 → ℚ) ∈ W := by rw [htop]; trivial
    have := hWle hm
    simp at this
  have hrank : Module.finrank ℚ W < 4 := by
    have := Submodule.finrank_lt hWlt.ne
    simpa using this
  have hcon := hN N (by omega) ℚ f rfl W hrank 0 (by rw [eval_f]; simp)
    ⟨3, by simp [f]⟩ v (fun j h => by
      have := congrFun h 2
      simp [v, vec] at this
      nlinarith [sq_nonneg (j.val : ℚ)])
    (fun i j hij c => vec_noncol i.val j.val (fun h => hij (Fin.ext h)) c)
    (fun j t => ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), by
      rw [zero_add, eval_f]; simp [v, vec] <;> ring⟩) rfl
  have hw : v ⟨0, by omega⟩ + v ⟨1, by omega⟩ ∈ W :=
    W.add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  have := hcon _ hw
  rw [zero_add, eval_f] at this
  have h1N : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  simp [v, vec, h1N] at this <;> norm_num at this
