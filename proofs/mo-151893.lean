import OMAStatements.S_mo_151893
import Mathlib

/-!
Proof of mo-151893 with `n = 4`. Let `H = (1/2)(H₂ ⊗ H₂)` and rotate by the Cayley path
`R(u) = (I + uB)(I - uB)⁻¹`, `B = [(-1,1,-1)]ₓ`, on the last three coordinates, `u ∈ [0,1]`.
`U(u) = H · diag(1, R(u))` is orthogonal, `U 0 = H` and `U 1` is another normalized Hadamard
matrix (the rotation by `2π/3` permuting three coordinates with signs). With
`D = 1 + 3u²`, `p₁ = 1 - 4u - u²`, `p₂ = 1 - 5u²`, one has
`∑ |U_ij| = (7D + 3(1 + 4u - u²) + 3|p₁| + 3|p₂|) / (2D)`, so the energy stays at most
`2.34 < (2 - √2) · 4` along the path (its maximum is about `2.292`).
-/

namespace OMA.P_mo_151893

open OMA.S_mo_151893

noncomputable def D (u : ℝ) : ℝ := 1 + 3 * u ^ 2
noncomputable def q (u : ℝ) : ℝ := 1 + 4 * u - u ^ 2
noncomputable def p1 (u : ℝ) : ℝ := 1 - 4 * u - u ^ 2
noncomputable def p2 (u : ℝ) : ℝ := 1 - 5 * u ^ 2

noncomputable def N (u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![D u, p1 u, p2 u, q u],
    ![D u, -D u, D u, -D u],
    ![D u, q u, -p1 u, -p2 u],
    ![D u, -p2 u, -q u, p1 u]]

noncomputable def U (u : ℝ) : RealMatrix 4 := Matrix.of fun i j => N u i j / (2 * D u)

theorem Dpos (u : ℝ) : 0 < D u := by unfold D; positivity

theorem orth (u : ℝ) : U u * (U u).transpose = 1 := by
  have hD := (Dpos u).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, N, D, p1, p2, q, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    field_simp <;> ring

theorem sumabs (u : ℝ) :
    ∑ i, ∑ j, |U u i j| = (7 * D u + 3 * |q u| + 3 * |p1 u| + 3 * |p2 u|) / (2 * D u) := by
  have hD := Dpos u
  have h : ∀ i j, |U u i j| = |N u i j| / (2 * D u) := by
    intro i j
    simp only [U, Matrix.of_apply, abs_div]
    rw [abs_of_pos (by positivity : 0 < 2 * D u)]
  simp only [h, ← Finset.sum_div]
  congr 1
  simp [Fin.sum_univ_four, N, abs_neg, abs_of_pos hD]
  ring

end OMA.P_mo_151893

open OMA.S_mo_151893 OMA.P_mo_151893 in
theorem OMA.solution : type_of% @OMA.S_mo_151893.main := by
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨4, U, 117 / 50, by norm_num, ?_, ⟨orth 0, ?_⟩, ⟨orth 1, ?_⟩, ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have : Continuous fun u => N u i j := by
      fin_cases i <;> fin_cases j <;> simp [N, D, p1, p2, q] <;> fun_prop
    exact this.div (by unfold D; fun_prop) (fun u => (by have := Dpos u; positivity))
  · intro i j
    rw [h4]
    fin_cases i <;> fin_cases j <;> norm_num [U, N, D, p1, p2, q]
  · intro i j
    rw [h4]
    fin_cases i <;> fin_cases j <;> norm_num [U, N, D, p1, p2, q]
  · intro h
    have := congrFun (congrFun h 0) 1
    norm_num [U, N, D, p1, p2, q] at this
  · have hs : Real.sqrt 2 < 1415 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast
    linarith
  · intro t ht
    refine ⟨orth t, ?_⟩
    obtain ⟨h0, h1⟩ := ht
    unfold energy
    rw [h4, sumabs]
    have hD := Dpos t
    have hq : 0 ≤ q t := by unfold q; nlinarith
    rw [abs_of_nonneg hq]
    push_cast
    rw [show (4 : ℝ) ^ 2 - 2 * ((7 * D t + 3 * q t + 3 * |p1 t| + 3 * |p2 t|) / (2 * D t)) =
        16 - (7 * D t + 3 * q t + 3 * |p1 t| + 3 * |p2 t|) / D t by field_simp; ring]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hD]
    unfold D q
    rcases le_total 0 (p1 t) with ha | ha <;> rcases le_total 0 (p2 t) with hb | hb <;>
      simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> unfold p1 p2 at * <;> nlinarith
