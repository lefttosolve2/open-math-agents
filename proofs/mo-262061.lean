import OMAStatements.S_mo_262061

-- A root x has ‖x‖² = ‖3x - 1‖ ≤ max ‖x‖ 1, so ‖x‖ ≤ 1 and x ∈ ℤ₇; reducing mod 7 gives a root of
-- a² - 3a + 1 in ZMod 7, and there is none. An eigenvector (v₀, v₁) gives v₀ (x² - 3x + 1) = 0.

namespace OMA.P262061

theorem key : ∀ a : ZMod 7, a ^ 2 - 3 * a + 1 ≠ 0 := by decide

theorem no_root [Fact (Nat.Prime 7)] (x : ℚ_[7]) : x ^ 2 - 3 * x + 1 ≠ 0 := by
  intro h
  have hx : ‖x‖ ≤ 1 := by
    by_contra hc
    push Not at hc
    have e : x ^ 2 = 3 * x + (-1) := by linear_combination h
    have h3 : ‖(3 : ℚ_[7])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := 7) 3
    have h1 : ‖(-1 : ℚ_[7])‖ = 1 := by simp
    have hle : ‖x‖ ^ 2 ≤ max ‖3 * x‖ ‖(-1 : ℚ_[7])‖ := by
      rw [← norm_pow, e]; exact Padic.nonarchimedean _ _
    rw [norm_mul, h1] at hle
    have : ‖(3 : ℚ_[7])‖ * ‖x‖ ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    have hm : max (‖(3 : ℚ_[7])‖ * ‖x‖) 1 ≤ ‖x‖ := max_le this hc.le
    nlinarith
  set z : ℤ_[7] := ⟨x, hx⟩
  have hz : z ^ 2 - 3 * z + 1 = 0 := by
    apply Subtype.ext
    show ((z ^ 2 - 3 * z + 1 : ℤ_[7]) : ℚ_[7]) = ((0 : ℤ_[7]) : ℚ_[7])
    push_cast
    exact h
  have hm := congrArg (PadicInt.toZMod (p := 7)) hz
  simp only [map_sub, map_add, map_pow, map_mul, map_one, map_zero, map_ofNat] at hm
  exact key _ hm

end OMA.P262061

open OMA.P262061 in
theorem OMA.solution : type_of% @OMA.S_mo_262061.main := by
  intro _
  refine ⟨no_root, ?_⟩
  rintro ⟨x, v, hv, hA⟩
  have e0 := congrFun hA 0
  have e1 := congrFun hA 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  have h0 : v 0 * (x ^ 2 - 3 * x + 1) = 0 := by linear_combination (1 - x) * e0 - e1
  rcases mul_eq_zero.1 h0 with h | h
  · apply hv
    funext i
    fin_cases i
    · exact h
    · show v 1 = 0
      have : v 1 = (x - 2) * v 0 := by linear_combination e0
      rw [this, h, mul_zero]
  · exact no_root x h
