import OMAStatements.S_mse_4655227
import Mathlib

/-!
# Proof of MSE 4655227: Regular tetrahedra cannot fill an edge by whole dihedral angles

We prove `π / 3 < arccos (1 / 3) < 2 * π / 5`, and deduce that no natural number `n`
satisfies `n * arccos (1 / 3) = 2 * π` (as `n = 0` contradicts `π > 0`, and `n ≥ 1` forces
`5 < n < 6`). For `arccos (1 / 3) < 2 * π / 5`, we note `cos (3 * (2π/5)) = cos (2 * (2π/5))`
gives `4 * c ^ 2 + 2 * c - 1 = 0` for `c = cos (2 * π / 5) > 0`, forcing `c < 1 / 3`.
-/

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo : Real.pi / 3 < Real.arccos (1 / 3) := by
    have hcos_eq : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
    rw [← hcos_eq]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hhi : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    set θ : ℝ := 2 * Real.pi / 5
    set c : ℝ := Real.cos θ
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt_pi2 : θ < Real.pi / 2 := by dsimp [θ]; linarith
    have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_pi2⟩
    have hc_lt_one : c < 1 := by
      have h1 : Real.cos θ < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, by linarith⟩ hθ_pos
      simpa [c] using h1
    have h32 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
      have hsum : 3 * θ + 2 * θ = 2 * Real.pi := by dsimp [θ]; ring
      rw [show 3 * θ = 2 * Real.pi - 2 * θ by linarith]
      exact Real.cos_two_pi_sub (2 * θ)
    have hcos2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := Real.cos_two_mul θ
    have hcos3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul θ
    have hpoly : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by
      have h0 : 4 * c ^ 3 - 3 * c = 2 * c ^ 2 - 1 := by rw [← hcos3, ← hcos2, h32]
      linarith [show (c - 1) * (4 * c ^ 2 + 2 * c - 1) = (4 * c ^ 3 - 3 * c) - (2 * c ^ 2 - 1) by ring]
    have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 :=
      (mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr hc_lt_one.ne)
    have hc_lt : c < 1 / 3 := by
      by_contra hge
      push Not at hge
      have : 0 < 4 * c ^ 2 + 2 * c - 1 := by nlinarith
      linarith
    have hcos_eq : Real.arccos c = θ :=
      Real.arccos_cos hθ_pos.le (by linarith)
    rw [← hcos_eq]
    exact Real.strictAntiOn_arccos ⟨by linarith, hc_lt_one.le⟩ ⟨by norm_num, by norm_num⟩ hc_lt
  refine ⟨hlo, hhi, ?_⟩
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp at hn
  · have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    have h1 : (n : ℝ) * (Real.pi / 3) < 2 * Real.pi := by
      calc
        (n : ℝ) * (Real.pi / 3) < (n : ℝ) * Real.arccos (1 / 3) :=
          mul_lt_mul_of_pos_left hlo (by positivity)
        _ = 2 * Real.pi := hn
    have h2 : 2 * Real.pi < (n : ℝ) * (2 * Real.pi / 5) := by
      calc
        2 * Real.pi = (n : ℝ) * Real.arccos (1 / 3) := hn.symm
        _ < (n : ℝ) * (2 * Real.pi / 5) := mul_lt_mul_of_pos_left hhi (by positivity)
    have hn_lt6 : (n : ℝ) < 6 := by nlinarith
    have hn_gt5 : (5 : ℝ) < n := by nlinarith
    have hn_lt : n < 6 := by exact_mod_cast hn_lt6
    have hn_gt : 5 < n := by exact_mod_cast hn_gt5
    omega
