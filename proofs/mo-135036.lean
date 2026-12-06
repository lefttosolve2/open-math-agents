import OMAStatements.S_mo_135036
import Mathlib

/-!
# Proof for MO 135036: Explicit counterexample showing monotonicity need not be preserved

With `u(x, t) = 10 + (1 - t) * arctan x`, `f(x, t) = -arctan x`, and `c(x, t)` matching
`∂_t u - ∂²_x u + f` divided by `u` (which is strictly positive on `ℝ × (0, 3)`),
the PDE holds on `ℝ × (0, 3)`, `u(·, 0)` is monotone increasing, `f(·, t)` is antitone,
yet `u(·, 2)` is not monotone increasing.
-/

private lemma u_pos (x t : ℝ) (ht0 : 0 < t) (ht3 : t < 3) :
    10 + (1 - t) * Real.arctan x ≠ 0 := by
  have hlo : -2 < Real.arctan x := by
    have h := Real.neg_pi_div_two_lt_arctan x
    linarith [Real.pi_lt_four]
  have hhi : Real.arctan x < 2 := by
    have h := Real.arctan_lt_pi_div_two x
    linarith [Real.pi_lt_four]
  have h1 : |Real.arctan x| < 2 := abs_lt.mpr ⟨hlo, hhi⟩
  have h2 : |1 - t| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hprod : |(1 - t) * Real.arctan x| < 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (1 - t), abs_nonneg (Real.arctan x)]
  have hlow : -4 < (1 - t) * Real.arctan x := (abs_lt.mp hprod).1
  linarith

private lemma deriv_u_x (x t : ℝ) :
    deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y) x = (1 - t) * (1 / (1 + x ^ 2)) := by
  have hd : HasDerivAt (fun y : ℝ => 10 + (1 - t) * Real.arctan y)
      (0 + (1 - t) * (1 / (1 + x ^ 2))) x :=
    (hasDerivAt_const x 10).add ((Real.hasDerivAt_arctan x).const_mul (1 - t))
  rw [hd.deriv, zero_add]

private lemma deriv2_u_x (x t : ℝ) :
    deriv (deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y)) x =
      -2 * x * (1 - t) / (1 + x ^ 2) ^ 2 := by
  have hfun : deriv (fun y : ℝ => 10 + (1 - t) * Real.arctan y) =
      fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹ := by
    ext y
    rw [deriv_u_x y t, one_div]
  rw [hfun]
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (0 + ((2 : ℕ) : ℝ) * x ^ (2 - 1)) x :=
    (hasDerivAt_const x 1).add (hasDerivAt_pow 2 x)
  have hinv : HasDerivAt (fun y : ℝ => (1 + y ^ 2)⁻¹)
      (-(0 + ((2 : ℕ) : ℝ) * x ^ (2 - 1)) / (1 + x ^ 2) ^ 2) x :=
    hsq.inv hne
  have htot := hinv.const_mul (1 - t)
  rw [htot.deriv]
  norm_num
  ring

private lemma deriv_u_t (x t : ℝ) :
    deriv (fun s : ℝ => 10 + (1 - s) * Real.arctan x) t = -Real.arctan x := by
  have hd : HasDerivAt (fun s : ℝ => 10 + (1 - s) * Real.arctan x)
      (0 + (0 - 1) * Real.arctan x) t :=
    (hasDerivAt_const t 10).add (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul_const (Real.arctan x))
  rw [hd.deriv]
  ring

private lemma strictMono_arctan_aux : StrictMono Real.arctan := by
  apply strictMono_of_deriv_pos
  · intro x
    rw [(Real.hasDerivAt_arctan x).deriv]
    positivity

/-- Proof of `OMA.S_mo_135036.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht0 ht3
    dsimp only
    rw [deriv2_u_x, deriv_u_t]
    have hne := u_pos x t ht0 ht3
    field_simp [hne]
    ring
  · intro x y hxy
    dsimp only
    have h := strictMono_arctan_aux.monotone hxy
    linarith
  · intro t _ _ x y hxy
    dsimp only
    have h := strictMono_arctan_aux.monotone hxy
    linarith
  · intro hmono
    have hle := hmono (show (0 : ℝ) ≤ 1 by norm_num)
    dsimp only at hle
    have hlt : Real.arctan 0 < Real.arctan 1 := strictMono_arctan_aux (show (0 : ℝ) < 1 by norm_num)
    linarith
