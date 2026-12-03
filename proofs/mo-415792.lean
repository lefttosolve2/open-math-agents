import OMAStatements.S_mo_415792

open Filter
namespace D7Stirling

lemma normalize (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ)^(n-2) / (Real.sqrt (2*(n : ℝ)*Real.pi) * ((n : ℝ)/Real.exp 1)^n) =
      1/Real.sqrt (2*Real.pi) * Real.exp n * (n : ℝ)^(-(5/2 : ℝ)) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : (n : ℝ)^(-(5/2 : ℝ)) = ((n : ℝ)^2*Real.sqrt (n : ℝ))⁻¹ := by
    rw [show -(5/2 : ℝ) = -((2 : ℝ)+1/2) by ring,
      Real.rpow_neg hn0.le, Real.rpow_add hn0,
      Real.rpow_ofNat (n : ℝ) 2, ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt (2*(n : ℝ)*Real.pi) =
      Real.sqrt (2*Real.pi) * Real.sqrt (n : ℝ) := by
    rw [show 2*(n : ℝ)*Real.pi = (2*Real.pi)*(n : ℝ) by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2*Real.pi)]
  have hp : (n : ℝ)^n = (n : ℝ)^(n-2)*(n : ℝ)^2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hr, hs, div_pow, Real.exp_one_pow, hp]
  have hT : (n : ℝ)^(n-2) ≠ 0 := pow_ne_zero _ hn0.ne'
  have hS : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hπ : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
  field_simp [hT, hn0.ne', hS, hπ, Real.exp_ne_zero]
  <;> ring

theorem whole : type_of% @OMA.S_mo_415792.main := by
  have hnum : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (n : ℝ)^(n-2)) (fun n : ℕ => (n : ℝ)^(n-2)) := .refl
  have hquot := hnum.div Stirling.factorial_isEquivalent_stirling
  have hq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (n : ℝ)^(n-2)/(n.factorial : ℝ))
      (fun n : ℕ => (n : ℝ)^(n-2) /
        (Real.sqrt (2*(n : ℝ)*Real.pi) * ((n : ℝ)/Real.exp 1)^n)) := by
    convert! hquot using 1
  apply hq.congr_right
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact normalize n hn

end D7Stirling

theorem OMA.solution : type_of% @OMA.S_mo_415792.main := D7Stirling.whole
