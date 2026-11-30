import OMAStatements.S_mo_481875

-- Problem: Ramanujan's class invariant g₅₈ and 396^4 (MathOverflow 481875)
-- Upstream: formal-conjectures statements/mo-481875.lean (declaration OMA.S_mo_481875.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- With u = (5 + √29)/2 = g², 1/u = (√29 - 5)/2, so g^12 + g^(-12) = u^6 + (1/u)^6 = 19602,
-- and 2^6 · 19602² = 396^4.

open OMA.S_mo_481875 in
theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  set r := Real.sqrt 29 with hrdef
  have hr : r ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set u := (5 + r) / 2 with hu
  set g := Real.sqrt u with hgdef
  have hg2 : g ^ 2 = u := Real.sq_sqrt (by positivity)
  have h12 : g ^ (12 : ℤ) = u ^ 6 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show g ^ 12 = (g ^ 2) ^ 6 by ring, hg2]
  have hinv : u⁻¹ = (r - 5) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [hu]
    linear_combination hr / 4
  have hm12 : g ^ (-12 : ℤ) = ((r - 5) / 2) ^ 6 := by
    rw [zpow_neg, h12, ← inv_pow, hinv]
  rw [h12, hm12, hu]
  have key : ((5 + r) / 2) ^ 6 + ((r - 5) / 2) ^ 6 = 19602 := by
    linear_combination (21091 / 32 + 101 / 8 * r ^ 2 + 1 / 32 * r ^ 4) * hr
  rw [key]
  norm_num
