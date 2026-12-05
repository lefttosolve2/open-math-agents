import OMAStatements.S_mo_509401

theorem OMA.solution : type_of% @OMA.S_mo_509401.main := by
  intro s k hsk
  simp only
  have hd : ∀ n : ℕ, iteratedDeriv k (fun z : ℂ => (z + 1) ^ (-(s : ℤ))) (n : ℂ) =
      (∏ i ∈ Finset.range k, (((-(s : ℤ) : ℤ) : ℂ) - i)) * ((n : ℂ) + 1) ^ (-(s : ℤ) - k) := by
    intro n
    rw [iteratedDeriv_comp_add_const (f := fun z : ℂ => z ^ (-(s : ℤ))), iteratedDeriv_eq_iterate]
    exact iter_deriv_zpow _ _ _
  rw [tsum_congr hd, tsum_mul_left]
  have hre : 1 < ((s + k : ℕ) : ℂ).re := by simp; exact_mod_cast hsk
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  congr 1
  · push_cast
    rfl
  · refine tsum_congr fun n => ?_
    rw [Complex.cpow_natCast, one_div, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring
