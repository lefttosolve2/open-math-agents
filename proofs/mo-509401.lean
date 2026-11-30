import OMAStatements.S_mo_509401

theorem OMA.solution : type_of% @OMA.S_mo_509401.main := by
  intro s k hsk
  dsimp
  let c : ℂ := ∏ i ∈ Finset.range k, (-(s : ℂ) - i)
  have hz (z : ℂ) : iteratedDeriv k (fun w : ℂ => w ^ (-(s : ℤ))) z =
      c * z ^ (-(s : ℤ) - (k : ℤ)) := by
    have h := iteratedDerivWithin_zpow (𝕜 := ℂ) (-(s : ℤ)) k isOpen_univ
      (show z ∈ (Set.univ : Set ℂ) by trivial)
    simpa [c, iteratedDerivWithin_univ] using h
  have hzeta : riemannZeta (s + k : ℕ) = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (s + k) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow]
    · simp_rw [Complex.cpow_natCast]
    · exact_mod_cast hsk
  change (∑' n : ℕ, iteratedDeriv k (fun z : ℂ => (z + 1) ^ (-(s : ℤ))) n) =
    c * riemannZeta (s + k : ℕ)
  rw [hzeta, ← tsum_mul_left]
  congr 1
  funext n
  rw [iteratedDeriv_comp_add_const k (fun w : ℂ => w ^ (-(s : ℤ))) 1]
  dsimp only
  rw [hz]
  congr 1
  have hexp : -(s : ℤ) - (k : ℤ) = -((s + k : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_neg, zpow_natCast, one_div]
