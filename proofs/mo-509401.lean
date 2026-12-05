import OMAStatements.S_mo_509401
open scoped BigOperators
namespace D7Zeta509401

theorem formula (s k : ℕ) (hs : 1 < s + k) :
    let f : ℂ → ℂ := fun z => (z + 1) ^ (-(s : ℤ))
    (∑' n : ℕ, iteratedDeriv k f (n : ℂ)) =
      (∏ i ∈ Finset.range k, (-(s : ℂ) - i)) * riemannZeta (s + k : ℕ) := by
  let f : ℂ → ℂ := fun z => (z + 1) ^ (-(s : ℤ))
  change (∑' n : ℕ, iteratedDeriv k f (n : ℂ)) = _
  have hd (z : ℂ) : iteratedDeriv k f z =
      (∏ i ∈ Finset.range k, (-(s : ℂ) - i)) * (z + 1) ^ (-((s + k : ℕ) : ℤ)) := by
    dsimp only [f]
    rw [iteratedDeriv_comp_add_const k (fun w : ℂ => w ^ (-(s : ℤ))) 1]
    have h := iteratedDerivWithin_zpow (𝕜 := ℂ) (-(s : ℤ)) k isOpen_univ
      (Set.mem_univ (z + 1))
    rw [iteratedDerivWithin_univ] at h
    have he : -(s : ℤ) - (k : ℤ) = -((s + k : ℕ) : ℤ) := by omega
    simpa only [Int.cast_neg, Int.cast_natCast, he] using h
  simp_rw [hd]
  rw [tsum_mul_left]
  congr 1
  have hp : 1 < ((s + k : ℕ) : ℂ).re := by exact_mod_cast hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hp]
  apply tsum_congr
  intro n
  simp only [zpow_neg, zpow_natCast, Complex.cpow_natCast, one_div]

end D7Zeta509401

theorem OMA.solution : type_of% @OMA.S_mo_509401.main := D7Zeta509401.formula
