import OMAStatements.S_mo_509401
import Mathlib

-- Proof against the statement in pull request 130240.

namespace OMA.S_mo_509401.W

theorem sol : ∀ s k : ℕ, 1 < s + k →
    let f : ℂ → ℂ := fun z => (z + 1) ^ (-(s : ℤ))
    (∑' n : ℕ, iteratedDeriv k f (n : ℂ)) =
      (∏ i ∈ Finset.range k, (-(s : ℂ) - i)) * riemannZeta (s + k : ℕ) := by
  intro s k hsk f
  have hd : ∀ z : ℂ, iteratedDeriv k f z =
      (∏ i ∈ Finset.range k, (-(s : ℂ) - i)) * (z + 1) ^ (-(s : ℤ) - k) := by
    intro z
    have h1 := congrFun (iteratedDeriv_comp_add_const (n := k) (f := fun y : ℂ => y ^ (-(s : ℤ)))
      (s := (1 : ℂ))) z
    simp only [f]
    rw [h1, iteratedDeriv_eq_iterate, iter_deriv_zpow]
    push_cast
    rfl
  simp only [hd]
  rw [tsum_mul_left, zeta_nat_eq_tsum_of_gt_one hsk]
  congr 1
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (s + k)) := by
    have := Real.summable_one_div_nat_pow.mpr hsk
    refine (Summable.of_norm ?_)
    refine this.congr (fun n => ?_)
    simp [norm_div, norm_pow]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero]
  rw [zero_pow (by omega : s + k ≠ 0), div_zero, zero_add]
  apply tsum_congr
  intro n
  rw [show (-(s : ℤ) - (k : ℤ)) = -((s + k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  push_cast
  rw [one_div]

end OMA.S_mo_509401.W

theorem OMA.solution : type_of% @OMA.S_mo_509401.main := OMA.S_mo_509401.W.sol
