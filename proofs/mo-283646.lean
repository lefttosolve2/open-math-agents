import OMAStatements.S_mo_283646

namespace OMA.P_mo_283646
open OMA.S_mo_283646

theorem solution : ∀ t x : ℝ,
    deriv (fun s : ℝ => x ^ 2 - s) t +
      (deriv (deriv (fun y : ℝ => y ^ 2 - t)) x) / 2 = 0 ∧
    deriv (fun s : ℝ => x ^ 2 - s) t -
      (deriv (deriv (fun y : ℝ => y ^ 2 - t)) x) / 2 = -2 := by
  intro t x
  have h1 : deriv (fun s : ℝ => x ^ 2 - s) t = -1 := by
    have hd : HasDerivAt (fun s : ℝ => x ^ 2 - s) (0 - 1) t :=
      (hasDerivAt_const t (x ^ 2)).sub (hasDerivAt_id t)
    have h := hd.deriv
    linarith
  have h2 : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by
    ext y
    have hd : HasDerivAt (fun z : ℝ => z ^ 2 - t) ((2 : ℕ) * y ^ (2 - 1) - 0) y :=
      (hasDerivAt_pow 2 y).sub (hasDerivAt_const y t)
    rw [hd.deriv]
    norm_num
  have h3 : deriv (deriv (fun y : ℝ => y ^ 2 - t)) x = 2 := by
    rw [h2]
    have hd : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    have h := hd.deriv
    linarith
  rw [h1, h3]
  constructor <;> norm_num

end OMA.P_mo_283646

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := OMA.P_mo_283646.solution
