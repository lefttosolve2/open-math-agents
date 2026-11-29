import OMAStatements.S_mo_427663

namespace OMA.S_mo_427663.Aux

theorem step (a : ℕ → ℂ) (h : ∀ n : ℕ, HasSum (fun m : ℕ => a (m + n + 1)) (a n)) (n : ℕ) :
    a n = 2 * a (n + 1) := by
  have h1 := h n
  have h2 := h (n + 1)
  have h3 : HasSum (fun m : ℕ => a (m + 1 + n + 1)) (a n - a (0 + n + 1)) := by
    have := (hasSum_nat_add_iff' 1).2 h1
    simpa [Finset.sum_range_one] using this
  have h4 : HasSum (fun m : ℕ => a (m + (n + 1) + 1)) (a (n + 1)) := h2
  have h5 : (fun m : ℕ => a (m + 1 + n + 1)) = (fun m : ℕ => a (m + (n + 1) + 1)) := by
    funext m; congr 1; omega
  rw [h5] at h3
  have := h3.unique h4
  simp at this
  linear_combination this

end OMA.S_mo_427663.Aux

theorem OMA.solution : type_of% @OMA.S_mo_427663.main := by
  intro a h n
  induction n with
  | zero => simp
  | succ k ih =>
    have := OMA.S_mo_427663.Aux.step a h k
    rw [pow_succ]
    have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [eq_div_iff h2] at ih
    rw [eq_div_iff (mul_ne_zero h2 two_ne_zero)]
    linear_combination (-(2 : ℂ) ^ k) * this + ih
