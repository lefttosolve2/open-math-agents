import OMAStatements.S_mo_248252

open OMA.S_mo_248252

namespace OMA.P_mo_248252
end OMA.P_mo_248252

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  intro S hS
  set P : ℝ[X] := X + ∏ s ∈ S, (X - C s) with hP
  have hev : ∀ x : ℝ, P.eval x = x + ∏ s ∈ S, (x - s) := by
    intro x
    simp [hP, eval_prod]
  refine ⟨fun _ => 1, fun x => P.eval x / x, fun n => if n = 0 then 1 else 0,
    fun n => P.coeff n, by simp, ?_, ?_, ?_⟩
  · show P.coeff 0 ≠ 0
    rw [coeff_zero_eq_eval_zero, hev, zero_add, Finset.prod_ne_zero_iff]
    intro s hs
    have := (hS hs).1
    simp only [zero_sub, ne_eq, neg_eq_zero]
    exact this.ne'
  · intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    constructor
    · have := hasSum_single (f := fun n : ℕ => (if n = 0 then (1 : ℝ) else 0) * x ^ (n : ℝ)) 0
        (fun n hn => by simp [hn])
      simpa using this
    · have h := hasSum_sum_of_ne_finset_zero (f := fun n : ℕ => P.coeff n * x ^ ((n : ℝ) - 1))
        (s := P.support) (L := SummationFilter.unconditional ℕ) (fun n hn => by
          have : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
          simp [this])
      convert h using 1
      show P.eval x / x = _
      rw [eval_eq_sum, Polynomial.sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n _
      rw [Real.rpow_sub_one hx0, Real.rpow_natCast]
      ring
  · intro x hx
    have hx0 : x ≠ 0 := (hS hx).1.ne'
    show (1 : ℝ) = P.eval x / x
    rw [hev, Finset.prod_eq_zero hx (sub_self x), add_zero, div_self hx0]
