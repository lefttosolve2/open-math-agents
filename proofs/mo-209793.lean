import OMAStatements.S_mo_209793
import Mathlib

namespace OMA.P_mo_209793
open OMA.S_mo_209793

theorem mixed_prod (f g : ℝ → ℝ) :
    mixed (fun u v => f u * g v) = fun u v => deriv f u * deriv g v := by
  funext x y
  unfold mixed
  have h1 : (fun u => deriv (fun v => f u * g v) y) = fun u => f u * deriv g y := by
    funext u; simp only [deriv_const_mul_field']
  rw [h1]
  simp only [deriv_mul_const_field']

theorem iter (n : ℕ) : ∀ (f g : ℝ → ℝ) (x y : ℝ),
    (mixed^[n]) (fun u v => f u * g v) x y = iteratedDeriv n f x * iteratedDeriv n g y := by
  induction n with
  | zero => intro f g x y; simp
  | succ n ih =>
    intro f g x y
    rw [Function.iterate_succ_apply, mixed_prod, ih, iteratedDeriv_succ', iteratedDeriv_succ']

end OMA.P_mo_209793

open OMA.S_mo_209793 OMA.P_mo_209793 in
theorem OMA.solution : type_of% @OMA.S_mo_209793.main := by
  intro f g x y
  refine ⟨fun n => iter n f g x y, fun z hz => ?_⟩
  simp only [iter] at hz
  have := (hasSum_nat_add_iff' 1).mpr hz
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, iteratedDeriv_zero, one_mul] at this
  simp only [mul_assoc] at this ⊢
  exact this
