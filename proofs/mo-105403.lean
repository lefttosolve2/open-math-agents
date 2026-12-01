import OMAStatements.S_mo_105403
import Mathlib

open Finset MvPolynomial OMA.S_mo_105403

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_105403.main := by
  classical
  have pmono {ι σ : Type} (s : Finset ι) (d : ι → σ →₀ ℕ) (c : ι → ℝ) :
      (∏ i ∈ s, monomial (d i) (c i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih, monomial_mul]
  intro n q P hnn hP
  have msum : (∑ f : Active q → Fin n, routeMass q P f) = 1 := by
    unfold routeMass; rw [← Fintype.prod_sum]; simp [hP]
  have pgf : stepPGF q P = ∑ f : Active q → Fin n, monomial (routeNext q f) (routeMass q P f) := by
    unfold stepPGF routeNext routeMass; rw [Fintype.prod_sum, mul_sum]
    exact sum_congr rfl fun f _ => by rw [pmono, monomial_mul]; simp
  refine ⟨fun s => ⟨by rw [pgf]; simp [transition, coeff_monomial, sum_filter],
    by unfold transition routeMass; exact sum_nonneg fun f _ => prod_nonneg fun i _ => hnn i.1 (f i)⟩, msum, fun j => ?_⟩
  unfold mean routeNext
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [add_mul, sum_mul, sum_add_distrib]
  rw [sum_comm]
  simp only [← mul_sum, msum, mul_one, remainder, Finsupp.onFinset_apply]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  unfold routeMass
  calc (∑ f : Active q → Fin n, (if f i = j then (1 : ℝ) else 0) * ∏ a, P a.1 (f a))
      = ∑ f : Active q → Fin n, ∏ a : Active q, (if a = i then if f a = j then (1 : ℝ) else 0 else 1) * P a.1 (f a) :=
        sum_congr rfl fun f _ => by rw [prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ a : Active q, ∑ b : Fin n, (if a = i then if b = j then (1 : ℝ) else 0 else 1) * P a.1 b :=
        (Fintype.prod_sum fun a b => (if a = i then if b = j then (1 : ℝ) else 0 else 1) * P a.1 b).symm
    _ = ∏ a : Active q, if a = i then P i.1 j else 1 :=
        prod_congr rfl fun a _ => by by_cases h : a = i <;> [subst h; simp [h, hP]] <;> simp
    _ = P i.1 j := by simp
