import OMAReductions.R_mo_262380_R1_H2_R1
-- Credit: @billylubanski
-- Uses the complete-period identity proved by @masmt555 in reduction mo-262380.R1.
open Finset Polynomial OMA.MockTheta

theorem OMA.solution : OMA.R_mo_262380_R1_H2_R1.H2 := by
  intro m v hm Q
  have mp : 0 < m := by rcases hm with ⟨j,h⟩; omega
  let z := Complex.exp (2*Real.pi*Complex.I/(m:ℂ))
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m mp.ne'
  rw [cyclotomic_eq_minpoly hz mp]
  apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral mp)
  let q := fun t : ℕ => ∑ n ∈ range t, ∏ j ∈ Icc 1 n, z*(1+z^j)^2
  have eqQ (t : ℕ) : aeval z (Q t) = q t := eval_sum z t
  have hp := (odd_order_blocks hm hz).2 v 0
  change 3*q (v*m+0)=((4:ℂ)^v-1)*q m+3*4^v*q 0 at hp
  have zero : q 0=0 := by simp [q]
  simp only [Nat.add_zero, zero, mul_zero, add_zero] at hp
  have geo := geom_sum_mul (4:ℂ) v
  have gc : 3*(∑ i ∈ range v, (4:ℂ)^i)=(4:ℂ)^v-1 := by linear_combination geo
  simp only [map_sub,map_mul,aeval_C,eqQ]
  push_cast
  linear_combination (hp - gc * q m)/3
