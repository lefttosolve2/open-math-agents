import OMAStatements.S_mo_334431

open Polynomial

namespace OMA.S_mo_334431

theorem consecutive_double (R : Type) [CommRing R] (a d : R) (n : ℕ) :
    consecutive a d (2 * n) = consecutive a d n *
      (consecutive a d n).comp (X - C ((n : R) * d)) := by
  let f (i : ℕ) : R[X] := X - C (a + (i : R) * d)
  change (∏ i ∈ Finset.range (2 * n), f i) =
    (∏ i ∈ Finset.range n, f i) *
      Polynomial.compRingHom (X - C ((n : R) * d)) (∏ i ∈ Finset.range n, f i)
  rw [two_mul, Finset.prod_range_add, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [f, coe_compRingHom_apply, sub_comp, X_comp, C_comp, sub_sub, ← map_add]
  congr 2
  push_cast
  ring

theorem translated_coefficient (R : Type) [Field R] (p : R[X]) (c : R) (n : ℕ)
    (hp : p.natDegree ≤ n) (hn : ∀ l ≤ n, (l.factorial : R) ≠ 0) (k : ℕ) (hk : k ≤ n) :
    (k.factorial : R) * (p.comp (X + C c)).coeff k =
      ∑ l ∈ Finset.range (n - k + 1),
        ((k + l).factorial : R) * p.coeff (k + l) * c ^ l / (l.factorial : R) := by
  let T := Polynomial.compRingHom (X + C c)
  have hsum := congrArg T (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp))
  rw [map_sum] at hsum
  have hexpand : p.comp (X + C c) =
      ∑ j ∈ Finset.range (n + 1), C (p.coeff j) * (X + C c) ^ j := by
    simpa only [T, coe_compRingHom_apply, mul_comp, C_comp, pow_comp, X_comp] using hsum
  rw [hexpand, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_add_C_pow, Finset.mul_sum]
  let f (j : ℕ) := (k.factorial : R) * (p.coeff j * (c ^ (j - k) * (j.choose k : R)))
  change (∑ j ∈ Finset.range (n + 1), f j) = _
  rw [show n + 1 = k + (n - k + 1) by omega, Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range k, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := by
    have hh := Finset.mem_range.mp hl
    omega
  have hfact : ((k + l).choose k : R) * (k.factorial : R) * (l.factorial : R) =
      ((k + l).factorial : R) := by
    have ht : (k + l).choose k * k.factorial * l.factorial = (k + l).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l))
    simpa only [Nat.cast_mul] using congrArg (fun v : ℕ => (v : R)) ht
  apply (eq_div_iff (hn l hl')).2
  simp only [f, Nat.add_sub_cancel_left]
  linear_combination (p.coeff (k + l) * c ^ l) * hfact

end OMA.S_mo_334431

open OMA.S_mo_334431

theorem OMA.solution : type_of% @OMA.S_mo_334431.main :=
  ⟨consecutive_double, translated_coefficient⟩
