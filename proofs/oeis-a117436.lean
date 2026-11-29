import OMAStatements.S_oeis_a117436
import Mathlib

/-!
Proof of Søren G. Have's conjecture on OEIS A117436.

Write s(d) for the coefficient of x^d in sec(2x). Since the k-th column has e.g.f.
(x^k/k!) sec(2x), T(k+d, k) = (k+d)!/k! * s(d). On the other side,
binomial(-(k+1), d) = (-(k+1)) (-(k+2)) ... (-(k+d)) / d! = (-1)^d (k+d)! / (k! d!).
So T(k+d, k) = c * binomial(-(k+1), d) with c = (-1)^d d! s(d), which does not depend on k.
-/

namespace OMA.A117436Proof

open OMA.S_oeis_a117436 PowerSeries

lemma T_diag (k d : ℕ) :
    T (k + d) k = ((k + d).factorial : ℚ) / (k.factorial : ℚ) * coeff d sec2 := by
  unfold T
  rw [LinearMap.map_smul, add_comm k d, coeff_X_pow_mul, smul_eq_mul]
  ring

lemma prod_neg (k d : ℕ) :
    (∏ i ∈ Finset.range d, (-((k : ℚ) + 1) - i)) * (k.factorial : ℚ) =
      (-1) ^ d * ((k + d).factorial : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, show k + (d + 1) = (k + d) + 1 by ring,
      Nat.factorial_succ]
    push_cast
    ring

end OMA.A117436Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a117436.main := by
  intro d
  refine ⟨(-1) ^ d * (d.factorial : ℚ) * PowerSeries.coeff d OMA.S_oeis_a117436.sec2, ?_⟩
  intro k
  rw [OMA.A117436Proof.T_diag, OMA.S_oeis_a117436.gbinom]
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  have hd : (d.factorial : ℚ) ≠ 0 := by positivity
  have hp := OMA.A117436Proof.prod_neg k d
  have hprod : (∏ i ∈ Finset.range d, (-((k : ℚ) + 1) - i)) =
      (-1) ^ d * ((k + d).factorial : ℚ) / (k.factorial : ℚ) := by
    rw [← hp]; field_simp
  rw [hprod]
  have h2 : (-1 : ℚ) ^ d * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
  set s := PowerSeries.coeff d OMA.S_oeis_a117436.sec2
  have e : (-1) ^ d * (d.factorial : ℚ) * s * ((-1) ^ d * ((k + d).factorial : ℚ) /
      (k.factorial : ℚ) / (d.factorial : ℚ)) =
      ((-1) ^ d * (-1) ^ d) * (((k + d).factorial : ℚ) / (k.factorial : ℚ) * s) *
        ((d.factorial : ℚ) / (d.factorial : ℚ)) := by ring
  rw [e, h2, div_self hd]
  ring
