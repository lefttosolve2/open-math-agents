import OMAStatements.S_mo_124111
import Mathlib.Tactic

/-!
# Proof for MO 124111 (Chebyshev lower bound for monic polynomials on [-1, 1], degrees 1, 2, 3)

Evaluating a monic degree-`n` polynomial at the Chebyshev extreme points `cos (k π / n)`:
* `n = 1`: `p(1) - p(-1) = 2`;
* `n = 2`: `p(1) - 2 p(0) + p(-1) = 2`;
* `n = 3`: `p(1) - 2 p(1/2) + 2 p(-1/2) - p(-1) = 3/2`.
In each case, at least one Chebyshev node in `[-1, 1]` must satisfy `|p(x)| ≥ 2^(1 - n)`.
-/

/-- Proves `OMA.S_mo_124111.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hp hdeg
  have hp_eq : p = ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    simpa [hdeg] using p.as_sum_range_C_mul_X_pow
  have hlc : p.coeff n = 1 := by
    simpa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] using hp
  have heval : ∀ x : ℝ, p.eval x =
      ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i := by
    intro x
    conv_lhs => rw [hp_eq]
    simp [Polynomial.eval_finset_sum]
  rcases Finset.mem_insert.mp hn with rfl | hn2
  · by_contra h
    push_neg at h
    have h1 := abs_lt.mp (h 1 (by norm_num))
    have hm1 := abs_lt.mp (h (-1) (by norm_num))
    have e1 : p.eval 1 = p.coeff 0 + 1 := by
      rw [heval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hlc]
      norm_num
    have em1 : p.eval (-1) = p.coeff 0 - 1 := by
      rw [heval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hlc]
      ring
    linarith
  rcases Finset.mem_insert.mp hn2 with rfl | hn3
  · by_contra h
    push_neg at h
    have h1 := abs_lt.mp (h 1 (by norm_num))
    have h0 := abs_lt.mp (h 0 (by norm_num))
    have hm1 := abs_lt.mp (h (-1) (by norm_num))
    have e1 : p.eval 1 = p.coeff 0 + p.coeff 1 + 1 := by
      rw [heval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, hlc]
      ring
    have e0 : p.eval 0 = p.coeff 0 := by
      rw [heval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, hlc]
      ring
    have em1 : p.eval (-1) = p.coeff 0 - p.coeff 1 + 1 := by
      rw [heval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, hlc]
      ring
    linarith
  · have rfl3 : n = 3 := Finset.mem_singleton.mp hn3
    subst rfl3
    by_contra h
    push_neg at h
    have h1 := abs_lt.mp (h 1 (by norm_num))
    have hhalf := abs_lt.mp (h (1 / 2) (by norm_num))
    have hmhalf := abs_lt.mp (h (-1 / 2) (by norm_num))
    have hm1 := abs_lt.mp (h (-1) (by norm_num))
    have expand : ∀ x : ℝ,
        p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + x ^ 3 := by
      intro x
      rw [heval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, hlc]
      ring
    have e1 := expand 1
    have ehalf := expand (1 / 2)
    have emhalf := expand (-1 / 2)
    have em1 := expand (-1)
    norm_num at h1 hhalf hmhalf hm1 e1 ehalf emhalf em1
    linarith
