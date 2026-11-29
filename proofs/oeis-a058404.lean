import OMAStatements.S_oeis_a058404
import Mathlib

/-!
# Proof of A058404: a(k,0) = A057084(k)

Writing lp(k), lq(k) for the coefficients of x^k in p(k,x) and q(k,x), both polynomials have
degree at most k, and composing with x+1 or multiplying by x+c preserves the top coefficient.
The recursion therefore gives lp(k+1) = 6 lp(k) + lq(k) and lq(k+1) = 4 lp(k) + 2 lq(k).
By induction lp(k) = A057084(k) and lq(k) = A057084(k+1) - 6 A057084(k), using
A057084(k+2) = 8 A057084(k+1) - 8 A057084(k).
-/

namespace OMA.A058404Proof
open Polynomial OMA.S_oeis_a058404

theorem natDegree_comp_shift_le {p : ℤ[X]} {k : ℕ} (h : p.natDegree ≤ k) (c : ℤ) :
    (p.comp (X + C c)).natDegree ≤ k := by
  calc (p.comp (X + C c)).natDegree ≤ p.natDegree * (X + C c).natDegree := natDegree_comp_le
    _ = p.natDegree := by rw [natDegree_X_add_C, mul_one]
    _ ≤ k := h

theorem coeff_comp_shift_top {p : ℤ[X]} {k : ℕ} (h : p.natDegree ≤ k) (c : ℤ) :
    (p.comp (X + C c)).coeff k = p.coeff k := by
  rcases h.lt_or_eq with hlt | heq
  · rw [coeff_eq_zero_of_natDegree_lt hlt,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_comp_shift_le le_rfl c) hlt)]
  · subst heq
    have hd : (p.comp (X + C c)).natDegree = p.natDegree := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]
    have h1 := leadingCoeff_comp (p := p) (q := X + C c) (by rw [natDegree_X_add_C]; norm_num)
    rw [leadingCoeff_X_add_C, one_pow, mul_one] at h1
    unfold leadingCoeff at h1
    rw [hd] at h1
    exact h1

theorem natDegree_shift_mul_le {r : ℤ[X]} {k : ℕ} (h : r.natDegree ≤ k) (c : ℤ) :
    ((X + C c) * r).natDegree ≤ k + 1 := by
  calc ((X + C c) * r).natDegree ≤ (X + C c).natDegree + r.natDegree := natDegree_mul_le
    _ ≤ k + 1 := by rw [natDegree_X_add_C]; omega

theorem coeff_shift_mul_top {r : ℤ[X]} {k : ℕ} (h : r.natDegree ≤ k) (c : ℤ) :
    ((X + C c) * r).coeff (k + 1) = r.coeff k := by
  rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k + 1), mul_zero, add_zero]

theorem key (k : ℕ) :
    (pq k).1.natDegree ≤ k ∧ (pq k).2.natDegree ≤ k ∧
      (pq k).1.coeff k = A057084 k ∧ (pq k).2.coeff k = A057084 (k + 1) - 6 * A057084 k := by
  induction k with
  | zero => simp [pq, A057084]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have c1 := natDegree_comp_shift_le h1 1
    have c2 := natDegree_comp_shift_le h2 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pq]
      refine natDegree_add_le_of_degree_le ?_ ?_
      · refine natDegree_add_le_of_degree_le ?_ ?_
        · exact (natDegree_C_mul_le _ _).trans (natDegree_shift_mul_le c1 _)
        · exact (natDegree_C_mul_le _ _).trans (natDegree_shift_mul_le h1 _)
      · exact natDegree_shift_mul_le c2 _
    · simp only [pq]
      refine natDegree_add_le_of_degree_le ?_ ?_
      · exact (natDegree_C_mul_le _ _).trans (natDegree_shift_mul_le c1 _)
      · exact (natDegree_C_mul_le _ _).trans (natDegree_shift_mul_le h2 _)
    · simp only [pq, coeff_add, coeff_C_mul]
      rw [coeff_shift_mul_top c1, coeff_shift_mul_top h1, coeff_shift_mul_top c2,
        coeff_comp_shift_top h1, coeff_comp_shift_top h2, h3, h4]
      ring
    · simp only [pq, coeff_add, coeff_C_mul]
      rw [coeff_shift_mul_top c1, coeff_shift_mul_top h2, coeff_comp_shift_top h1, h3, h4]
      show _ = 8 * A057084 (k + 1) - 8 * A057084 k - 6 * A057084 (k + 1)
      ring

end OMA.A058404Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a058404.main := by
  intro k
  simp only [OMA.S_oeis_a058404.T, Nat.sub_zero]
  exact (OMA.A058404Proof.key k).2.2.1
