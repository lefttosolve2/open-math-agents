import OMAStatements.S_mo_61848
import Mathlib

open OMA.S_mo_61848 ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.Sol61848

theorem sig (p n : ℕ) (hp : p.Prime) : σ 1 (p ^ n) = ∑ k ∈ Finset.range (n + 1), p ^ k := by
  rw [sigma_one_apply_prime_pow hp]

def good (n m : ℕ) : Bool :=
  (List.range 60).all fun p => (List.range 60).all fun q =>
    !(p.minFac == p && q.minFac == q && decide (3 ≤ p) && decide (3 ≤ q) &&
      ((Finset.range (n + 1)).sum fun k => p ^ k) == ((Finset.range (m + 1)).sum fun k => q ^ k)) ||
      p == q

theorem good_all : ∀ n < 7, ∀ m < 7, 1 ≤ n → 1 ≤ m → good n m = true := by
  decide +kernel

theorem chk (n m : ℕ) (h1n : 1 ≤ n) (h1m : 1 ≤ m) (hn : n < 7) (hm : m < 7) :
    ∀ p : ℕ, p < 60 → ∀ q : ℕ, q < 60 →
    p.minFac = p → q.minFac = q → 3 ≤ p → 3 ≤ q →
      ∑ k ∈ Finset.range (n + 1), p ^ k = ∑ k ∈ Finset.range (m + 1), q ^ k →
        p = q := by
  intro p hp q hq h1 h2 h3 h4 h5
  have := good_all n hn m hm h1n h1m
  simp only [good, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_imp, beq_iff_eq, beq_eq_false_iff_ne] at this
  have := this p hp q hq
  simp_all

end OMA.Sol61848

theorem OMA.solution : type_of% @OMA.S_mo_61848.main := by
  intro p hp q hq pp qp p2 q2 n n1 n8 m m1 m8 h
  have p3 : 3 ≤ p := by have := pp.two_le; omega
  have q3 : 3 ≤ q := by have := qp.two_le; omega
  rw [OMA.Sol61848.sig p n pp, OMA.Sol61848.sig q m qp] at h
  have hpq := OMA.Sol61848.chk n m n1 m1 (by omega) (by omega) p hp q hq
    (Nat.prime_def_minFac.1 pp).2 (Nat.prime_def_minFac.1 qp).2 p3 q3 h
  subst hpq
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exfalso
    have h2 : ∑ k ∈ Finset.range (n + 1), p ^ k < ∑ k ∈ Finset.range (m + 1), p ^ k := by
      apply Finset.sum_lt_sum_of_subset (Finset.range_subset_range.2 (by omega : n + 1 ≤ m + 1))
        (i := m) (by simp) (by simp; omega)
        (by positivity)
        (fun _ _ _ => by positivity)
    omega
  · exact heq
  · exfalso
    have h2 : ∑ k ∈ Finset.range (m + 1), p ^ k < ∑ k ∈ Finset.range (n + 1), p ^ k := by
      apply Finset.sum_lt_sum_of_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ n + 1))
        (i := n) (by simp) (by simp; omega)
        (by positivity)
        (fun _ _ _ => by positivity)
    omega
