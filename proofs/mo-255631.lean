import OMAStatements.S_mo_255631
import Mathlib

namespace MO255631Aux



theorem key (a : ℕ → ℝ) (ha : ∀ k, 1 ≤ k → a (2 * k) = 0) :
    ∀ K : ℕ, ∑ m ∈ Finset.range (2 * K + 1), a m = a 0 + ∑ j ∈ Finset.range K, a (2 * j + 1) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have e : 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have : a (2 * K + 1 + 1) = 0 := by
      have := ha (K + 1) (by omega)
      rwa [show 2 * (K + 1) = 2 * K + 1 + 1 by ring] at this
    rw [this]; ring

theorem main_aux (f : Polynomial ℝ) (N : ℕ) (hN : f.natDegree < N) :
    -∑ m ∈ Finset.range N, (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ)
        * (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ))
    = f.eval 0 / 2 - ∑ j ∈ Finset.range N,
        ((_root_.bernoulli (2 * j + 2) : ℚ) : ℝ) / ((2 * j + 2).factorial : ℝ)
          * ((Polynomial.derivative)^[2 * j + 1] f).eval 0 := by
  set a : ℕ → ℝ := fun m => ((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ)
        * (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ) with ha
  have hz : ∀ m, f.natDegree < m → a m = 0 := by
    intro m hm
    simp [ha, Polynomial.iterate_derivative_eq_zero hm]
  have heven : ∀ k, 1 ≤ k → a (2 * k) = 0 := by
    intro k hk
    simp only [ha, Polynomial.bernoulli_eval_zero]
    have : _root_.bernoulli (2 * k + 1) = 0 :=
      _root_.bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)
    simp [this]
  -- extend both sums to range (2*N+1)
  have hL : ∑ m ∈ Finset.range N, a m = ∑ m ∈ Finset.range (2 * N + 1), a m := by
    apply Finset.sum_subset
    · intro x hx; simp at hx ⊢; omega
    · intro x _ hx; apply hz; simp at hx; omega
  have hK := key a heven N
  rw [show ∑ m ∈ Finset.range N, (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ)
        * (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ)) = ∑ m ∈ Finset.range N, a m from rfl,
    hL, hK]
  have h0 : a 0 = - (f.eval 0 / 2) := by
    simp only [ha, Polynomial.bernoulli_eval_zero]
    simp [_root_.bernoulli_one]
    ring
  rw [h0]
  have : ∑ j ∈ Finset.range N, a (2 * j + 1) =
      ∑ j ∈ Finset.range N, ((_root_.bernoulli (2 * j + 2) : ℚ) : ℝ) / ((2 * j + 2).factorial : ℝ)
          * ((Polynomial.derivative)^[2 * j + 1] f).eval 0 := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [ha, Polynomial.bernoulli_eval_zero]
    rw [show 2 * j + 1 + 1 = 2 * j + 2 from rfl]
    ring
  rw [this]
  ring

end MO255631Aux

open OMA.S_mo_255631 in
theorem OMA.solution : type_of% @OMA.S_mo_255631.main := by
  intro f N hN
  exact MO255631Aux.main_aux f N hN
