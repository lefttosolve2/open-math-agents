import OMAStatements.S_mo_427521
import Mathlib

/-!
Expand (x + k)^n = ∑ m ≤ n, k^m * choose n m * x^(n-m) by the binomial theorem. Then A = V * T
where V is the Vandermonde matrix of 0, ..., N-1 and T l n = choose n l * ∫ f x * x^(n-l) for
l ≤ n and 0 otherwise. T is upper triangular with diagonal ∫ f, so det A = det V * (∫ f)^N.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by
  intro f hf N A
  have hint : ∀ m : ℕ, Integrable (fun x => f x * x ^ m) (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun m => hf.mul_continuousOn (continuous_pow m).continuousOn isCompact_Icc
  let T : Matrix (Fin N) (Fin N) ℝ := fun l n =>
    if l.val ≤ n.val then
      (n.val.choose l.val : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - l.val) else 0
  have hA : A = Matrix.vandermonde (fun k : Fin N => (k.val : ℝ)) * T := by
    ext k n
    have h1 : A k n = ∑ m ∈ Finset.range (n.val + 1), (k.val : ℝ) ^ m *
        ((n.val.choose m : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - m)) := by
      change ∫ x in Icc (0 : ℝ) 1, f x * (x + (k.val : ℝ)) ^ n.val = _
      have hx : ∀ x : ℝ, f x * (x + (k.val : ℝ)) ^ n.val =
          ∑ m ∈ Finset.range (n.val + 1),
            (k.val : ℝ) ^ m * ((n.val.choose m : ℝ) * (f x * x ^ (n.val - m))) := by
        intro x
        rw [add_comm, add_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hx]
      rw [integral_finsetSum _ fun m _ => ((hint _).const_mul _).const_mul _]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul, integral_const_mul]
    have h2 : (Matrix.vandermonde (fun k : Fin N => (k.val : ℝ)) * T) k n =
        ∑ l ∈ Finset.range N, (k.val : ℝ) ^ l * (if l ≤ n.val then
          (n.val.choose l : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - l) else 0) := by
      rw [Matrix.mul_apply]
      exact Fin.sum_univ_eq_sum_range (fun l => (k.val : ℝ) ^ l * (if l ≤ n.val then
          (n.val.choose l : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - l) else 0)) N
    rw [h1, h2, ← Finset.sum_subset (s₁ := Finset.range (n.val + 1))
      (Finset.range_subset_range.2 n.isLt)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
    · intro m _ hm
      rw [Finset.mem_range] at hm
      rw [if_neg (by omega), mul_zero]
  have hT : T.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    exact if_neg (by rw [Fin.lt_def] at hij; omega)
  have hdiag : ∀ i : Fin N, T i i = ∫ x in Icc (0 : ℝ) 1, f x := by
    intro i
    change (if i.val ≤ i.val then _ else 0) = _
    rw [if_pos le_rfl, Nat.choose_self, Nat.sub_self]
    simp
  rw [hA, Matrix.det_mul, Matrix.det_vandermonde, Matrix.det_of_isUpperTriangular hT,
    Finset.prod_congr rfl (fun i _ => hdiag i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact mul_comm _ _
