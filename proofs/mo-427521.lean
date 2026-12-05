import OMAStatements.S_mo_427521
open MeasureTheory Set
open OMA.S_mo_427521
namespace OMAAux_S_mo_427521

theorem main_aux : ∀ (f : ℝ → ℝ), IntegrableOn f (Icc (0 : ℝ) 1) → ∀ N : ℕ,
    let A : Matrix (Fin N) (Fin N) ℝ :=
      fun k n => ∫ x in Icc (0 : ℝ) 1, f x * (x + (k.val : ℝ)) ^ n.val
    A.det = (∫ x in Icc (0 : ℝ) 1, f x) ^ N *
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((j.val : ℝ) - (i.val : ℝ))  := by
  intro f hf N A
  set μ : ℕ → ℝ := fun m => ∫ x in Set.Icc (0 : ℝ) 1, f x * x ^ m with hμ
  have hint : ∀ m : ℕ, IntegrableOn (fun x => f x * x ^ m) (Set.Icc (0 : ℝ) 1) := fun m =>
    hf.mul_continuousOn (continuous_pow m).continuousOn isCompact_Icc
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.vandermonde fun k => (k.val : ℝ)
  let U : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j n =>
    if j.val ≤ n.val then (Nat.choose n.val j.val : ℝ) * μ (n.val - j.val) else 0
  have e : A = V * U := by
    refine Matrix.ext fun k n => ?_
    rw [Matrix.mul_apply]
    simp only [A, V, U, Matrix.vandermonde_apply, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => (k.val : ℝ) ^ j *
      (if j ≤ n.val then (Nat.choose n.val j : ℝ) * μ (n.val - j) else 0))]
    have sub : Finset.range (n.val + 1) ⊆ Finset.range N := Finset.range_mono n.isLt
    rw [← Finset.sum_subset sub (fun j _ hj => by
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), mul_zero])]
    have ex : ∀ x : ℝ, f x * (x + (k.val : ℝ)) ^ n.val =
        ∑ j ∈ Finset.range (n.val + 1), ((k.val : ℝ) ^ j * (Nat.choose n.val j : ℝ)) * (f x * x ^ (n.val - j)) := by
      intro x
      rw [add_comm x, add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [ex]
    rw [integral_finsetSum _ (fun j _ => (hint _).const_mul _)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [integral_const_mul, if_pos (by omega)]
    simp only [hμ]
    ring
  have dU : U.det = (∫ x in Set.Icc (0 : ℝ) 1, f x) ^ N := by
    have up : U.BlockTriangular id := by
      intro i j h
      have h' : j.val < i.val := h
      simp only [U, Matrix.of_apply, if_neg (not_le.mpr h')]
    rw [Matrix.det_of_upperTriangular up]
    have diag : ∀ i : Fin N, U i i = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
      intro i
      simp [U, hμ]
    rw [Finset.prod_congr rfl (fun i _ => diag i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, Matrix.det_mul, dU, Matrix.det_vandermonde, mul_comm]
end OMAAux_S_mo_427521

theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by exact @OMAAux_S_mo_427521.main_aux
