import OMAStatements.S_mo_427521
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by
  intro f hf N A
  set m : ℕ → ℝ := fun j => ∫ x in Icc (0:ℝ) 1, f x * x ^ j with hm
  have hint : ∀ j : ℕ, IntegrableOn (fun x => f x * x ^ j) (Icc (0:ℝ) 1) := fun j =>
    hf.mul_continuousOn (continuous_pow j).continuousOn isCompact_Icc
  have hentry : ∀ (k : ℝ) (n : ℕ), ∫ x in Icc (0:ℝ) 1, f x * (x + k) ^ n
      = ∑ i ∈ Finset.range (n+1), k ^ i * ((n.choose i : ℝ) * m (n - i)) := by
    intro k n
    have h1 : ∀ x : ℝ, f x * (x + k) ^ n
        = ∑ i ∈ Finset.range (n+1), (k ^ i * (n.choose i : ℝ)) * (f x * x ^ (n - i)) := by
      intro x
      rw [add_comm x k, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [h1]
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul]
      ring
    · intro i _
      exact (hint (n - i)).const_mul _
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.vandermonde (fun k : Fin N => (k.val : ℝ))
  let U : Matrix (Fin N) (Fin N) ℝ := fun i n =>
    if i.val ≤ n.val then (n.val.choose i.val : ℝ) * m (n.val - i.val) else 0
  have hA : A = V * U := by
    ext k n
    rw [Matrix.mul_apply]
    show (∫ x in Icc (0:ℝ) 1, f x * (x + (k.val : ℝ)) ^ n.val) = _
    rw [hentry]
    have hfin := Fin.sum_univ_eq_sum_range (fun i => ((k.val : ℝ))^i *
      (if i ≤ n.val then (n.val.choose i : ℝ) * m (n.val - i) else 0)) N
    have h2 : ∑ j : Fin N, V k j * U j n = ∑ i ∈ Finset.range N, ((k.val : ℝ))^i *
        (if i ≤ n.val then (n.val.choose i : ℝ) * m (n.val - i) else 0) := by
      rw [← hfin]
      rfl
    rw [h2]
    have hsub : Finset.range (n.val + 1) ⊆ Finset.range N := by
      intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (by simp only [Finset.mem_range] at hi; omega)]
    · intro i _ hi
      rw [if_neg (by simp only [Finset.mem_range] at hi; omega), mul_zero]
  have hU : U.det = (∫ x in Icc (0:ℝ) 1, f x) ^ N := by
    have htri : U.BlockTriangular id := by
      intro i j hij
      show (if i.val ≤ j.val then ((j.val.choose i.val : ℕ) : ℝ) * m (j.val - i.val) else 0) = 0
      rw [if_neg]
      simp only [id] at hij
      exact not_le.mpr hij
    rw [Matrix.det_of_isUpperTriangular htri]
    have hd : ∀ i : Fin N, U i i = ∫ x in Icc (0:ℝ) 1, f x := by
      intro i
      show (if i.val ≤ i.val then ((i.val.choose i.val : ℕ) : ℝ) * m (i.val - i.val) else 0) = _
      rw [if_pos le_rfl, Nat.choose_self, Nat.sub_self]
      simp [hm]
    simp [hd]
  rw [hA, Matrix.det_mul, hU, Matrix.det_vandermonde, mul_comm]
