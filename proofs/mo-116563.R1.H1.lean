import OMAReductions.R_mo_116563_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SingleRowMinors116563

open OMA.S_mo_116563 Set Filter Topology

theorem unique_matrix {m : ℕ} {p : MinorIndex 1 m → ℤ}
    {A B : IntMatrix 1 m} (hA : HasMinors p A) (hB : HasMinors p B) : A = B := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  let e : MinorIndex 1 m := OrderEmbedding.ofStrictMono (fun _ => j) (by
    intro x y h
    exact False.elim (h.ne (Subsingleton.elim x y)))
  have h := (hA e).trans (hB e).symm
  have hd : (default : Fin 1) = 0 := Subsingleton.elim _ _
  have he : e 0 = j := rfl
  simpa only [Matrix.det_unique, Matrix.submatrix_apply, id_eq, hd, he] using h

/-- With one row and realizable minor data, the counting function is a step function. -/
theorem exact_count {m : ℕ} {p : MinorIndex 1 m → ℤ} {A : IntMatrix 1 m}
    (hA : HasMinors p A) (r : ℝ) :
    count p r = if Real.sqrt (∑ i, ∑ j, (A i j : ℝ) ^ 2) ≤ r then 1 else 0 := by
  unfold count
  split_ifs with h
  · have hs : {B : IntMatrix 1 m | HasMinors p B ∧
        Real.sqrt (∑ i, ∑ j, (B i j : ℝ) ^ 2) ≤ r} = {A} := by
      ext B
      constructor
      · exact fun hB => mem_singleton_iff.mpr (unique_matrix hB.1 hA)
      · intro hB
        obtain rfl := mem_singleton_iff.mp hB
        exact ⟨hA, h⟩
    rw [hs, ncard_singleton]
  · have hs : {B : IntMatrix 1 m | HasMinors p B ∧
        Real.sqrt (∑ i, ∑ j, (B i j : ℝ) ^ 2) ≤ r} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain rfl := unique_matrix hB.1 hA
      exact h hB.2
    rw [hs, ncard_empty]

theorem sublattice_count_one (g : ℕ) : sublatticeCount 1 g = 1 := by
  let d : Fin 1 → Fin (g + 1) := fun _ => ⟨g, Nat.lt_succ_self _⟩
  have h : (Finset.univ : Finset (Fin 1 → Fin (g + 1))).filter
      (fun x => (∏ i, (x i).val) = g) = {d} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_one,
      Finset.mem_singleton]
    constructor
    · intro hx
      funext i
      rw [Subsingleton.elim i 0]
      exact Fin.ext hx
    · intro hx
      rw [hx]
  rw [sublatticeCount, h, Finset.sum_singleton, Fin.prod_univ_one, Fin.val_zero, pow_zero]

theorem constant_one {m : ℕ} (p : MinorIndex 1 m → ℤ) : leadingConstant p = 1 := by
  simp only [leadingConstant, Nat.sub_self, Nat.mul_zero, pow_zero, sublattice_count_one,
    Nat.cast_one, one_pow, Nat.cast_zero, zero_div, zero_add, Real.Gamma_one, one_mul, mul_one]
  rw [show Finset.Icc 2 1 = ∅ by decide, Finset.prod_empty, mul_one,
    Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, div_self (Real.rpow_pos_of_pos Real.pi_pos _).ne']

end SingleRowMinors116563

open OMA.S_mo_116563 SingleRowMinors116563 Filter Topology

theorem OMA.solution : OMA.R_mo_116563_R1.H1 := by
  intro m p ⟨A, hA⟩
  rw [constant_one]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Real.sqrt (∑ i, ∑ j, (A i j : ℝ) ^ 2))] with r hr
  rw [exact_count hA r, if_pos hr, Nat.cast_one]
