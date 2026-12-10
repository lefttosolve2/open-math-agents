import OMAStatements.S_mo_291946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  have hA1 : ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) = ∑ j ∈ Finset.range z, (2 * z).choose j :=
    Finset.sum_nbij' (fun k => z - k) (fun j => z - j)
      (by intro k hk; (try simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at *); (try dsimp only); omega)
      (by intro j hj; (try simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at *); (try dsimp only); omega)
      (by intro k hk; (try simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at *); (try dsimp only); omega)
      (by intro j hj; (try simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at *); (try dsimp only); omega)
      (by intro k hk; rfl)
  have hA2 : ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) =
      ∑ x ∈ Finset.range z, (2 * z).choose (z + (x + 1)) :=
    Finset.sum_nbij' (fun k => k - 1) (fun x => x + 1)
      (by intro k hk; (try simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at *); (try dsimp only); omega)
      (by intro j hj; (try simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at *); (try dsimp only); omega)
      (by intro k hk; (try simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at *); (try dsimp only); omega)
      (by intro j hj; (try simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_coe, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at *); (try dsimp only); omega)
      (by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [← Nat.choose_symm (show z - k ≤ 2 * z by omega)]
        congr 1
        omega)
  have htot : ∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j = 4 ^ z := by
    rw [Nat.sum_range_choose, pow_mul]
    norm_num
  have hsplit : ∑ j ∈ Finset.range (2 * z + 1), (2 * z).choose j =
      ∑ j ∈ Finset.range z, (2 * z).choose j + (2 * z).choose z +
        ∑ x ∈ Finset.range z, (2 * z).choose (z + (x + 1)) := by
    rw [show 2 * z + 1 = z + (z + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ']
    simp only [add_zero]
    ring
  have hnat : 2 * (∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k)) + (2 * z).choose z = 4 ^ z := by
    omega
  have hq : 2 * (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) + ((2 * z).choose z : ℚ) =
      4 ^ z := by
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  rw [eq_div_iff two_ne_zero]
  linarith
