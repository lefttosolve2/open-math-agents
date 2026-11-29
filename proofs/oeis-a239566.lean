import OMAStatements.S_oeis_a239566

open scoped BigOperators
open Finset

private lemma positive_root_unique {n : ℕ} (hn : 2 ≤ n) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hX : x ^ n = ∑ i ∈ range n, x ^ i)
    (hY : y ^ n = ∑ i ∈ range n, y ^ i) : x = y := by
  have impossible (a b : ℝ) (ha : 0 < a) (hab : a < b)
      (hA : a ^ n = ∑ i ∈ range n, a ^ i)
      (hB : b ^ n = ∑ i ∈ range n, b ^ i) : False := by
    have hb := ha.trans hab
    have h : (∑ i ∈ range n, b ^ i) * a ^ n <
        (∑ i ∈ range n, a ^ i) * b ^ n := by
      rw [sum_mul, sum_mul]
      apply sum_lt_sum_of_nonempty (⟨0, mem_range.mpr (by omega)⟩)
      intro i hi
      have hi' := mem_range.mp hi
      have hp : a ^ (n - i) < b ^ (n - i) :=
        pow_lt_pow_left₀ hab ha.le (by omega)
      calc
        b ^ i * a ^ n = (b ^ i * a ^ i) * a ^ (n - i) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi'.le]
        _ < (b ^ i * a ^ i) * b ^ (n - i) :=
          mul_lt_mul_of_pos_left hp (by positivity)
        _ = a ^ i * b ^ n := by
          rw [mul_comm (b ^ i), mul_assoc, ← pow_add, Nat.add_sub_of_le hi'.le]
    rw [← hA, ← hB, mul_comm (b ^ n)] at h
    exact (lt_irrefl _ h)
  exact le_antisymm (le_of_not_gt fun h => impossible y x hy h hY hX)
    (le_of_not_gt fun h => impossible x y hx h hX hY)

theorem OMA.solution : type_of% @OMA.S_oeis_a239566.main := by
  intro n hn z hz hne
  by_contra! hr
  have hz' := sub_eq_zero.mp hz
  have hprod : z ^ n * (2 - z) = 1 := by
    have h := geom_sum_mul z n
    rw [← hz'] at h
    linear_combination -h
  let r : ℝ := ‖z‖
  have hr' : 1 ≤ r := hr
  have hrn : 0 < r ^ n := pow_pos (by linarith) _
  have hnorm : r ^ n * ‖(2 : ℂ) - z‖ = 1 := by
    simpa [norm_mul, norm_pow, r] using congrArg (fun w : ℂ => ‖w‖) hprod
  have htriangle : 2 - r ≤ ‖(2 : ℂ) - z‖ := by
    simpa [r] using norm_sub_norm_le (2 : ℂ) z
  have hgeom := geom_sum_mul r n
  have hupper : r ^ n ≤ ∑ i ∈ range n, r ^ i := by
    change ‖z‖ ^ n ≤ _
    rw [← norm_pow, hz']
    simpa [norm_pow, r] using norm_sum_le (range n) (fun i => z ^ i)
  have hbound : r ^ n * (2 - r) ≤ 1 := by
    rw [← hnorm]
    exact mul_le_mul_of_nonneg_left htriangle hrn.le
  have hreverse : 1 ≤ r ^ n * (2 - r) := by
    have h := mul_nonneg (sub_nonneg.mpr hupper) (sub_nonneg.mpr hr')
    linarith only [h, hgeom]
  have heq := le_antisymm hbound hreverse
  have hdist : ‖(2 : ℂ) - z‖ = 2 - r :=
    mul_left_cancel₀ hrn.ne' (hnorm.trans heq.symm)
  -- Equality in the reverse triangle bound places z on the positive real axis.
  have ht : r ^ 2 = z.re * z.re + z.im * z.im := by
    change ‖z‖ ^ 2 = _
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : z.re = r := by
    have hs := congrArg (fun t : ℝ => t ^ 2) hdist
    rw [Complex.sq_norm, Complex.normSq_apply] at hs
    norm_num [Complex.sub_re, Complex.sub_im] at hs
    linarith only [hs, ht]
  have him : z.im = 0 := by
    rw [hre] at ht
    have hsq : z.im * z.im = 0 := by linarith only [ht]
    exact (mul_eq_zero.mp hsq).elim id id
  have hzr : z = (r : ℂ) := Complex.ext (by simpa using hre) (by simpa using him)
  have hroot : r ^ n = ∑ i ∈ range n, r ^ i := by
    rw [hzr] at hz'
    exact_mod_cast hz'
  have hset : {x : ℝ | 0 < x ∧ x ^ n = ∑ i ∈ range n, x ^ i} = {r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hX⟩
      exact positive_root_unique hn hx (by linarith) hX hroot
    · rintro rfl
      exact ⟨by linarith, hroot⟩
  apply hne
  simpa [OMA.S_oeis_a239566.nbonacci, hset, csSup_singleton] using hzr
