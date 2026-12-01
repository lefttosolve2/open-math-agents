import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R1

/-!
Check a single gcd for the factorial and left factorial at 50000. The
binary splitting of products and partial sums follows @circular-reference-101.
Blocks start with sixteen factors and the last block is truncated at the bound.
-/

namespace OMA.KurepaFiniteBalanced

open Finset Nat Kurepa

private def segment (a n : ℕ) : ℕ × ℕ :=
  (∏ i ∈ range n, (a + i + 1), ∑ j ∈ range n, ∏ i ∈ range j, (a + i + 1))

private def join (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * y.1, x.2 + x.1 * y.2)

private theorem join_spec (a n m : ℕ) :
    join (segment a n) (segment (a + n) m) = segment a (n + m) := by
  unfold join segment
  exact Prod.ext (by simp [prod_range_add, Nat.add_assoc])
    (by simp [sum_range_add, prod_range_add, mul_sum, Nat.add_assoc])

private def sixteen (a : ℕ) : ℕ × ℕ :=
  ((a + 1) * (a + 2) * (a + 3) * (a + 4) *
      (a + 5) * (a + 6) * (a + 7) * (a + 8) *
      (a + 9) * (a + 10) * (a + 11) * (a + 12) *
      (a + 13) * (a + 14) * (a + 15) * (a + 16),
    1 + (a + 1) * (1 + (a + 2) * (1 + (a + 3) * (
      1 + (a + 4) * (1 + (a + 5) * (1 + (a + 6) * (
      1 + (a + 7) * (1 + (a + 8) * (1 + (a + 9) * (
      1 + (a + 10) * (1 + (a + 11) * (1 + (a + 12) * (
      1 + (a + 13) * (1 + (a + 14) * (1 + (a + 15) * (1))))))))))))))))

set_option maxHeartbeats 1000000 in
private theorem sixteen_spec (a : ℕ) : sixteen a = segment a 16 := by
  apply Prod.ext <;> norm_num [sixteen, segment, sum_range_succ, prod_range_succ] <;> ring

private def block : ℕ → ℕ → ℕ × ℕ
  | 0, a => sixteen a
  | d + 1, a => join (block d a) (block d (a + 16 * 2 ^ d))

private theorem block_spec (d a : ℕ) : block d a = segment a (16 * 2 ^ d) := by
  induction d generalizing a with
  | zero => exact sixteen_spec a
  | succ d ih =>
    rw [block, ih, ih, join_spec, pow_succ]
    congr 1
    omega

private def partialBlock : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, n => if n = 0 then (1, 0) else sixteen a
  | d + 1, a, n =>
    if n ≤ 2 ^ d then partialBlock d a n
    else join (block d a) (partialBlock d (a + 16 * 2 ^ d) (n - 2 ^ d))

private theorem partialBlock_spec (d a n : ℕ) (h : n ≤ 2 ^ d) :
    partialBlock d a n = segment a (16 * n) := by
  induction d generalizing a n with
  | zero =>
    simp at h
    interval_cases n <;> simp [partialBlock, segment, sixteen_spec]
  | succ d ih =>
    rw [pow_succ] at h
    by_cases lo : n ≤ 2 ^ d
    · simpa [partialBlock, lo] using ih a n lo
    · rw [partialBlock, if_neg lo, block_spec, ih _ _ (by omega), join_spec]
      congr 1
      omega

private def certificate : ℕ × ℕ := partialBlock 12 0 3125

private theorem certificate_spec : certificate = segment 0 50000 :=
  partialBlock_spec 12 0 3125 (by decide)

private theorem segment_factorial (n : ℕ) : (segment 0 n).1 = n.factorial := by
  simpa [segment] using prod_range_add_one_eq_factorial n

private theorem segment_left_factorial (n : ℕ) : (segment 0 n).2 = left_factorial n := by
  dsimp only [segment]
  unfold left_factorial
  refine sum_congr rfl fun j _ => ?_
  simpa only [Nat.zero_add] using prod_range_add_one_eq_factorial j

private theorem certificate_factorial : certificate.1 = (50000 : ℕ).factorial :=
  (congrArg Prod.fst certificate_spec).trans (segment_factorial 50000)

private theorem certificate_left_factorial : certificate.2 = left_factorial 50000 :=
  (congrArg Prod.snd certificate_spec).trans (segment_left_factorial 50000)

set_option maxRecDepth 100000 in
private theorem checked : Nat.gcd certificate.1 certificate.2 = 2 := by
  decide +kernel

private theorem trunc_mod (n k : ℕ) (h : 0 < n) :
    left_factorial (n + k) % n = left_factorial n % n := by
  unfold left_factorial
  rw [sum_range_add, Nat.add_mod]
  have dv : n ∣ ∑ i ∈ range k, (n + i)! :=
    Finset.dvd_sum fun i _ => Nat.dvd_factorial h (by omega)
  simp [Nat.mod_eq_zero_of_dvd dv]

theorem finite_check : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R1.H1 := by
  intro n hn hb zero
  have df : n ∣ certificate.1 := by
    rw [certificate_factorial]
    exact Nat.dvd_factorial (by omega) hb
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb
  have ds : n ∣ certificate.2 := by
    rw [certificate_left_factorial, hk]
    exact Nat.dvd_of_mod_eq_zero ((trunc_mod n k (by omega)).trans zero)
  have dv := Nat.dvd_gcd df ds
  rw [checked] at dv
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) dv)

end OMA.KurepaFiniteBalanced

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R1.H1 :=
  OMA.KurepaFiniteBalanced.finite_check
