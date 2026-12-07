import OMAStatements.S_oeis_a227512

namespace A227512P
open OMA.S_oeis_a227512 PowerSeries

lemma bnd (y : ℝ) (hy : 1 ≤ y) :
    12 * y ^ 3 - 9 * y / 5 - 1 / 10 < 1 / (Real.log ((2 * y + 1) / (2 * y - 1)) - 1 / y) ∧
      1 / (Real.log ((2 * y + 1) / (2 * y - 1)) - 1 / y) < 12 * y ^ 3 - 9 * y / 5 := by
  have hy0 : 0 < y := by linarith
  have h1 : 0 < 2 * y - 1 := by linarith
  have ha : 0 < y - 1 / 2 := by linarith
  have hs := Real.hasSum_log_one_add_inv ha
  rw [show 1 + (y - 1 / 2)⁻¹ = (2 * y + 1) / (2 * y - 1) by
    rw [show (y - 1 / 2)⁻¹ = 2 / (2 * y - 1) by rw [inv_eq_iff_eq_inv, inv_div]; ring,
      eq_div_iff h1.ne', add_mul, div_mul_cancel₀ _ h1.ne']; ring,
    show 2 * (y - 1 / 2) + 1 = 2 * y by ring] at hs
  set z := 1 / (2 * y) with hz
  have hz0 : 0 < z := by unfold z; positivity
  have hz1 : z < 1 := by rw [hz, div_lt_one (by positivity)]; linarith
  rw [show 1 / y = 2 * z by rw [hz]; field_simp]
  set L := Real.log ((2 * y + 1) / (2 * y - 1))
  set P := 2 / 3 * z ^ 3 + 2 / 5 * z ^ 5 + 2 / 7 * z ^ 7
  have hS : ∑ i ∈ Finset.range 4, (2 : ℝ) * (1 / (2 * (i : ℝ) + 1)) * z ^ (2 * i + 1) =
      2 * z + P := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, P]
    push_cast
    ring
  have hl := sum_le_hasSum (Finset.range 4) (fun i _ => by positivity) hs
  have hc (k : ℕ) : (1 : ℝ) / (2 * ((k + 4 : ℕ) : ℝ) + 1) ≤ 1 / 9 := by
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  have hp (k : ℕ) : (2 : ℝ) * (1 / (2 * ((k + 4 : ℕ) : ℝ) + 1)) * z ^ (2 * (k + 4) + 1) ≤
      2 / 9 * z ^ 9 * (z ^ 2) ^ k := by
    rw [show z ^ (2 * (k + 4) + 1) = z ^ 9 * (z ^ 2) ^ k by ring]
    nlinarith [mul_le_mul_of_nonneg_left (hc k) (by positivity : 0 ≤ z ^ 9 * (z ^ 2) ^ k)]
  have hu := hasSum_le hp ((hasSum_nat_add_iff' 4).mpr hs)
    ((hasSum_geometric_of_lt_one (sq_nonneg z) (by nlinarith : z ^ 2 < 1)).mul_left (2 / 9 * z ^ 9))
  rw [hS] at hl hu
  have hl' : P ≤ L - 2 * z := by linarith
  have hD : 0 < L - 2 * z := lt_of_lt_of_le (by dsimp [P]; positivity) hl'
  have hu' : L - 2 * z ≤ P + 2 / 9 * z ^ 9 * (1 - z ^ 2)⁻¹ := by linarith
  set X := 12 * y ^ 3 - 9 * y / 5
  have hcube : y ≤ y ^ 3 := by
    nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy), sq_nonneg (y - 1), hy]
  have hX : 0 ≤ X - 1 / 10 := by dsimp [X]; linarith
  rw [lt_div_iff₀ hD, div_lt_iff₀ hD]
  constructor
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu' hX)
    obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ y = x + 1 := ⟨y - 1, by linarith, by ring⟩
    rw [← sub_pos]
    dsimp [X, P, z]
    field_simp (disch := first | positivity | nlinarith only [hx, sq_nonneg x])
    ring_nf
    positivity
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hl' (by linarith : 0 ≤ X))
    obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ y = x + 1 := ⟨y - 1, by linarith, by ring⟩
    rw [← sub_pos]
    dsimp [X, P, z]
    field_simp
    ring_nf
    positivity

def q (n : ℕ) : ℤ := ((9 * n / 5 : ℕ) : ℤ)

lemma hq (n : ℕ) : ⌊(9 * n / 5 : ℚ)⌋ = q n := by
  have := Rat.floor_natCast_div_natCast (9 * n) 5
  unfold q
  exact_mod_cast this

lemma cf' (n : ℕ) (hn : 1 ≤ n) : a n = 12 * (n : ℤ) ^ 3 - q n - 1 := by
  have hb := bnd (n : ℝ) (by exact_mod_cast hn)
  unfold a q
  rw [Int.floor_eq_iff]
  have hm := Nat.div_add_mod (9 * n) 5
  have hr : 9 * n % 5 ≤ 4 := by omega
  have hmR : (5 : ℝ) * ((9 * n / 5 : ℕ) : ℝ) + ((9 * n % 5 : ℕ) : ℝ) = 9 * (n : ℝ) := by
    exact_mod_cast hm
  have hrR : ((9 * n % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ ((9 * n % 5 : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize 9 * n / 5 = M at hmR ⊢
  generalize 9 * n % 5 = R at hmR hrR hr0
  push_cast
  constructor <;> linarith [hb.1, hb.2]

lemma cf (n : ℕ) (hn : 1 ≤ n) : a n = 12 * n ^ 3 - ⌊(9 * n / 5 : ℚ)⌋ - 1 := by
  rw [cf' n hn, hq]

lemma rec (n : ℕ) (hn : 9 ≤ n) : a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 5)
    - 3 * a (n - 6) + 3 * a (n - 7) - a (n - 8) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  simp only [Nat.reduceSubDiff]
  simp (disch := omega) only [cf']
  push_cast
  have shift (j : ℕ) : q (j + 5) = q j + 9 := by unfold q; omega
  linear_combination -shift (k + 4) + 3 * shift (k + 3) - 3 * shift (k + 2) + shift (k + 1)

lemma gf : PowerSeries.mk (fun k => a (k + 1)) * ((-1 + X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : ℤ⟦X⟧) =
    10 + 62 * X + 72 * X ^ 2 + 72 * X ^ 3 + 72 * X ^ 4 + 63 * X ^ 5 + 8 * X ^ 6 + X ^ 7 := by
  let F := PowerSeries.mk (fun k => a (k + 1))
  change F * _ = _
  rw [show F * ((-1 + X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
    F - 3 • (F * X ^ 1) + 3 • (F * X ^ 2) - F * X ^ 3 - F * X ^ 5 +
      3 • (F * X ^ 6) - 3 • (F * X ^ 7) + F * X ^ 8 by simp only [nsmul_eq_mul]; ring]
  rw [show (10 + 62 * X + 72 * X ^ 2 + 72 * X ^ 3 + 72 * X ^ 4 + 63 * X ^ 5 + 8 * X ^ 6 + X ^ 7 : ℤ⟦X⟧) =
      C (10 : ℤ) + C (62 : ℤ) * X ^ 1 + C (72 : ℤ) * X ^ 2 + C (72 : ℤ) * X ^ 3 + C (72 : ℤ) * X ^ 4 + C (63 : ℤ) * X ^ 5 + C (8 : ℤ) * X ^ 6 + X ^ 7 by simp only [map_ofNat, pow_one]]
  ext n
  simp only [map_sub, map_add, map_nsmul, coeff_mul_X_pow', F, coeff_mk]
  simp only [coeff_C, coeff_X_pow]
  by_cases hn : 8 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h := rec (m + 9) (by omega)
    simp only [Nat.reduceSubDiff] at h
    simp (disch := omega) [Nat.reduceSubDiff]
    linear_combination h
  · interval_cases n <;> norm_num [coeff_C_mul_X_pow, coeff_C, coeff_X_pow, cf', q]

end A227512P

theorem OMA.solution : type_of% @OMA.S_oeis_a227512.main :=
  ⟨A227512P.cf, A227512P.rec, A227512P.gf⟩
