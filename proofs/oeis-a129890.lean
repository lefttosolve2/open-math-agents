import OMAStatements.S_oeis_a129890

-- Credit: @agchua
open Finset Filter Topology OMA.S_oeis_a129890

private noncomputable def P (m k : ℕ) : ℝ := ∏ j ∈ range m, ((k : ℝ) + 2 * j)

private lemma last_factor (m k : ℕ) :
    P (m + 1) k = P m k * (k + 2 * (m : ℝ)) := prod_range_succ _ _

private lemma first_factor (m k : ℕ) : P (m + 1) k = P m (k + 2) * k := by
  simp only [P, prod_range_succ', Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    Nat.cast_ofNat, mul_zero, add_zero]
  congr 1
  apply prod_congr rfl
  intros
  ring

private lemma lower (m k : ℕ) : (k : ℝ) ^ m ≤ P m k := by
  simpa [P] using Finset.prod_le_prod (s := range m) (f := fun _ => (k : ℝ))
    (g := fun j : ℕ => (k : ℝ) + 2 * j) (by intros; positivity) (by intros; simp)

-- Removing the first and last factors gives the difference of the two reciprocals.
private lemma step (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    1 / P (m + 1) k = (1 / P m k - 1 / P m (k + 2)) / (2 * m) := by
  have pos (i t : ℕ) (ht : 0 < t) : 0 < P i t := lt_of_lt_of_le (by positivity) (lower i t)
  have e : 1 / P m k = (k + 2 * (m : ℝ)) / P (m + 1) k := by
    rw [div_eq_div_iff (pos _ _ hk).ne' (pos _ _ hk).ne', last_factor]
    ring
  have e' : 1 / P m (k + 2) = k / P (m + 1) k := by
    rw [div_eq_div_iff (pos _ _ (by omega)).ne' (pos _ _ hk).ne', first_factor]
    ring
  rw [e, e', div_sub_div_same]
  field_simp
  ring

private lemma double_factorial_product (n r : ℕ) (hr : r = 1 ∨ r = 2) :
    P (n + 1) r = ((2 * n + r).doubleFactorial : ℝ) := by
  induction n with
  | zero => rcases hr with rfl | rfl <;> norm_num [P, Nat.doubleFactorial]
  | succ n ih =>
    rw [last_factor, ih, show 2 * (n + 1) + r = (2 * n + r) + 2 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a129890.main := by
  intro n
  let f (k : ℕ) := 1 / P (n + 1) (k + 1)
  let H (k : ℕ) := (-1 : ℝ) ^ k * (f k - f (k + 1))
  let u (k : ℕ) := (-1 : ℝ) ^ (k + 2) / P (n + 2) (k + 1)
  let c := 2 * ((n + 1 : ℕ) : ℝ)
  -- These differences telescope after the alternating signs are paired.
  have term (k : ℕ) : u k = (H k - H (k + 1)) / c := by
    dsimp only [u, H, f, c]
    rw [div_eq_mul_one_div, step (n + 1) (k + 1) (by omega) (by omega)]
    ring
  have hs : Summable u := by
    apply Summable.of_norm_bounded ((summable_nat_add_iff
      (f := fun k : ℕ => 1 / (k : ℝ) ^ (n + 2)) 1).2 (Real.summable_one_div_nat_pow.2 (by omega)))
    intro k
    have h := lower (n + 2) (k + 1)
    have hp : 0 < ((k + 1 : ℕ) : ℝ) ^ (n + 2) := by positivity
    simpa [u, norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos (hp.trans_le h)]
      using one_div_le_one_div_of_le hp h
  have hf : Tendsto f atTop (𝓝 0) := by
    apply squeeze_zero _ _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro k
      have hp : 0 ≤ P (n + 1) (k + 1) := le_trans (by positivity) (lower _ _)
      dsimp [f]
      positivity
    · intro k
      have h := lower (n + 1) (k + 1)
      rw [Nat.cast_add_one] at h
      exact one_div_le_one_div_of_le (by positivity)
        ((le_self_pow₀ (by simp : 1 ≤ (k : ℝ) + 1) (by omega)).trans h)
  have hH : Tendsto H atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [H, norm_mul, norm_pow] using
      (hf.sub (hf.comp (tendsto_add_atTop_nat 1))).norm
  have hu : ∑' k, u k = H 0 / c := by
    apply HasSum.tsum_eq
    apply hs.hasSum_iff_tendsto_nat.2
    simp_rw [term, ← sum_div, sum_range_sub']
    simpa using ((tendsto_const_nhds (x := H 0)).sub hH).div_const c
  change _ = _ * _ * ∑' k, u k
  rw [hu]
  simp only [H, f, pow_zero, one_mul, Nat.zero_add, double_factorial_product n 1 (Or.inl rfl),
    double_factorial_product n 2 (Or.inr rfl)]
  rw [show 2 * n + 2 = 2 * n + 1+1 by rfl, Nat.factorial_eq_mul_doubleFactorial]
  unfold a c
  push_cast
  field_simp
