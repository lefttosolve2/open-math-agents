import OMAStatements.S_mse_1038955
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1038955.main := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ n, u n = (2 : ℝ) ^ (2 ^ n) := ⟨_, fun n => rfl⟩
  have hu2 : ∀ n, 2 ≤ u n := by
    intro n
    rw [hu]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ n) := by
        first
        | exact pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
        | exact pow_le_pow_right₀ (by norm_num) (Nat.two_pow_pos n)
        | exact pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have husq : ∀ n, u (n + 1) = u n ^ 2 := by
    intro n
    rw [hu, hu, show 2 ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ n, g n = (2 : ℝ) ^ n / (u n - 1) := ⟨_, fun n => rfl⟩
  have hterm : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) / (1 + 2 ^ (2 ^ (n + 1))) = g (n + 1) - g (n + 1 + 1) := by
    intro n
    rw [← hu (n + 1), hg, hg, husq (n + 1)]
    have a1 : u (n + 1) - 1 ≠ 0 := ne_of_gt (by linarith [hu2 (n + 1)])
    have a2 : 1 + u (n + 1) ≠ 0 := ne_of_gt (by linarith [hu2 (n + 1)])
    have a3 : u (n + 1) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith [hu2 (n + 1)])
    first
    | (field_simp; ring)
    | field_simp
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, (2 : ℝ) ^ (i + 1) / (1 + 2 ^ (2 ^ (i + 1))) = g 1 - g (N + 1) := by
    intro N
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    exact Finset.sum_range_sub' (fun i => g (i + 1)) N
  have hg1 : g 1 = 2 / 3 := by
    rw [hg, hu]
    norm_num
  have hgnn : ∀ n, 0 ≤ g n := by
    intro n
    rw [hg]
    have := hu2 n
    exact div_nonneg (by positivity) (by linarith)
  have hstep : ∀ n, g (n + 1) ≤ (2 / 3) * g n := by
    intro n
    rw [hg, hg, husq]
    have h2 := hu2 n
    have b1 : 0 < u n - 1 := by linarith
    have b2 : 0 < u n ^ 2 - 1 := by nlinarith
    rw [div_le_iff₀ b2]
    have e : (2 : ℝ) ^ n / (u n - 1) * (u n ^ 2 - 1) = 2 ^ n * (u n + 1) := by
      first
      | (field_simp; ring)
      | field_simp
    have hp : (0 : ℝ) ≤ 2 ^ n := by positivity
    have e' : (2 : ℝ) / 3 * (2 ^ n / (u n - 1)) * (u n ^ 2 - 1) = 2 / 3 * (2 ^ n * (u n + 1)) := by
      rw [mul_assoc, e]
    rw [e', pow_succ]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr h2)]
  have hbound : ∀ n, g n ≤ (2 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [hg, hu]
      norm_num
    | succ k ih =>
      calc g (k + 1) ≤ (2 / 3) * g k := hstep k
        _ ≤ (2 / 3) * (2 / 3 : ℝ) ^ k := by linarith
        _ = (2 / 3 : ℝ) ^ (k + 1) := by ring
  have hgt : Filter.Tendsto (fun N : ℕ => g (N + 1)) Filter.atTop (nhds 0) := by
    have hp : Filter.Tendsto (fun N : ℕ => (2 / 3 : ℝ) ^ (N + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)
    exact squeeze_zero (fun N => hgnn (N + 1)) (fun N => hbound (N + 1)) hp
  have hnn : ∀ i : ℕ, 0 ≤ (2 : ℝ) ^ (i + 1) / (1 + 2 ^ (2 ^ (i + 1))) := fun i => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn (2 / 3)]
  have h3 : Filter.Tendsto (fun N : ℕ => g 1 - g (N + 1)) Filter.atTop (nhds (g 1 - 0)) :=
    tendsto_const_nhds.sub hgt
  rw [sub_zero] at h3
  rw [hg1] at hsum h3
  exact h3.congr (fun N => (hsum N).symm)
