import OMAStatements.S_mse_1824603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1824603.main := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ n, g n = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) :=
    ⟨_, fun n => rfl⟩
  have hterm : ∀ n : ℕ, (Nat.factorial n : ℝ) / (Nat.factorial (n + 4) : ℝ) = (1 / 3) * (g n - g (n + 1)) := by
    intro n
    have hf' : Nat.factorial (n + 4) = (n + 4) * (n + 3) * (n + 2) * (n + 1) * Nat.factorial n := by
      first
      | (simp [Nat.factorial_succ]; ring)
      | simp [Nat.factorial_succ]
      | (rw [show n + 4 = (n + 3) + 1 from rfl, Nat.factorial_succ, show n + 3 = (n + 2) + 1 from rfl,
            Nat.factorial_succ, show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]; ring)
    have hf : (Nat.factorial (n + 4) : ℝ) = ((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [hf']
      push_cast
      ring
    have h0 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
    have hn5 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hn6 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    have hn7 : (n : ℝ) + 1 + 3 ≠ 0 := by positivity
    rw [hf, hg, hg]
    push_cast
    first
    | (field_simp; ring)
    | field_simp
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, (Nat.factorial i : ℝ) / (Nat.factorial (i + 4) : ℝ) = (1 / 3) * (g 0 - g N) := by
    intro N
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, Finset.sum_range_sub']
  have hg0 : g 0 = 1 / 6 := by
    rw [hg]
    norm_num
  have hgt : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hd : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      have h := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      nlinarith [mul_nonneg (mul_nonneg h h) h, mul_nonneg h h]
    have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hd
    exact h2.congr (fun n => (hg n).symm)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) (1 / 18)]
  have h3 : Filter.Tendsto (fun N : ℕ => (1 / 3 : ℝ) * (g 0 - g N)) Filter.atTop (nhds ((1 / 3) * (g 0 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hgt)
  have e : (1 / 3 : ℝ) * (g 0 - 0) = 1 / 18 := by
    rw [hg0]
    norm_num
  rw [e] at h3
  exact h3.congr (fun N => (hsum N).symm)
