import OMAStatements.S_arxiv_2007_15160
import Mathlib

/-!
For a > 0 and σ ≥ 0 the counted set is the Finset Ioo 0 ⌈σ / a⌉₊, so the count is ⌈σ / a⌉₊ - 1 and
differs from σ / a by at most 1. Each scale is positive (the corner sines have angles in (0, π)), and
σ / a is the main term of the statement. Hence the difference is bounded by 1 + q / 2 + r / 2 for σ ≥ 0.
-/

open OMA.S_arxiv_2007_15160 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r _ _ _ M hM
  have hpi := Real.pi_pos
  have key : ∀ a : ℝ, 0 < a → ∀ σ : ℝ, 0 ≤ σ → |countFamily a σ - σ / a| ≤ 1 := by
    intro a ha σ hσ
    have hs : 0 ≤ σ / a := div_nonneg hσ ha.le
    have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} = ↑(Finset.Ioo 0 ⌈σ / a⌉₊) := by
      ext n
      show (0 < n ∧ (n : ℝ) * a < σ) ↔ n ∈ (↑(Finset.Ioo 0 ⌈σ / a⌉₊) : Set ℕ)
      rw [Finset.coe_Ioo, Set.mem_Ioo, Nat.lt_ceil, lt_div_iff₀ ha]
    unfold countFamily
    rw [hset, Set.ncard_coe_finset, Nat.card_Ioo]
    have h1 := Nat.le_ceil (σ / a)
    have h2 := Nat.ceil_lt_add_one hs
    rcases Nat.eq_zero_or_pos ⌈σ / a⌉₊ with h0 | h0
    · have e : ((⌈σ / a⌉₊ - 0 - 1 : ℕ) : ℝ) = 0 := by rw [h0]; norm_num
      rw [h0, Nat.cast_zero] at h1
      rw [e, abs_le]
      constructor <;> linarith
    · have e : ((⌈σ / a⌉₊ - 0 - 1 : ℕ) : ℝ) = (⌈σ / a⌉₊ : ℝ) - 1 := by
        rw [Nat.sub_zero, Nat.cast_sub h0, Nat.cast_one]
      rw [e, abs_le]
      constructor <;> linarith
  have hsin : ∀ k m : ℕ, m < k / 2 → 0 < cornerSine k m := by
    intro k m hm
    have hk2 : 2 * m + 1 < k := by omega
    have hlt : (2 * (m : ℝ) + 1) < k := by exact_mod_cast hk2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    unfold cornerSine
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
  refine Asymptotics.isBigO_iff.mpr ⟨1 + ((q / 2 : ℕ) : ℝ) + ((r / 2 : ℕ) : ℝ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with σ hσ
  rw [norm_one, mul_one, Real.norm_eq_abs]
  have t0 : |countFamily (Real.pi / M) σ - M * σ / Real.pi| ≤ 1 := by
    have := key (Real.pi / M) (by positivity) σ hσ
    rwa [div_div_eq_mul_div, mul_comm σ M] at this
  have tm : ∀ s : ℝ, 0 < s → |countFamily (Real.pi * s / M) σ - M * σ / (Real.pi * s)| ≤ 1 := by
    intro s hs
    have := key (Real.pi * s / M) (by positivity) σ hσ
    rwa [div_div_eq_mul_div, mul_comm σ M] at this
  have hB : ∀ k : ℕ, |∑ m ∈ Finset.range (k / 2), countFamily (Real.pi * cornerSine k m / M) σ -
      ∑ m ∈ Finset.range (k / 2), M * σ / (Real.pi * cornerSine k m)| ≤ ((k / 2 : ℕ) : ℝ) := by
    intro k
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun m hm => tm _ (hsin k m (Finset.mem_range.mp hm))).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hA : |(((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - M * σ / Real.pi)| ≤ 1 := by
    rw [abs_mul, Nat.abs_cast]
    have hc : (q * r) % 2 ≤ 1 := by omega
    exact mul_le_one₀ (by exact_mod_cast hc) (abs_nonneg _) t0
  have fact : ∀ (c u v w x y z A B : ℝ), |c * (u - v)| ≤ 1 → |w - x| ≤ A → |y - z| ≤ B →
      |c * u + w + y - (c * v + x + z)| ≤ 1 + A + B := by
    intro c u v w x y z A B h1 h2 h3
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  unfold edgeCount
  exact fact _ _ _ _ _ _ _ _ _ hA (hB q) (hB r)
