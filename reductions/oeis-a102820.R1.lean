import OMAStatements.S_oeis_a102820

-- Reduction oeis-a102820.R1 of A102820: Number of primes between 2*prime(n) and 2*prime(n+1), where prime(n) is the n-th prime.
-- Credit: @para1lel
-- A local frequency recurrence determines the shape. A first-moment bound
-- prevents mass from escaping and determines the normalization.

namespace OMA.R_oeis_a102820_R1

open Filter Topology
open OMA.S_oeis_a102820 (a)

/-- Adjacent frequencies asymptotically differ by the geometric factor `2/3`. -/
def H1 : Prop :=
  let p (k N : ℕ) : ℝ := (((Finset.range N).filter fun n => a n = k).card : ℝ) / N
  ∀ k : ℕ, Tendsto (fun N : ℕ => p (k + 1) N - (2 / 3) * p k N) atTop (𝓝 0)

/-- The empirical mean count of primes in the doubled intervals stays bounded. -/
def H2 : Prop := ∃ M : ℝ, ∀ᶠ N : ℕ in atTop,
  (∑ n ∈ Finset.range N, (a n : ℝ)) / N ≤ M

theorem histogram_partition (g : ℕ → ℕ) (K : ℕ) {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ Finset.range K, (((Finset.range N).filter fun n => g n = k).card : ℝ) / N) +
      (((Finset.range N).filter fun n => K ≤ g n).card : ℝ) / N = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hhead := Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) (Finset.range K) g
  simp only [Finset.mem_range] at hhead
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun n => g n < K)
  simp only [not_lt, Finset.card_range] at hpart
  have hcounts : (∑ k ∈ Finset.range K, (((Finset.range N).filter fun n => g n = k).card : ℝ)) +
      (((Finset.range N).filter fun n => K ≤ g n).card : ℝ) = N := by
    exact_mod_cast (hhead ▸ hpart)
  rw [← Finset.sum_div, ← add_div, hcounts, div_self hN']

theorem histogram_tail_bound (g : ℕ → ℕ) (K : ℕ) {N : ℕ} (hN : 0 < N) :
    (K : ℝ) * ((((Finset.range N).filter fun n => K ≤ g n).card : ℝ) / N) ≤
      (∑ n ∈ Finset.range N, (g n : ℝ)) / N := by
  let S := (Finset.range N).filter fun n => K ≤ g n
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hN']
  change (K : ℝ) * S.card ≤ ∑ n ∈ Finset.range N, (g n : ℝ)
  calc
    (K : ℝ) * S.card = ∑ _ ∈ S, (K : ℝ) := by simp [mul_comm]
    _ ≤ ∑ n ∈ S, (g n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact_mod_cast (Finset.mem_filter.1 hn).2
    _ ≤ ∑ n ∈ Finset.range N, (g n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _

theorem geometric_sum_two_thirds (K : ℕ) :
    (∑ k ∈ Finset.range K, (2 / 3 : ℝ) ^ k) = 3 * (1 - (2 / 3 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a102820.main := by
  intro hstep
  rintro ⟨M, hM⟩
  let p (k N : ℕ) : ℝ := (((Finset.range N).filter fun n => a n = k).card : ℝ) / N
  let r : ℝ := 2 / 3
  have hstep' (k : ℕ) : Tendsto (fun N : ℕ => p (k + 1) N - r * p k N) atTop (𝓝 0) := hstep k
  have hgeom (k : ℕ) : Tendsto (fun N : ℕ => p k N - r ^ k * p 0 N) atTop (𝓝 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := (hstep' k).add (ih.const_mul r)
      simp only [mul_zero, add_zero] at h
      apply h.congr
      intro N
      rw [pow_succ]
      ring
  have hfinite (K : ℕ) : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range K, p k N) - (3 * (1 - r ^ K)) * p 0 N) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (s := Finset.range K) (fun k _ => hgeom k)
    simp only [Finset.sum_const_zero] at h
    apply h.congr
    intro N
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, show
      (∑ k ∈ Finset.range K, r ^ k) = 3 * (1 - r ^ K) from geometric_sum_two_thirds K]
  have hpzero : Tendsto (p 0) atTop (𝓝 (1 / 3)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hpow : Tendsto (fun K : ℕ => r ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [r]; norm_num) (by dsimp [r]; norm_num)
    have hsmall₁ := Metric.tendsto_nhds.1 hpow (ε / 4) (by positivity)
    have hsmall₂ := Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat M)
      (ε / 4) (by positivity)
    obtain ⟨K, ⟨hkpow, hkdiv⟩, hK⟩ := ((hsmall₁.and hsmall₂).and
      (eventually_ge_atTop (1 : ℕ))).exists
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    simp only [Real.dist_eq, sub_zero, abs_lt] at hkpow hkdiv
    filter_upwards [hM, Metric.tendsto_nhds.1 (hfinite K) (ε / 4) (by positivity),
      eventually_ge_atTop (1 : ℕ)] with N hmean herr hN
    let T := (((Finset.range N).filter fun n => K ≤ a n).card : ℝ) / N
    have hpart : (∑ k ∈ Finset.range K, p k N) + T = 1 := histogram_partition a K hN
    have hT₀ : 0 ≤ T := by dsimp [T]; positivity
    have hT₁ : T ≤ M / K := (le_div_iff₀ hK').2 (by
      rw [mul_comm]; exact (histogram_tail_bound a K hN).trans hmean)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hp₀ : 0 ≤ p 0 N := by dsimp [p]; positivity
    have hp₁ : p 0 N ≤ 1 := (div_le_iff₀ hN').2 (by
      rw [one_mul]
      have hcard := Finset.card_filter_le (Finset.range N) (fun n => a n = 0)
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard)
    have hr₀ : 0 ≤ r ^ K := by dsimp [r]; positivity
    have hrp₀ : 0 ≤ r ^ K * p 0 N := mul_nonneg hr₀ hp₀
    have hrp₁ : r ^ K * p 0 N ≤ r ^ K := mul_le_of_le_one_right hr₀ hp₁
    simp only [Real.dist_eq, sub_zero, abs_lt] at herr
    change |p 0 N - 1 / 3| < ε
    rw [abs_lt]
    constructor <;> nlinarith only [hpart, herr.1, herr.2, hT₀, hT₁, hkpow.2, hkdiv.2, hrp₀, hrp₁, hε]
  intro k
  have h := (hgeom k).add (hpzero.const_mul (r ^ k))
  simp only [zero_add] at h
  have hlim : r ^ k * (1 / 3) = (2 : ℝ) ^ k / (3 : ℝ) ^ (k + 1) := by
    dsimp [r]
    rw [div_pow, pow_succ]
    ring
  rw [hlim] at h
  apply h.congr
  intro N
  exact sub_add_cancel _ _

end OMA.R_oeis_a102820_R1
