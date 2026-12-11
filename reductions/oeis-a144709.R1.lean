import OMAStatements.S_oeis_a144709

-- Reduction oeis-a144709.R1 of A144709: Integers m > 1 such that there is not a pair of primes (m^2+m-k, m^2+m+k), 1 <= k < m, between successive squares m^2 and (m+1)^2.
-- Credit: @para1lel
-- Center the normalized pair counts at their empirical mean and bound the zero set.

namespace OMA.R_oeis_a144709_R1

open Filter Topology
open OMA.S_oeis_a144709 (HasSymmetricPrimePair count)

/-- The average normalized prime-pair count stays bounded away from zero. -/
def H1 : Prop :=
  let R (m : ℕ) : ℝ :=
    let P := (Finset.Ico 1 m).filter fun k => (m * m + m - k).Prime ∧ (m * m + m + k).Prime
    let S := ((m * (m + 1)).primeFactors.erase 2).prod fun p : ℕ =>
      ((p : ℝ) - 1) / ((p : ℝ) - 2)
    (P.card : ℝ) * (Real.log m) ^ 2 / ((m : ℝ) * S)
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c ≤ (∑ m ∈ Finset.Icc 2 x, R m) / x

/-- The normalized counts concentrate around their empirical mean in squared average. -/
def H2 : Prop :=
  let R (m : ℕ) : ℝ :=
    let P := (Finset.Ico 1 m).filter fun k => (m * m + m - k).Prime ∧ (m * m + m + k).Prime
    let S := ((m * (m + 1)).primeFactors.erase 2).prod fun p : ℕ =>
      ((p : ℝ) - 1) / ((p : ℝ) - 2)
    (P.card : ℝ) * (Real.log m) ^ 2 / ((m : ℝ) * S)
  Tendsto (fun x : ℕ =>
    let μ := (∑ m ∈ Finset.Icc 2 x, R m) / x
    (∑ m ∈ Finset.Icc 2 x, (R m - μ) ^ 2) / x) atTop (𝓝 0)

theorem empty_pair_filter {m : ℕ} (hm : ¬ HasSymmetricPrimePair m) :
    ((Finset.Ico 1 m).filter fun k => (m * m + m - k).Prime ∧ (m * m + m + k).Prime).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_filter.mp hk
  exact hm ⟨k, (Finset.mem_Ico.mp hk₁).1, (Finset.mem_Ico.mp hk₁).2, hk₂.1, hk₂.2⟩

theorem bad_card_mul_sq_le {p : ℕ → Prop} [DecidablePred p] {F : Finset ℕ} {R : ℕ → ℝ}
    (μ : ℝ) (hz : ∀ m ∈ F, p m → R m = 0) :
    ((F.filter p).card : ℝ) * μ ^ 2 ≤ ∑ m ∈ F, (R m - μ) ^ 2 := by
  rw [Finset.natCast_card_filter, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  by_cases h : p m
  · simp [h, hz m hm h]
  · simp [h, sq_nonneg]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144709.main := by
  classical
  intro hmean hvar ε hε
  let R (m : ℕ) : ℝ :=
    let P := (Finset.Ico 1 m).filter fun k => (m * m + m - k).Prime ∧ (m * m + m + k).Prime
    let S := ((m * (m + 1)).primeFactors.erase 2).prod fun p : ℕ =>
      ((p : ℝ) - 1) / ((p : ℝ) - 2)
    (P.card : ℝ) * (Real.log m) ^ 2 / ((m : ℝ) * S)
  let μ (x : ℕ) := (∑ m ∈ Finset.Icc 2 x, R m) / x
  let V (x : ℕ) := (∑ m ∈ Finset.Icc 2 x, (R m - μ x) ^ 2) / x
  obtain ⟨c, hc, hμ⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c ≤ μ x := hmean
  have hV : Tendsto V atTop (𝓝 0) := hvar
  have hent : ∀ᶠ x : ℕ in atTop, V x < ε * c ^ 2 :=
    hV.eventually_lt_const (by positivity)
  apply eventually_atTop.1
  filter_upwards [hμ, hent, eventually_ge_atTop (1 : ℕ)] with x hμx hVx hx
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hz (m : ℕ) (hm : ¬ HasSymmetricPrimePair m) : R m = 0 := by
    dsimp only [R]
    rw [empty_pair_filter hm, Nat.cast_zero, zero_mul, zero_div]
  have hcount : (count x : ℝ) * μ x ^ 2 ≤ ∑ m ∈ Finset.Icc 2 x, (R m - μ x) ^ 2 :=
    bad_card_mul_sq_le (p := fun m => ¬ HasSymmetricPrimePair m) (μ x) (fun m _ hm => hz m hm)
  have hvar' : (∑ m ∈ Finset.Icc 2 x, (R m - μ x) ^ 2) < ε * c ^ 2 * x :=
    (div_lt_iff₀ hx').1 hVx
  have hs : c ^ 2 ≤ μ x ^ 2 := pow_le_pow_left₀ hc.le hμx 2
  have h := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (count x))).trans_lt (hcount.trans_lt hvar')
  apply lt_of_mul_lt_mul_right (a := c ^ 2) _ (sq_nonneg c)
  simpa only [mul_right_comm ε (x : ℝ) (c ^ 2)] using h

end OMA.R_oeis_a144709_R1
