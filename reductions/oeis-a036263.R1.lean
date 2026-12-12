import OMAStatements.S_oeis_a036263

/-!
Ordowski's conjecture on the total variation of prime gaps follows from the
relative endpoint estimate and a first-moment limit for minima of adjacent
gaps. The latter is split into a bounded truncation limit and tail control.
The truncation constant is the truncated mean of the minimum of two
independent mean-one exponential variables.
-/

open Filter Asymptotics
open scoped Topology

namespace OMA.R_oeis_a036263_R1

open OMA.S_oeis_a036263

/-- The adjacent-prime ratio tends to one, a consequence of the prime number theorem. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (prime (n + 1) : ℝ) / (prime n : ℝ)) atTop (𝓝 1)

/-- Bounded first moments of the normalized minima have the exponential limit. -/
def H2 : Prop :=
  let gap (i : ℕ) : ℝ := (prime (i + 1) : ℝ) - (prime i : ℝ)
  let normalizedMin (n i : ℕ) : ℝ :=
    (n : ℝ) * min (gap i) (gap (i + 1)) / (prime n : ℝ)
  ∀ B : ℝ, 0 ≤ B →
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, min B (normalizedMin n i)) / (n : ℝ))
      atTop (𝓝 ((1 - Real.exp (-2 * B)) / 2))

/-- The contribution above the truncation level is uniformly small in the tail. -/
def H3 : Prop :=
  let gap (i : ℕ) : ℝ := (prime (i + 1) : ℝ) - (prime i : ℝ)
  let normalizedMin (n i : ℕ) : ℝ :=
    (n : ℝ) * min (gap i) (gap (i + 1)) / (prime n : ℝ)
  ∀ ε : ℝ, 0 < ε → ∀ B₀ : ℝ, ∃ B ≥ B₀,
    ∀ᶠ n : ℕ in atTop,
      ((∑ i ∈ Finset.Icc 1 n, normalizedMin n i) -
        (∑ i ∈ Finset.Icc 1 n, min B (normalizedMin n i))) / (n : ℝ) ≤ ε

section

private theorem prime_ge (n : ℕ) : (n : ℝ) ≤ (prime n : ℝ) := by
  have h : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hbase : ∀ k : ℕ, k + 2 ≤ Nat.nth Nat.Prime k := by
    intro k
    induction k with
    | zero => simp [Nat.nth_prime_zero_eq_two]
    | succ k ih =>
      have hk : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) := h (Nat.lt_succ_self k)
      omega
  have hn := hbase (n - 1)
  have hle : n ≤ Nat.nth Nat.Prime (n - 1) := by omega
  unfold prime
  exact_mod_cast hle

private theorem prime_pos (n : ℕ) : 0 < (prime n : ℝ) := by
  have hpos := (Nat.prime_nth_prime (n - 1)).pos
  unfold prime
  exact_mod_cast hpos

private theorem mean_limit (h₂ : H2) (h₃ : H3) :
    let gap (i : ℕ) : ℝ := (prime (i + 1) : ℝ) - (prime i : ℝ)
    let normalizedMin (n i : ℕ) : ℝ :=
      (n : ℝ) * min (gap i) (gap (i + 1)) / (prime n : ℝ)
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, normalizedMin n i) / (n : ℝ))
      atTop (𝓝 (1 / 2)) := by
  intro gap normalizedMin
  let mean (n : ℕ) : ℝ := (∑ i ∈ Finset.Icc 1 n, normalizedMin n i) / (n : ℝ)
  let trunc (B : ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.Icc 1 n, min B (normalizedMin n i)) / (n : ℝ)
  change Tendsto mean atTop (𝓝 (1 / 2))
  change ∀ B : ℝ, 0 ≤ B → Tendsto (trunc B) atTop (𝓝 ((1 - Real.exp (-2 * B)) / 2)) at h₂
  have hneg : Tendsto (fun B : ℝ => -2 * B) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (-b / 2)] with B hB
    linarith
  have hdecay := Real.tendsto_exp_atBot.comp hneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := (Metric.tendsto_nhds.1 hdecay) (ε / 3) (by positivity)
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 hsmall
  obtain ⟨B, hB, htail⟩ := h₃ (ε / 3) (by positivity) (max 0 B₀)
  have hBnonneg : 0 ≤ B := (le_max_left 0 B₀).trans hB
  have hB₀B : B₀ ≤ B := (le_max_right 0 B₀).trans hB
  have hExp : Real.exp (-2 * B) < ε / 3 := by
    simpa [Function.comp_def, Real.dist_eq, abs_of_pos (Real.exp_pos _)] using hB₀ B hB₀B
  have htrunc := (Metric.tendsto_nhds.1 (h₂ B hBnonneg)) (ε / 3) (by positivity)
  filter_upwards [htail, htrunc] with n htailn htruncn
  change ((∑ i ∈ Finset.Icc 1 n, normalizedMin n i) -
    (∑ i ∈ Finset.Icc 1 n, min B (normalizedMin n i))) / (n : ℝ) ≤ ε / 3 at htailn
  rw [sub_div] at htailn
  change mean n - trunc B n ≤ ε / 3 at htailn
  have hnonneg : trunc B n ≤ mean n :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => min_le_right B (normalizedMin n i)) (Nat.cast_nonneg n)
  have hexp_pos := Real.exp_pos (-2 * B)
  rw [Real.dist_eq, abs_lt] at htruncn ⊢
  constructor <;> linarith [htruncn.1, htruncn.2]

private theorem sum_gap_shift (p : ℕ → ℝ) (k n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (p (i + k + 1) - p (i + k))) = p (n + 1 + k) - p (1 + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    rw [show n + 1 + k + 1 = n + 1 + 1 + k by omega]
    ring

private theorem span_identity (n : ℕ) (hn : 0 < n) :
    let p (i : ℕ) : ℝ := (prime i : ℝ)
    let gap (i : ℕ) : ℝ := p (i + 1) - p i
    let mean : ℝ := (∑ i ∈ Finset.Icc 1 n, (n : ℝ) * min (gap i) (gap (i + 1)) / p n) / (n : ℝ)
    (∑ i ∈ Finset.Icc 1 n, |(a i : ℝ)|) / p n =
      p (n + 1) / p n + p (n + 2) / p n - (p 1 + p 2) / p n - 2 * mean := by
  intro p gap mean
  have hsum : (∑ i ∈ Finset.Icc 1 n, |(a i : ℝ)|) =
      (∑ i ∈ Finset.Icc 1 n, gap i) + (∑ i ∈ Finset.Icc 1 n, gap (i + 1)) -
        2 * ∑ i ∈ Finset.Icc 1 n, min (gap i) (gap (i + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : (a i : ℝ) = gap (i + 1) - gap i := by
      dsimp [a, gap, p]
      push_cast
      ring
    rw [he]
    rcases le_total (gap i) (gap (i + 1)) with h | h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have hp : p n ≠ 0 := (prime_pos n).ne'
  have hmean : mean = (∑ i ∈ Finset.Icc 1 n, min (gap i) (gap (i + 1))) / p n := by
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp only [mean]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    field_simp [hnr, hp]
  have hs0 : (∑ i ∈ Finset.Icc 1 n, gap i) = p (n + 1) - p 1 := by
    simpa [gap] using sum_gap_shift p 0 n
  have hs1 : (∑ i ∈ Finset.Icc 1 n, gap (i + 1)) = p (n + 2) - p 2 := sum_gap_shift p 1 n
  rw [hsum, hs0, hs1, hmean]
  field_simp [hp]
  ring

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a036263.main := by
  intro h₁ h₂ h₃
  apply isEquivalent_of_tendsto_one
  let p (i : ℕ) : ℝ := (prime i : ℝ)
  change Tendsto (fun n : ℕ => p (n + 1) / p n) atTop (𝓝 1) at h₁
  have hnext : Tendsto (fun n : ℕ => p (n + 2) / p n) atTop (𝓝 1) := by
    have hshift := h₁.comp (tendsto_add_atTop_nat 1)
    have hm := hshift.mul h₁
    rw [mul_one] at hm
    refine hm.congr' (Eventually.of_forall fun n => ?_)
    change p (n + 2) / p (n + 1) * (p (n + 1) / p n) = _
    have hp : ∀ i, p i ≠ 0 := fun i => (prime_pos i).ne'
    field_simp [hp]
  have hpTop : Tendsto p atTop atTop := tendsto_atTop_mono prime_ge tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n => (p 1 + p 2) / p n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hpTop).const_mul (p 1 + p 2)
  have h := ((h₁.add hnext).sub hconst).sub ((mean_limit h₂ h₃).const_mul 2)
  have h1 : (1 : ℝ) + 1 - 0 - 2 * (1 / 2) = 1 := by norm_num
  rw [h1] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (span_identity n (by omega)).symm

end OMA.R_oeis_a036263_R1
