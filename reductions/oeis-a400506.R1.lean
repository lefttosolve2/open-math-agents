import OMAStatements.S_oeis_a400506

namespace OMA.R_oeis_a400506_R1

open OMA.S_oeis_a400506 renaming primorial → primeProduct
open Filter Finset
open scoped Topology Classical

/-- Witnesses for both signs whose sum is below twice the corresponding prime. -/
def H1 : Prop :=
  ∀ n > 1, ∃ d e : ℕ,
    0 < d ∧ d ∣ primeProduct n ∧ (primeProduct n / d - d).Prime ∧
    0 < e ∧ e ∣ primeProduct n ∧ (primeProduct n / e + e).Prime ∧
    d + e < 2 * Nat.nth Nat.Prime (n - 1)

/-- At each fixed relative threshold, indices with no prime-difference witness below
that threshold have vanishing density when weighted by their primes. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun N : ℕ =>
      (∑ i ∈ (range N).filter (fun i => ¬ ∃ d : ℕ,
          0 < i ∧ 0 < d ∧ d ∣ primeProduct (i + 1) ∧ (primeProduct (i + 1) / d - d).Prime ∧
          (d : ℝ) ≤ δ * (Nat.nth Nat.Prime i : ℝ)), (Nat.nth Nat.Prime i : ℝ)) /
        (∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ))) atTop (𝓝 0)

private theorem primorial_one : primeProduct 1 = 2 := by
  simp [primeProduct]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400506.main := by
  classical
  intro witnesses density
  let minus (n : ℕ) : Set ℕ := {d | 0 < d ∧ d ∣ primeProduct n ∧ (primeProduct n / d - d).Prime}
  let plus (n : ℕ) : Set ℕ := {d | 0 < d ∧ d ∣ primeProduct n ∧ (primeProduct n / d + d).Prime}
  let a (n : ℕ) : ℕ := if n = 1 then 1 else sInf (minus n)
  let b (n : ℕ) : ℕ := sInf (plus n)
  have ha1 : a 1 = 1 := by simp [a]
  have hleast (n : ℕ) (hn : 1 < n) : IsLeast (minus n) (a n) := by
    obtain ⟨d, e, hdp, hdd, hdm, _, _, _, _⟩ := witnesses n hn
    have hd : d ∈ minus n := ⟨hdp, hdd, hdm⟩
    simp only [a, if_neg (by omega : n ≠ 1)]
    exact ⟨Nat.sInf_mem ⟨d, hd⟩, fun _ h => Nat.sInf_le h⟩
  have hplusbound (n : ℕ) (hn : 0 < n) :
      IsLeast (plus n) (b n) ∧ a n + b n < 2 * Nat.nth Nat.Prime (n - 1) := by
    by_cases h : n = 1
    · subst n
      have he : 1 ∈ plus 1 := by
        change 0 < 1 ∧ 1 ∣ primeProduct 1 ∧ (primeProduct 1 / 1 + 1).Prime
        rw [primorial_one]
        decide
      have hb : IsLeast (plus 1) (b 1) :=
        ⟨Nat.sInf_mem ⟨1, he⟩, fun _ h => Nat.sInf_le h⟩
      refine ⟨hb, ?_⟩
      have hle := hb.2 he
      simp only [ha1, Nat.reduceSub, Nat.nth_prime_zero_eq_two]
      omega
    · obtain ⟨d, e, hdp, hdd, hdm, hep, hed, hem, hde⟩ := witnesses n (by omega)
      have hd : d ∈ minus n := ⟨hdp, hdd, hdm⟩
      have he : e ∈ plus n := ⟨hep, hed, hem⟩
      have ha := (hleast n (by omega)).2 hd
      have hb : IsLeast (plus n) (b n) :=
        ⟨Nat.sInf_mem ⟨e, he⟩, fun _ h => Nat.sInf_le h⟩
      exact ⟨hb, (Nat.add_le_add ha (hb.2 he)).trans_lt hde⟩
  refine ⟨a, b, ha1, hleast, hplusbound, ?_⟩
  let p (i : ℕ) : ℝ := Nat.nth Nat.Prime i
  let bad (δ : ℝ) (i : ℕ) : Prop := ¬ ∃ d : ℕ,
    0 < i ∧ 0 < d ∧ d ∣ primeProduct (i + 1) ∧ (primeProduct (i + 1) / d - d).Prime ∧
    (d : ℝ) ≤ δ * p i
  let weight (N : ℕ) : ℝ := ∑ i ∈ range N, p i
  let badWeight (δ : ℝ) (N : ℕ) : ℝ := ∑ i ∈ (range N).filter (bad δ), p i
  have hp (i : ℕ) : 0 < p i := by
    change 0 < (Nat.nth Nat.Prime i : ℝ)
    exact_mod_cast (Nat.prime_nth_prime i).pos
  have haBound (i : ℕ) : (a (i + 1) : ℝ) ≤ 2 * p i := by
    have h := (hplusbound (i + 1) (Nat.succ_pos i)).2
    rw [Nat.add_sub_cancel] at h
    have hn : a (i + 1) ≤ 2 * Nat.nth Nat.Prime i := by omega
    change (a (i + 1) : ℝ) ≤ 2 * (Nat.nth Nat.Prime i : ℝ)
    exact_mod_cast hn
  change Tendsto (fun N : ℕ => (∑ i ∈ range N, (a (i + 1) : ℝ)) / weight N) atTop (𝓝 0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlim : Tendsto (fun N => badWeight δ N / weight N) atTop (𝓝 0) := density δ hδ
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity)
  refine ⟨max K 1, fun N hN => ?_⟩
  have hweight : 0 < weight N := by
    exact Finset.sum_pos' (fun i _ => (hp i).le)
      ⟨0, Finset.mem_range.mpr (by omega), hp 0⟩
  have hbad := hK N ((le_max_left _ _).trans hN)
  rw [Real.dist_eq, sub_zero] at hbad
  have hbad' := (le_abs_self _).trans_lt hbad
  have hsum : (∑ i ∈ range N, (a (i + 1) : ℝ)) ≤ δ * weight N + 2 * badWeight δ N := by
    change (∑ i ∈ range N, (a (i + 1) : ℝ)) ≤
      δ * (∑ i ∈ range N, p i) + 2 * (∑ i ∈ (range N).filter (bad δ), p i)
    rw [Finset.mul_sum, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change (a (i + 1) : ℝ) ≤ δ * p i + 2 * (if bad δ i then p i else 0)
    by_cases hi : bad δ i
    · simp only [if_pos hi]
      exact (haBound i).trans (le_add_of_nonneg_left (mul_nonneg hδ.le (hp i).le))
    · obtain ⟨d, hi_pos, hd_pos, hd_dvd, hd_prime, hd_small⟩ := not_not.mp hi
      have hd : d ∈ minus (i + 1) := ⟨hd_pos, hd_dvd, hd_prime⟩
      have had : (a (i + 1) : ℝ) ≤ d := by
        exact_mod_cast (hleast (i + 1) (by omega)).2 hd
      simpa only [if_neg hi, mul_zero, add_zero] using had.trans hd_small
  have hratio : (∑ i ∈ range N, (a (i + 1) : ℝ)) / weight N ≤
      δ + 2 * (badWeight δ N / weight N) := by
    apply (div_le_iff₀ hweight).2
    calc
      _ ≤ δ * weight N + 2 * badWeight δ N := hsum
      _ = _ := by rw [add_mul, mul_assoc, div_mul_cancel₀ _ hweight.ne']
  have hnonneg : 0 ≤ (∑ i ∈ range N, (a (i + 1) : ℝ)) / weight N :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hweight.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  dsimp [δ] at hratio
  linarith

end OMA.R_oeis_a400506_R1
