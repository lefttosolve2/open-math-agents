import OMAStatements.S_oeis_a361627

-- Reduction oeis-a361627.R1 of A361627: Positive integers such that GCD(A007504(n),n) != 1.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a361627_R1

open Filter Topology OMA.S_oeis_a361627

/-- For large cutoffs, the density detected by primes at most the cutoff
approaches a reciprocal in the conjectured range. -/
def H1 : Prop := by
  classical
  exact ∃ C : ℝ, 5.25 < C ∧ C < 5.35 ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      |(Nat.count (fun k => 0 < k ∧ ∃ p ≤ B, p.Prime ∧ p ∣ Nat.gcd (primeSum k) k)
          (N + 1) : ℝ) / N - C⁻¹| < ε

/-- Large common prime divisors occur on a set whose upper density tends to zero
as the cutoff grows. -/
def H2 : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    (Nat.count (fun k => 0 < k ∧ ∃ p > B, p.Prime ∧ p ∣ Nat.gcd (primeSum k) k)
      (N + 1) : ℝ) / N < ε

private theorem of_positive_density (C : ℝ) (hC : 0 < C)
    (hdensity : by
      classical
      exact Tendsto (fun N : ℕ => (Nat.count P (N + 1) : ℝ) / N) atTop (𝓝 C⁻¹)) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C * (n : ℝ)) := by
  classical
  have hinfinite : (Set.ofPred P).Infinite := by
    intro hf
    have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (hf.toFinset.card : ℝ)
    have hle : C⁻¹ ≤ 0 := le_of_tendsto_of_tendsto' hdensity hz fun N =>
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hf (N + 1)) (by positivity)
    exact (not_le_of_gt (inv_pos.mpr hC)) hle
  have hshift : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => ?_⟩
    omega
  have ha : Tendsto a atTop atTop := (Nat.nth_strictMono hinfinite).tendsto_atTop.comp hshift
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (a n : ℝ)) atTop (𝓝 C⁻¹) := by
    refine (hdensity.comp ha).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change (Nat.count P (a n + 1) : ℝ) / (a n : ℝ) = (n : ℝ) / (a n : ℝ)
    have hcount : Nat.count P (a n + 1) = n := by
      unfold a
      rw [Nat.count_nth_succ_of_infinite hinfinite]
      omega
    rw [hcount]
  have hlinear : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 C) := by
    simpa only [Pi.inv_apply, inv_div, inv_inv] using hratio.inv₀ (inv_ne_zero hC.ne')
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun n : ℕ => (a n : ℝ) / (C * (n : ℝ))) atTop (𝓝 1)
  simpa only [div_self hC.ne', div_div, mul_comm _ C] using hlinear.div_const C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361627.main := by
  classical
  intro h1 h2
  obtain ⟨C, hlo, hhi, hsmall⟩ := h1
  refine ⟨C, hlo, hhi, of_positive_density C (by linarith) ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B, hBsmall, hBlarge⟩ := ((hsmall (ε / 2) (by linarith)).and
    (h2 (ε / 2) (by linarith))).exists
  filter_upwards [hBsmall, hBlarge] with N hnear htail
  let small := fun k : ℕ => 0 < k ∧ ∃ p ≤ B, p.Prime ∧ p ∣ Nat.gcd (primeSum k) k
  let large := fun k : ℕ => 0 < k ∧ ∃ p > B, p.Prime ∧ p ∣ Nat.gcd (primeSum k) k
  have hlow : Nat.count small (N + 1) ≤ Nat.count P (N + 1) := by
    apply Nat.count_mono_left
    rintro k _ ⟨hk, p, _, hp, hpd⟩
    exact ⟨hk, fun hgcd => hp.not_dvd_one (hgcd ▸ hpd)⟩
  have hhigh : Nat.count P (N + 1) ≤ Nat.count small (N + 1) + Nat.count large (N + 1) := by
    simp only [Nat.count_eq_card_filter_range]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro k hk
    obtain ⟨hkN, hkpos, hkgcd⟩ := Finset.mem_filter.mp hk
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hkgcd
    rcases le_or_gt p B with hpB | hpB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkN, hkpos, p, hpB, hp, hpd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkN, hkpos, p, hpB, hp, hpd⟩)
  have hlow' : (Nat.count small (N + 1) : ℝ) / N ≤ (Nat.count P (N + 1) : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlow) (by positivity)
  have hhigh' : (Nat.count P (N + 1) : ℝ) / N ≤
      (Nat.count small (N + 1) : ℝ) / N + (Nat.count large (N + 1) : ℝ) / N := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhigh) (by positivity)
  change |(Nat.count small (N + 1) : ℝ) / N - C⁻¹| < ε / 2 at hnear
  change (Nat.count large (N + 1) : ℝ) / N < ε / 2 at htail
  rw [Real.dist_eq, abs_lt] at ⊢
  rw [abs_lt] at hnear
  constructor <;> linarith [hnear.1, hnear.2]

end OMA.R_oeis_a361627_R1
