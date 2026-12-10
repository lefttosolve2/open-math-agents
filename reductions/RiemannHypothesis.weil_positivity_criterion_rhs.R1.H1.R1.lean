import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# Critical-Strip Confinement, Functional-Equation Reflection, and Right-Collar Extraction for `weil_positivity_criterion_rhs.R1.H1`

Reduces `OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1.H1` (`RiemannHypothesis`)
by proving unconditionally:
1. **Non-vanishing at negative odd integers (`riemannZeta_neg_odd_ne_zero`)**: From
   `riemannZeta_two_mul_nat`, `riemannZeta_ne_zero_of_one_le_re`, and `riemannZeta_neg_nat_eq_bernoulli`.
2. **Critical-strip confinement (`nontrivial_zero_in_critical_strip`)**: Every nontrivial zero `s`
   of `riemannZeta` satisfies `0 < s.re ∧ s.re < 1`.
3. **Functional-equation and conjugation reflection (`reflect_off_line_zero`)**: Every nontrivial
   zero `s` with `s.re ≠ 1/2` reflects via `s ↦ 1 - s` and `s ↦ conj s` to a zero `ρ` in
   `1/2 < ρ.re < 1, 0 ≤ ρ.im`.
4. **Compactness-finiteness right-collar extraction (`exists_right_margin_zero_free`)**: For every
   `T ≥ 0`, `S_T ∩ riemannZetaZeros` is finite and there exists `ε > 0` such that
   `riemannZeta z ≠ 0` on the entire closed right collar `[1 - ε, 1] × [0, T]`.

Decomposes `RiemannHypothesis` cleanly into:
- `H1`: Real-axis exclusion on `(1/2, 1)`.
- `H2`: Compact interior exclusion on `1/2 < ρ.re < 1 - ε, 0 < ρ.im ≤ 14` (bounded away from the
  pole `s = 1` by the proved right collar).
- `H3`: High-height exclusion on `1/2 < ρ.re < 1, 14 < ρ.im`.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1

open Real Set ComplexConjugate

/-- Non-vanishing of `riemannZeta` on the real interval `(1/2, 1)`. -/
def H1 : Prop :=
  ∀ x : ℝ, (1 : ℝ) / 2 < x → x < 1 → riemannZeta (x : ℂ) ≠ 0

/-- Compact interior zero-freeness on `1/2 < ρ.re < 1 - ε, 0 < ρ.im ≤ 14`, strictly separated from
the pole at `s = 1` by a zero-free right collar `[1 - ε, 1] × [0, 14]`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ z : ℂ, 1 - ε ≤ z.re → z.re ≤ 1 → 0 ≤ z.im → z.im ≤ 14 → riemannZeta z ≠ 0) →
    ∀ ρ : ℂ, (1 : ℝ) / 2 < ρ.re → ρ.re < 1 - ε → 0 < ρ.im → ρ.im ≤ 14 → riemannZeta ρ ≠ 0

/-- High-height zero-freeness of `riemannZeta` on `1/2 < ρ.re < 1, 14 < ρ.im`. -/
def H3 : Prop :=
  ∀ ρ : ℂ, (1 : ℝ) / 2 < ρ.re → ρ.re < 1 → 14 < ρ.im → riemannZeta ρ ≠ 0

section Proof

private lemma bernoulli_two_succ_ne_zero (k : ℕ) : (bernoulli (2 * (k + 1)) : ℂ) ≠ 0 := by
  intro hb
  have hval := riemannZeta_two_mul_nat (k := k + 1) (Nat.succ_ne_zero k)
  have hne : riemannZeta (2 * ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    have : (2 * ((k + 1 : ℕ) : ℂ)).re = 2 * ((k : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hb, mul_zero, zero_div] at hval
  exact hne hval

private lemma riemannZeta_neg_odd_ne_zero (k : ℕ) :
    riemannZeta (-((2 * k + 1 : ℕ) : ℂ)) ≠ 0 := by
  rw [riemannZeta_neg_nat_eq_bernoulli (2 * k + 1)]
  have hnum : (-1 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hb : (bernoulli (2 * k + 1 + 1) : ℂ) ≠ 0 := by
    have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [heq]
    exact bernoulli_two_succ_ne_zero k
  have hden : (((2 * k + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show 2 * k + 1 + 1 ≠ 0 by omega)
  exact div_ne_zero (mul_ne_zero hnum hb) hden

private lemma nontrivial_zero_ne_neg_nat {s : ℂ} (hz : riemannZeta s = 0)
    (hnot_triv : ¬∃ n : ℕ, s = -2 * (↑n + 1)) : ∀ n : ℕ, s ≠ -(n : ℂ) := by
  intro n hsn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · cases k with
    | zero =>
      simp only [mul_zero, Nat.cast_zero, neg_zero] at hsn
      rw [hsn, riemannZeta_zero] at hz
      norm_num at hz
    | succ m =>
      apply hnot_triv
      refine ⟨m, ?_⟩
      rw [hsn]; push_cast; ring
  · rw [hsn] at hz
    exact riemannZeta_neg_odd_ne_zero k hz

private lemma nontrivial_zero_in_critical_strip {s : ℂ} (hz : riemannZeta s = 0)
    (hnot_triv : ¬∃ n : ℕ, s = -2 * (↑n + 1)) (hne1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  have hlt1 : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hz
  have hgt0 : 0 < s.re := by
    by_contra hle
    push Not at hle
    have h1ms_re : 1 ≤ (1 - s).re := by simp; linarith
    have hne_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := nontrivial_zero_ne_neg_nat hz hnot_triv
    have hfe := riemannZeta_one_sub hne_neg hne1
    have h1ms_ne : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1ms_re
    rw [hz] at hfe
    simp only [mul_zero] at hfe
    exact h1ms_ne hfe
  exact ⟨hgt0, hlt1⟩

private lemma reflect_off_line_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnot_triv : ¬∃ n : ℕ, s = -2 * (↑n + 1)) (hne1 : s ≠ 1) (hre : s.re ≠ 1 / 2) :
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ (1 : ℝ) / 2 < ρ.re ∧ ρ.re < 1 ∧ 0 ≤ ρ.im := by
  have ⟨hs0, hs1⟩ := nontrivial_zero_in_critical_strip hz hnot_triv hne1
  have hright : ∃ z : ℂ, riemannZeta z = 0 ∧ (1 : ℝ) / 2 < z.re ∧ z.re < 1 := by
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · refine ⟨1 - s, ?_, by simp; linarith, by simp; linarith⟩
      have hne_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := nontrivial_zero_ne_neg_nat hz hnot_triv
      have hfe := riemannZeta_one_sub hne_neg hne1
      rw [hz, mul_zero] at hfe
      exact hfe
    · exact ⟨s, hz, hgt, hs1⟩
  rcases hright with ⟨z, hz0, hz_half, hz_one⟩
  by_cases him : 0 ≤ z.im
  · exact ⟨z, hz0, hz_half, hz_one, him⟩
  · refine ⟨conj z, ?_, by simpa using hz_half, by simpa using hz_one, by simp; linarith⟩
    rw [riemannZeta_conj, hz0, map_zero]

private lemma isCompact_strip_box {T : ℝ} (hT : 0 ≤ T) :
    IsCompact {s : ℂ | (1 : ℝ) / 2 ≤ s.re ∧ s.re ≤ 1 ∧ 0 ≤ s.im ∧ s.im ≤ T} := by
  have hclosed : IsClosed {s : ℂ | (1 : ℝ) / 2 ≤ s.re ∧ s.re ≤ 1 ∧ 0 ≤ s.im ∧ s.im ≤ T} := by
    refine ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))))
  refine (isCompact_closedBall (0 : ℂ) (T + 2)).of_isClosed_subset hclosed ?_
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.1⟩
  have him : |s.im| ≤ T := abs_le.mpr ⟨by linarith [hs.2.2.1], hs.2.2.2⟩
  have hnorm := Complex.norm_le_abs_re_add_abs_im s
  linarith

private lemma exists_right_margin_zero_free {T : ℝ} (hT : 0 ≤ T) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ z : ℂ, 1 - ε ≤ z.re → z.re ≤ 1 → 0 ≤ z.im → z.im ≤ T → riemannZeta z ≠ 0 := by
  classical
  let Z : Set ℂ := {s : ℂ | (1 : ℝ) / 2 ≤ s.re ∧ s.re ≤ 1 ∧ 0 ≤ s.im ∧ s.im ≤ T} ∩
    riemannZetaZeros
  have hZfin : Z.Finite := (isCompact_strip_box hT).inter_riemannZetaZeros_finite
  by_cases hZne : hZfin.toFinset.Nonempty
  · let M : ℝ := hZfin.toFinset.sup' hZne (fun z => z.re)
    have hM_lt : M < 1 := by
      rw [Finset.sup'_lt_iff]
      intro z hz
      have hzZ : z ∈ Z := hZfin.mem_toFinset.mp hz
      have hz_zero : riemannZeta z = 0 := mem_riemannZetaZeros.mp hzZ.2
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hge) hz_zero
    refine ⟨min ((1 : ℝ) / 2) ((1 - M) / 2), lt_min (by norm_num) (by linarith), ?_⟩
    intro z hz_lo hz_hi hzim0 hzimT hz_zero
    have hz_half : (1 : ℝ) / 2 ≤ z.re := by
      have : min ((1 : ℝ) / 2) ((1 - M) / 2) ≤ (1 : ℝ) / 2 := min_le_left _ _
      linarith
    have hz_mem : z ∈ hZfin.toFinset :=
      hZfin.mem_toFinset.mpr ⟨⟨hz_half, hz_hi, hzim0, hzimT⟩, mem_riemannZetaZeros.mpr hz_zero⟩
    have hz_leM : z.re ≤ M := Finset.le_sup' (fun w : ℂ => w.re) hz_mem
    have hmin_le : min ((1 : ℝ) / 2) ((1 - M) / 2) ≤ (1 - M) / 2 := min_le_right _ _
    linarith
  · refine ⟨(1 : ℝ) / 2, by norm_num, ?_⟩
    intro z hz_lo hz_hi hzim0 hzimT hz_zero
    have hz_mem : z ∈ hZfin.toFinset :=
      hZfin.mem_toFinset.mpr ⟨⟨by linarith, hz_hi, hzim0, hzimT⟩, mem_riemannZetaZeros.mpr hz_zero⟩
    exact hZne ⟨z, hz_mem⟩

end Proof

theorem main : H1 → H2 → H3 →
    OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1.H1 := by
  intro hreal hlow hhigh s hz hnot_triv hne1
  by_contra hre
  obtain ⟨ρ, hρz, hρhalf, hρ1, hρim⟩ := reflect_off_line_zero hz hnot_triv hne1 hre
  rcases eq_or_lt_of_le hρim with him0 | him_pos
  · have hρeq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [him0.symm])
    rw [hρeq] at hρz
    exact hreal ρ.re hρhalf hρ1 hρz
  · by_cases h14 : ρ.im ≤ 14
    · obtain ⟨ε, hεpos, hcollar⟩ := exists_right_margin_zero_free (T := 14) (by norm_num)
      have hρ_lt : ρ.re < 1 - ε := by
        by_contra hge
        push Not at hge
        exact hcollar ρ hge hρ1.le hρim h14 hρz
      exact hlow ε hεpos hcollar ρ hρhalf hρ_lt him_pos h14 hρz
    · push Not at h14
      exact hhigh ρ hρhalf hρ1 h14 hρz

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1
