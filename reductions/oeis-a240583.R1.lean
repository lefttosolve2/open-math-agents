import OMAStatements.S_oeis_a240583

/-!
Source: https://oeis.org/A240583

Use the positive Goldbach representations `2*j = p + q` with `p ≡ 7 mod 8`.
An exceptional even rejects every such representation. The mean lower
shortfall of the proposal count and the mean upper excess of the rejected
count then control the exceptional density.
-/

namespace OMA.R_oeis_a240583_R1

open OMA.S_oeis_a240583 Filter
open scoped Topology

/-- The normalized representation count with `p ≡ 7 mod 8` has vanishing
mean shortfall below some positive threshold. -/
def H1 : Prop := by
  classical
  let proposals := fun j : ℕ => (Finset.range (2 * j + 1)).filter
    (fun p => p.Prime ∧ p % 8 = 7 ∧ (2 * j - p).Prime)
  let weight := fun j : ℕ => Real.log (j + 2 : ℝ) ^ 2 / (j + 1 : ℝ)
  exact ∃ c : ℝ, 0 < c ∧ Tendsto
    (fun N : ℕ => (∑ j ∈ Finset.range N, max (c - weight j * (proposals j).card) 0) / N)
    atTop (𝓝 0)

/-- For some fraction below one, the mean normalized excess of the rejected
count above that fraction of the proposal count tends to zero. -/
def H2 : Prop := by
  classical
  let proposals := fun j : ℕ => (Finset.range (2 * j + 1)).filter
    (fun p => p.Prime ∧ p % 8 = 7 ∧ (2 * j - p).Prime)
  let rejected := fun j : ℕ => (proposals j).filter (fun p =>
    ¬ (Squarefree (p / 2) ∧ ¬ IsSquare (4 * p - p / 2) ∧ ¬ IsSquare (p / 2 + 1)))
  let weight := fun j : ℕ => Real.log (j + 2 : ℝ) ^ 2 / (j + 1 : ℝ)
  exact ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N,
      max (weight j * (rejected j).card - ρ * (weight j * (proposals j).card)) 0) / N)
    atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240583.main := by
  classical
  intro hproposals hrejected
  let proposals := fun j : ℕ => (Finset.range (2 * j + 1)).filter
    (fun p => p.Prime ∧ p % 8 = 7 ∧ (2 * j - p).Prime)
  let rejected := fun j : ℕ => (proposals j).filter (fun p =>
    ¬ (Squarefree (p / 2) ∧ ¬ IsSquare (4 * p - p / 2) ∧ ¬ IsSquare (p / 2 + 1)))
  let weight := fun j : ℕ => Real.log (j + 2 : ℝ) ^ 2 / (j + 1 : ℝ)
  obtain ⟨c, hc, hshort⟩ := hproposals
  obtain ⟨ρ, _, hρ, hloss⟩ := hrejected
  have hgap : 0 < 1 - ρ := sub_pos.mpr hρ
  have hscale : 0 < (1 - ρ) * c := mul_pos hgap hc
  let A := fun j => max (c - weight j * (proposals j).card) 0
  let B := fun j =>
    max (weight j * (rejected j).card - ρ * (weight j * (proposals j).card)) 0
  have hA : Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, A j) / (N : ℝ)) atTop (𝓝 0) := hshort
  have hB : Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, B j) / (N : ℝ)) atTop (𝓝 0) := hloss
  have hall (j : ℕ) (hj : Exceptional (2 * j)) : rejected j = proposals j := by
    apply Finset.filter_eq_self.2
    intro p hp hok
    obtain ⟨hpj, hpprime, hpmod, hprime⟩ := Finset.mem_filter.1 hp
    have hpterm : IsTerm p := ⟨hpprime, by omega, by omega, hok⟩
    have hple : p ≤ 2 * j := by simpa using (Finset.mem_range.1 hpj)
    have hdist := Nat.dist_eq_sub_of_le_right hple
    exact hj.2.2 ⟨p, Finset.mem_range.2 (by omega), hpterm, by rw [hdist]; omega,
      Or.inr (by rwa [hdist])⟩
  have hpoint (j : ℕ) (hj : Exceptional (2 * j)) : (1 - ρ) * c ≤ (1 - ρ) * A j + B j := by
    have hleft : c - weight j * (proposals j).card ≤ A j := le_max_left _ _
    have hright : weight j * (rejected j).card - ρ *
        (weight j * (proposals j).card) ≤ B j := le_max_left _ _
    rw [hall j hj] at hright
    calc
      (1 - ρ) * c = (1 - ρ) * (c - weight j * (proposals j).card) +
          (weight j * (proposals j).card - ρ * (weight j * (proposals j).card)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hleft hgap.le) hright
  have hsum (N : ℕ) : ((1 - ρ) * c) * (exceptionCount N : ℝ) ≤
      ∑ j ∈ Finset.range N, ((1 - ρ) * A j + B j) := by
    let bad := (Finset.range N).filter (fun j => Exceptional (2 * j))
    calc
      ((1 - ρ) * c) * (exceptionCount N : ℝ) = ∑ _j ∈ bad, ((1 - ρ) * c) := by
        change ((1 - ρ) * c) * (bad.card : ℝ) = _
        simp [mul_comm]
      _ ≤ ∑ j ∈ bad, ((1 - ρ) * A j + B j) :=
        Finset.sum_le_sum (fun j hj => hpoint j (Finset.mem_filter.1 hj).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => add_nonneg (mul_nonneg hgap.le (le_max_right _ _)) (le_max_right _ _))
  let upper := fun N : ℕ => ((1 - ρ) * ((∑ j ∈ Finset.range N, A j) / N) +
    (∑ j ∈ Finset.range N, B j) / N) / ((1 - ρ) * c)
  have hupper : Tendsto upper atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => 1 - ρ) atTop (𝓝 (1 - ρ)) := tendsto_const_nhds
    have h : Tendsto upper atTop (𝓝 (((1 - ρ) * 0 + 0) / ((1 - ρ) * c))) :=
      ((hconst.mul hA).add hB).div_const ((1 - ρ) * c)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun N => ?_)
  apply (le_div_iff₀ hscale).2
  calc
    ((exceptionCount N : ℝ) / (N : ℝ)) * ((1 - ρ) * c) =
        (((1 - ρ) * c) * (exceptionCount N : ℝ)) / N := by ring
    _ ≤ (∑ j ∈ Finset.range N, ((1 - ρ) * A j + B j)) / (N : ℝ) :=
      div_le_div_of_nonneg_right (hsum N) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end OMA.R_oeis_a240583_R1
