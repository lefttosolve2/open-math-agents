import OMAReductions.R_Erdos359_erdos_359_parts_ii_R2

/-!
Count blocks of length at least two with sum strictly below A k.
The greedy rule should identify the uncovered positive integers with the
first k terms. The two analytic questions concern total block count and
the log of the reciprocal uncovered fraction. The normalization log 2
comes from integrating 1/(1-t) over 0 ≤ t ≤ 1/2, where a length k^t
heuristically admits about k^(1-t)/(1-t) starts under the proposed growth.
H3 asks for a collision estimate with this normalization.
-/

namespace OMA.R_Erdos359_erdos_359_parts_ii_R2_H2_R1

open Filter Asymptotics

private theorem invert (y : ℕ → ℝ) (hy : ∀ k : ℕ, 0 ≤ y k)
    (h : (fun k ↦ y k * Real.log (y k)) ~[atTop] (fun k ↦ Real.log (k : ℝ))) :
    y ~[atTop] (fun k ↦ Real.log (k : ℝ) / Real.log (Real.log k)) := by
  have ht : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := h.symm.tendsto_atTop ht
  have yt : Tendsto y atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hp.eventually (eventually_gt_atTop (b*b))] with k hk
    by_contra! hb
    have hpos : 0 < y k := (hy k).lt_of_ne fun he => by
      change b*b < y k * Real.log (y k) at hk
      rw [← he, zero_mul] at hk
      exact (mul_self_nonneg b).not_gt hk
    have hl := Real.log_le_sub_one_of_pos hpos
    change b*b < y k * Real.log (y k) at hk
    nlinarith [mul_le_mul_of_nonneg_left hl hpos.le]
  have lt : Tendsto (fun k ↦ Real.log (y k)) atTop atTop :=
    Real.tendsto_log_atTop.comp yt
  have small : (fun k ↦ Real.log (Real.log (y k))) =o[atTop] (fun k ↦ Real.log (y k)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto lt
  have e : (fun k ↦ Real.log (y k * Real.log (y k))) ~[atTop]
      (fun k ↦ Real.log (y k)) := by
    refine (IsEquivalent.refl.add_isLittleO small).congr_left ?_
    filter_upwards [yt.eventually_ne_atTop 0, lt.eventually_ne_atTop 0] with k hk hl
    exact (Real.log_mul hk hl).symm
  refine (h.div (e.symm.trans (h.log ht))).congr_left ?_
  filter_upwards [lt.eventually_ne_atTop 0] with k hk
  exact mul_div_cancel_right₀ _ hk

/-- Exact greedy partition, counting repeated sums only once. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ k : ℕ, (Finset.Ico 1 (A k) \ (((Finset.range k) ×ˢ (Finset.range k)).filter fun p =>
        p.1 < p.2 ∧ (∑ i ∈ Finset.Icc p.1 p.2, A i) < A k).image (fun p => ∑ i ∈ Finset.Icc p.1 p.2, A i)).card = k

/-- Count blocks with multiplicity, before accounting for collisions. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun k ↦ ((((Finset.range k) ×ˢ (Finset.range k)).filter fun p =>
        p.1 < p.2 ∧ (∑ i ∈ Finset.Icc p.1 p.2, A i) < A k).card : ℝ) / Real.log 2) ~[atTop] (fun k ↦ (k : ℝ) * Real.log k)

/-- Logarithmic vacancy estimate in terms of the mean multiplicity divided by log 2. -/
def H3 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun k ↦ Real.log ((A k : ℝ) / (Finset.Ico 1 (A k) \ (((Finset.range k) ×ˢ (Finset.range k)).filter fun p =>
        p.1 < p.2 ∧ (∑ i ∈ Finset.Icc p.1 p.2, A i) < A k).image (fun p => ∑ i ∈ Finset.Icc p.1 p.2, A i)).card)) ~[atTop]
      (fun k ↦ ((((Finset.range k) ×ˢ (Finset.range k)).filter fun p =>
        p.1 < p.2 ∧ (∑ i ∈ Finset.Icc p.1 p.2, A i) < A k).card : ℝ) / Real.log 2 / A k)

theorem main : H1 → H2 → H3 → OMA.R_Erdos359_erdos_359_parts_ii_R2.H2 := by
  intro h1 h2 h3 A ha
  have hv := h3 A ha
  simp only [h1 A ha] at hv
  have pa (k : ℕ) : 0 < (A k : ℝ) := by
    have hle := ha.2.1.monotone (Nat.zero_le k)
    rw [ha.1] at hle
    exact_mod_cast (show 0 < A k from hle)
  have nk : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≠ 0 :=
    tendsto_natCast_atTop_atTop.eventually_ne_atTop 0
  have eq : (fun k : ℕ ↦ (A k : ℝ) / k) ~[atTop] (fun k ↦ (A k : ℝ) / k) :=
    IsEquivalent.refl
  have idk : (fun k : ℕ ↦ (k : ℝ)) ~[atTop] (fun k ↦ (k : ℝ)) := IsEquivalent.refl
  have balance : (fun k ↦ (A k : ℝ) / k * Real.log ((A k : ℝ) / k)) ~[atTop]
      (fun k ↦ Real.log (k : ℝ)) := by
    refine (eq.mul hv).trans (IsEquivalent.trans ?_ ((h2 A ha).div idk |>.congr_right ?_))
    · apply EventuallyEq.isEquivalent
      filter_upwards [nk] with k hk
      simp only [Pi.mul_apply, Pi.div_apply]
      have := pa k
      field_simp
    · filter_upwards [nk] with k hk
      exact mul_div_cancel_left₀ _ hk
  have inv := invert (fun k ↦ (A k : ℝ) / k) (fun k => by positivity) balance
  refine ((idk.mul inv).congr_left (w := fun k => (A k : ℝ)) ?_).congr_right ?_
  · filter_upwards [nk] with k hk
    exact mul_div_cancel₀ _ hk
  · exact Eventually.of_forall fun k => (mul_div_assoc _ _ _).symm

end OMA.R_Erdos359_erdos_359_parts_ii_R2_H2_R1
