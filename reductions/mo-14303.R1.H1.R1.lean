import OMAReductions.R_mo_14303_R1

/-!
Compact coordinate bounds allow compatible finite-window data to produce
one bi-infinite orbit. Prescribed crossing-time checkpoints give unbounded
velocity because the phase correction to the reciprocal crossing time is bounded.

Credit: @para1lel. The recurrence is from @UlteriorAI's parent reduction (PR #189149).
-/

open Filter Set
open scoped Topology

namespace OMA.R_mo_14303_R1_H1_R1

private abbrev State := {z : ℝ × ℝ // 0 < z.1 ∧ z.1 < 1}

/-- Arbitrarily large two-sided windows in common compact coordinate sets. -/
def H1 : Prop :=
  let P (d u : ℝ) := u + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋) * (u - ⌊u⌋ - 1)
  let W (d u : ℝ) := 1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)
  ∃ (K : ℤ → Set State) (checkpoint : ℕ → ℤ), (∀ n, IsCompact (K n)) ∧
    ∀ N : ℕ, ∃ q : ℤ → State, (∀ n, q n ∈ K n) ∧
      (∀ n : ℤ, n.natAbs ≤ N →
        let a := (q n).val
        let b := (q (n + 1)).val
        P a.1 (a.2 + 1 / a.1) = 1 + P b.1 b.2 ∧ W a.1 (a.2 + 1 / a.1) = W b.1 b.2) ∧
      (∀ j : ℕ, j ≤ N → (q (checkpoint j)).val.1 ≤ 1 / ((j : ℝ) + 1))

/-- The position and velocity residuals are jointly continuous on admissible states. -/
def H2 : Prop :=
  let P (d u : ℝ) := u + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋) * (u - ⌊u⌋ - 1)
  let W (d u : ℝ) := 1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)
  Continuous (fun z : State × State =>
    let a := z.1.val
    let b := z.2.val
    (P a.1 (a.2 + 1 / a.1) - (1 + P b.1 b.2), W a.1 (a.2 + 1 / a.1) - W b.1 b.2))

section

private noncomputable def position (d u : ℝ) : ℝ :=
  u + d^2 / 2 * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋) * (u - ⌊u⌋ - 1)

private noncomputable def velocity (d u : ℝ) : ℝ :=
  1 / d + d * (-1 : ℝ) ^ ⌊u⌋ * (u - ⌊u⌋ - 1 / 2)

private noncomputable def residual (z : State × State) : ℝ × ℝ :=
  let a := z.1.val
  let b := z.2.val
  (position a.1 (a.2 + 1 / a.1) - (1 + position b.1 b.2),
    velocity a.1 (a.2 + 1 / a.1) - velocity b.1 b.2)

private theorem residual_zero {a b : State} : residual (a, b) = 0 ↔
    position a.val.1 (a.val.2 + 1 / a.val.1) = 1 + position b.val.1 b.val.2 ∧
    velocity a.val.1 (a.val.2 + 1 / a.val.1) = velocity b.val.1 b.val.2 := by
  simp [residual, Prod.ext_iff, sub_eq_zero]

private theorem velocity_lower {d u : ℝ} (hd : 0 < d) (hd' : d < 1) :
    1 / d - 1 ≤ |velocity d u| := by
  let f := u - (⌊u⌋ : ℤ)
  have hf₀ : 0 ≤ f := sub_nonneg.mpr (Int.floor_le u)
  have hf₁ : f < 1 := Int.fract_lt_one u
  have hfrac : |f - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcorr : |d * (-1 : ℝ) ^ ⌊u⌋ * (f - 1 / 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
    exact (mul_le_mul_of_nonneg_left hfrac hd.le).trans (by linarith)
  have hlow := (abs_le.mp hcorr).1
  exact (show 1 / d - 1 ≤ velocity d u by unfold velocity; linarith).trans
    (le_abs_self _)

theorem main : H1 → H2 → OMA.R_mo_14303_R1.H1 := by
  intro windows joint
  change Continuous residual at joint
  obtain ⟨K, checkpoint, compactK, windows⟩ := windows
  choose q hK hstep hcheck using windows
  let region := {w : ℤ → State | ∀ n, w n ∈ K n}
  have compact : IsCompact region := isCompact_pi_infinite compactK
  have hregion (N : ℕ) : q N ∈ region := hK N
  obtain ⟨z, hz, hcluster⟩ := compact.exists_mapClusterPt
    (f := (atTop : Filter ℕ)) (u := q) (by
      exact le_principal_iff.mpr (show ∀ᶠ N in (atTop : Filter ℕ), q N ∈ region from
        Eventually.of_forall hregion))
  have transition (n : ℤ) : residual (z n, z (n + 1)) = 0 := by
    let cs := {w : ℤ → State | residual (w n, w (n + 1)) = 0}
    have hclosed : IsClosed cs :=
      isClosed_eq (joint.comp ((continuous_apply n).prodMk (continuous_apply (n + 1)))) continuous_const
    apply hclosed.mem_of_mapClusterPt hcluster
    filter_upwards [eventually_ge_atTop n.natAbs] with N hN
    exact residual_zero.mpr (hstep N n hN)
  have small (j : ℕ) : (z (checkpoint j)).val.1 ≤ 1 / ((j : ℝ) + 1) := by
    let cs := {w : ℤ → State | (w (checkpoint j)).val.1 ≤ 1 / ((j : ℝ) + 1)}
    have hclosed : IsClosed cs := isClosed_le
      (continuous_fst.comp (continuous_subtype_val.comp (continuous_apply (checkpoint j)))) continuous_const
    apply hclosed.mem_of_mapClusterPt hcluster
    filter_upwards [eventually_ge_atTop j] with N hN
    exact hcheck N j hN
  have pairs (n : ℤ) := residual_zero.mp (transition n)
  refine ⟨fun n => (z n).val.1, fun n => (z n).val.2, fun n => (z n).property,
    fun n => (pairs n).1, fun n => (pairs n).2, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨j, hj⟩ := exists_nat_gt C
  let a := z (checkpoint j)
  have hcross : a.val.1 ≤ 1 / ((j : ℝ) + 1) := small j
  have hlarge : (j : ℝ) + 1 ≤ 1 / a.val.1 := by
    apply (le_div_iff₀ a.property.1).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mp hcross
  have hv := velocity_lower (u := a.val.2) a.property.1 a.property.2
  have hb : |velocity a.val.1 a.val.2| ≤ C := hC ⟨checkpoint j, rfl⟩
  linarith

end

end OMA.R_mo_14303_R1_H1_R1
