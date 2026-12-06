import OMAStatements.S_mo_478074
import Mathlib

/-!
# Proof for MathOverflow 478074

Proves `OMA.S_mo_478074.main`: for any monotone `σ : ℝ → ℝ` taking values in `(0, 1)`, any
probability measure `μ` satisfying the adaptive cylinder transition law assigns probability `1`
to paths `x` whose partial sums `total x n` tend to `∞`.
On the cylinder `tailFalse N p` where `x` stays `false` for all `m ≥ N`, `theta σ x` is
nondecreasing from time `N`, so each transition probability `1 - σ (theta σ x (N + k))` is
bounded above by `c = 1 - σ (theta σ (pad N p) N) < 1`; hence `μ (tailFalse N p) = 0`, and
counting over `N` and finite prefixes `p : Fin N → Bool` shows `x m = true` infinitely often a.s.
-/

namespace OMA.P_mo_478074

open MeasureTheory Filter Topology
open OMA.S_mo_478074

private def pad (N : ℕ) (p : Fin N → Bool) : Path :=
  fun i => if h : i < N then p ⟨i, h⟩ else false

private lemma pad_ge {N m : ℕ} (p : Fin N → Bool) (hm : N ≤ m) : pad N p m = false := by
  simp [pad, not_lt.mpr hm]

private lemma theta_pad_mono {σ : ℝ → ℝ} (hσ : ∀ t, 0 < σ t ∧ σ t < 1)
    (N : ℕ) (p : Fin N → Bool) :
    ∀ k : ℕ, theta σ (pad N p) N ≤ theta σ (pad N p) (N + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hfalse : pad N p (N + k) = false := pad_ge p (Nat.le_add_right N k)
    have hpos : 0 < σ (theta σ (pad N p) (N + k)) := (hσ _).1
    have hstep : theta σ (pad N p) (N + k + 1) =
        theta σ (pad N p) (N + k) + 2 * σ (theta σ (pad N p) (N + k)) := by
      simp [theta, hfalse]
    rw [← Nat.add_assoc, hstep]
    linarith

private lemma cyl_bound {σ : ℝ → ℝ} (hmono : Monotone σ) (hσ : ∀ t, 0 < σ t ∧ σ t < 1)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hlaw : ∀ x n, μ.real (cylinder x (n + 1)) = μ.real (cylinder x n) *
      (if x n then σ (theta σ x n) else 1 - σ (theta σ x n)))
    (N : ℕ) (p : Fin N → Bool) :
    ∀ K : ℕ, μ.real (cylinder (pad N p) (N + K)) ≤
      (1 - σ (theta σ (pad N p) N)) ^ K := by
  intro K
  induction K with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [measureReal_def])
  | succ K ih =>
    have hfalse : pad N p (N + K) = false := pad_ge p (Nat.le_add_right N K)
    have hstep := hlaw (pad N p) (N + K)
    rw [if_neg (Bool.eq_false_iff.mp hfalse)] at hstep
    rw [← Nat.add_assoc, hstep, pow_succ]
    have hθ : theta σ (pad N p) N ≤ theta σ (pad N p) (N + K) := theta_pad_mono hσ N p K
    have hσle : σ (theta σ (pad N p) N) ≤ σ (theta σ (pad N p) (N + K)) := hmono hθ
    have hnonneg2 : 0 ≤ 1 - σ (theta σ (pad N p) (N + K)) := by
      linarith [(hσ (theta σ (pad N p) (N + K))).2]
    exact mul_le_mul ih (by linarith) hnonneg2
      (pow_nonneg (by linarith [(hσ (theta σ (pad N p) N)).2]) K)

private lemma tailFalse_null {σ : ℝ → ℝ} (hmono : Monotone σ) (hσ : ∀ t, 0 < σ t ∧ σ t < 1)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hlaw : ∀ x n, μ.real (cylinder x (n + 1)) = μ.real (cylinder x n) *
      (if x n then σ (theta σ x n) else 1 - σ (theta σ x n)))
    (N : ℕ) (p : Fin N → Bool) :
    μ (⋂ K : ℕ, cylinder (pad N p) (N + K)) = 0 := by
  set E : Set Path := ⋂ K : ℕ, cylinder (pad N p) (N + K)
  set c : ℝ := 1 - σ (theta σ (pad N p) N)
  have hc0 : 0 ≤ c := by linarith [(hσ (theta σ (pad N p) N)).2]
  have hc1 : c < 1 := by linarith [(hσ (theta σ (pad N p) N)).1]
  have hle : ∀ K : ℕ, μ.real E ≤ c ^ K := fun K =>
    (measureReal_mono (Set.iInter_subset _ K)).trans (cyl_bound hmono hσ μ hlaw N p K)
  have htend : Tendsto (fun K : ℕ => c ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  have hzero_le : μ.real E ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle)
  have hreal_zero : μ.real E = 0 := le_antisymm hzero_le ENNReal.toReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).mp hreal_zero

private lemma total_mono (x : Path) : Monotone (total x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [total, total, Finset.sum_range_succ]
  omega

private lemma tendsto_total_of_inf_true (x : Path)
    (hinf : ∀ N : ℕ, ∃ m ≥ N, x m = true) :
    Tendsto (total x) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    rcases ih with ⟨N₀, hN₀⟩
    rcases hinf N₀ with ⟨m, hm, hxm⟩
    refine ⟨m + 1, fun n hn => ?_⟩
    have hsucc : B + 1 ≤ total x (m + 1) := by
      have hm_le : B ≤ total x m := hN₀ m hm
      have hstep : total x (m + 1) = total x m + 1 := by
        rw [total, total, Finset.sum_range_succ, hxm]
        simp
      omega
    exact hsucc.trans (total_mono x hn)

end OMA.P_mo_478074

open MeasureTheory Filter

/-- Proves `OMA.S_mo_478074.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_478074.main := by
  intro σ hmono hσ μ _ hlaw
  rw [ae_iff]
  have hsub : {x : OMA.S_mo_478074.Path | ¬ Tendsto (OMA.S_mo_478074.total x) atTop atTop} ⊆
      ⋃ N : ℕ, ⋃ p : Fin N → Bool,
        ⋂ K : ℕ, OMA.S_mo_478074.cylinder (OMA.P_mo_478074.pad N p) (N + K) := by
    intro x hx
    have hnot : ¬ ∀ N : ℕ, ∃ m ≥ N, x m = true := fun h =>
      hx (OMA.P_mo_478074.tendsto_total_of_inf_true x h)
    rw [not_forall] at hnot
    rcases hnot with ⟨N, hN⟩
    have hfalse : ∀ m ≥ N, x m = false := fun m hm => by
      by_contra htrue
      exact hN ⟨m, hm, Bool.eq_true_of_not_eq_false htrue⟩
    let p : Fin N → Bool := fun i => x i.val
    refine Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨p, Set.mem_iInter.mpr fun K i hi => ?_⟩⟩
    by_cases hiN : i < N
    · simp [OMA.P_mo_478074.pad, hiN, p]
    · have him : N ≤ i := Nat.le_of_not_lt hiN
      rw [hfalse i him, OMA.P_mo_478074.pad_ge p him]
  refine measure_mono_null hsub (measure_iUnion_null fun N => ?_)
  exact measure_iUnion_null fun p => OMA.P_mo_478074.tailFalse_null hmono hσ μ hlaw N p
