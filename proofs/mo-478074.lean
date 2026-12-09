import OMAStatements.S_mo_478074
import Mathlib

namespace OMA.Aux_mo478074
open MeasureTheory Filter OMA.S_mo_478074

lemma theta_mono (σ : ℝ → ℝ) (hσ : ∀ t, 0 < σ t ∧ σ t < 1) (z : Path) (N : ℕ)
    (hz : ∀ i ≥ N, z i = false) : ∀ k, theta σ z N ≤ theta σ z (N + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    rw [← add_assoc, theta, hz (N+k) (by omega)]
    have := (hσ (theta σ z (N+k))).1
    simp
    linarith

lemma null_single (σ : ℝ → ℝ) (hm : Monotone σ) (hσ : ∀ t, 0 < σ t ∧ σ t < 1)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hμ : ∀ x n, μ.real (cylinder x (n+1)) = μ.real (cylinder x n) *
      (if x n then σ (theta σ x n) else 1 - σ (theta σ x n)))
    (z : Path) (N : ℕ) (hz : ∀ i ≥ N, z i = false) : μ {z} = 0 := by
  set c := σ (theta σ z N) with hc
  have hc0 : 0 < c := (hσ _).1
  have hc1 : c < 1 := (hσ _).2
  have key : ∀ k, μ.real (cylinder z (N+k)) ≤ (1-c)^k := by
    intro k
    induction k with
    | zero => simpa using measureReal_le_one
    | succ k ih =>
      rw [← add_assoc, hμ z (N+k), hz (N+k) (by omega), pow_succ]
      have hs : c ≤ σ (theta σ z (N+k)) := hm (theta_mono σ hσ z N hz k)
      have hnn := measureReal_nonneg (μ := μ) (s := cylinder z (N+k))
      simp only [Bool.false_eq_true, if_false]
      nlinarith [mul_nonneg hnn (sub_nonneg.2 hs), mul_le_mul_of_nonneg_right ih (sub_nonneg.2 hc1.le)]
  have hlim : Tendsto (fun k : ℕ => (1-c)^k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm (ge_of_tendsto' hlim fun k =>
    le_trans (measureReal_mono (by intro y hy i _; exact congrFun hy i) (measure_ne_top _ _)) (key k))
    measureReal_nonneg)

lemma total_mono (x : Path) : Monotone (total x) :=
  monotone_nat_of_le_succ fun n => by unfold total; rw [Finset.sum_range_succ]; omega

end OMA.Aux_mo478074

open OMA.Aux_mo478074 OMA.S_mo_478074 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_478074.main := by
  intro σ hm hσ μ _ hμ
  let f : (Σ N : ℕ, (Fin N → Bool)) → Path := fun p i => if h : i < p.1 then p.2 ⟨i, h⟩ else false
  have h0 : μ (Set.range f) = 0 := by
    rw [Set.range_eq_iUnion]
    exact measure_iUnion_null fun p => null_single σ hm hσ μ hμ (f p) p.1 fun i hi => dif_neg (by omega)
  filter_upwards [compl_mem_ae_iff.2 h0] with x hx
  have hinf : ∀ N, ∃ i ≥ N, x i = true := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨N, hN⟩ := hcon
    refine hx ⟨⟨N, fun j => x j⟩, funext fun i => ?_⟩
    by_cases h : i < N
    · simp [f, h]
    · simp [f, h]
      simpa using (hN i (by omega)).symm
  refine tendsto_atTop_atTop_of_monotone (total_mono x) fun k => ?_
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨i, hi, hxi⟩ := hinf n
    have h1 := total_mono x hi
    have h2 : total x (i+1) = total x i + 1 := by unfold total; rw [Finset.sum_range_succ]; simp [hxi]
    exact ⟨i+1, by omega⟩
