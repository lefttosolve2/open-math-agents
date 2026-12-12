import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Real
open scoped BigOperators Topology

theorem m1_log_decay (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)) ≤ M / ((j : ℝ) + 1) ^ 4 := by
  have harg : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨J, hJ⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop J] with j hj
    have hjr : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have ht := (tendsto_rpow_atTop hη).comp (tendsto_log_atTop.comp harg)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (4 / c)))
  let J := max J₀ 1
  have htail (j : ℕ) (hj : J ≤ j) :
      exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)) ≤ 1 / ((j : ℝ) + 1) ^ 4 := by
    let x := log ((j : ℝ) + 1)
    have hj1 : 1 ≤ j := (le_max_right J₀ 1).trans hj
    have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hp : 0 < (j : ℝ) + 1 := by positivity
    have hx : 0 < x := log_pos (by linarith)
    have hbig : 4 / c ≤ x ^ η := hJ₀ j ((le_max_left J₀ 1).trans hj)
    have hm : 4 ≤ x ^ η * c := (div_le_iff₀ hc).mp hbig
    have hm' := mul_le_mul_of_nonneg_left hm hx.le
    have hpow : x ^ (1 + η) = x * x ^ η := by rw [rpow_add hx, rpow_one]
    have hmain : 4 * x ≤ c * x ^ (1 + η) := by rw [hpow]; nlinarith only [hm']
    have he : 4 * x = log (((j : ℝ) + 1) ^ 4) := by
      simp only [x, log_pow, Nat.cast_ofNat]
    calc
      _ ≤ exp (-(4 * x)) := exp_le_exp.mpr (by linarith only [hmain])
      _ = 1 / ((j : ℝ) + 1) ^ 4 := by
        rw [he, exp_neg, exp_log (by positivity), one_div]
  let M := 1 + ∑ j ∈ Finset.range J,
    exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)) * ((j : ℝ) + 1) ^ 4
  have hM : 1 ≤ M := by
    have hs : 0 ≤ ∑ j ∈ Finset.range J,
        exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)) * ((j : ℝ) + 1) ^ 4 :=
      Finset.sum_nonneg (fun j _hj => by positivity)
    dsimp only [M]
    linarith only [hs]
  refine ⟨M, by linarith only [hM], ?_⟩
  intro j
  by_cases hj : J ≤ j
  · exact (htail j hj).trans (by
      apply div_le_div_of_nonneg_right hM
      positivity)
  · apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((j : ℝ) + 1) ^ 4)).mpr
    have hs := Finset.single_le_sum
      (fun i (_hi : i ∈ Finset.range J) => show
        0 ≤ exp (-c * (log ((i : ℝ) + 1)) ^ (1 + η)) * ((i : ℝ) + 1) ^ 4 by positivity)
      (Finset.mem_range.mpr (by omega : j < J))
    dsimp only [M]
    linarith only [hs]
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1.H2 := by
  intro c η hc hη
  exact m1_log_decay c η hc hη
