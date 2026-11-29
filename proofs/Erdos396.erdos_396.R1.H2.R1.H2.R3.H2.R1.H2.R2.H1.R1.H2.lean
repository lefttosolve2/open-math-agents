import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1
import Mathlib

open Finset Filter

namespace OMAA6dePiSmall

theorem card_le (N : ℕ) [DecidablePred Nat.Prime] :
    ((range N).filter Nat.Prime).card ≤ Nat.primeCounting N := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter, Finset.mem_range] at hx
  rw [Nat.mem_primesLE]
  exact ⟨by omega, hx.2⟩

theorem main : ∀ c : ℕ, 1 ≤ c → ∃ L₀ : ℕ, ∀ N ≥ L₀,
    54 * c * ((range N).filter Nat.Prime).card ≤ N := by
  intro c _
  have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 : ∀ᶠ x : ℝ in atTop, (54 * c : ℝ) * (Real.log 4 + 1) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (eventually_ge_atTop (2 : ℝ))))
  refine ⟨⌈X⌉₊, fun N hN => ?_⟩
  have hNX : X ≤ (N : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hN)
  obtain ⟨hpi, hlog, h2le⟩ := hX N hNX
  rw [Nat.floor_natCast] at hpi
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogpos : 0 < Real.log N := by
    have : (0:ℝ) < 54 * c * (Real.log 4 + 1) := by positivity
    linarith
  have hN0 : (0:ℝ) ≤ N := by positivity
  have key : (54 * c : ℝ) * (Nat.primeCounting N : ℝ) ≤ N := by
    calc (54 * c : ℝ) * (Nat.primeCounting N : ℝ)
        ≤ (54 * c : ℝ) * ((Real.log 4 + 1) * N / Real.log N) := by gcongr
      _ = (54 * c * (Real.log 4 + 1)) * N / Real.log N := by ring
      _ ≤ N := by
          rw [div_le_iff₀ hlogpos]
          nlinarith
  have hc := card_le N
  have key' : 54 * c * Nat.primeCounting N ≤ N := by exact_mod_cast key
  exact (Nat.mul_le_mul_left _ hc).trans key'

end OMAA6dePiSmall

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H2 := OMAA6dePiSmall.main
