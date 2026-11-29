import OMAReductions.R_Erdos813_erdos_813_variants_upper_R1
import Mathlib

open Erdos813 in
theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_upper_R1.H1 := by
  unfold OMA.R_Erdos813_erdos_813_variants_upper_R1.H1
  rintro ⟨q, hq, C, hC, hyp⟩
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  refine ⟨1 / (q : ℝ), by positivity, ?_⟩
  apply Asymptotics.IsBigO.of_bound ((C : ℝ) ^ (1 / (2 * (q : ℝ))))
  rw [Filter.eventually_atTop]
  refine ⟨7, fun n hn => ?_⟩
  obtain ⟨G, hG, k, hk, hfree⟩ := hyp n hn
  have hle : Erdos813.h n ≤ k := by
    have h1 : Erdos813.h n ≤ G.cliqueNum := Nat.sInf_le ⟨G, hG, rfl⟩
    have h2 : G.cliqueNum ≤ k := by
      obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      by_contra hlt
      rw [not_le] at hlt
      exact (hfree.mono (by omega : k + 1 ≤ G.cliqueNum)) s hs
    exact le_trans h1 h2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
  have hkR : ((k : ℝ)) ^ (2 * q) ≤ (C : ℝ) * (n : ℝ) ^ (q - 2) := by exact_mod_cast hk
  have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have step : (k : ℝ) ≤ ((C : ℝ) * (n : ℝ) ^ (q - 2)) ^ (1 / (2 * (q : ℝ))) := by
    have := Real.rpow_le_rpow (by positivity) hkR
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (q : ℝ)))
    have e : (((k : ℝ)) ^ (2 * q)) ^ (1 / (2 * (q : ℝ))) = (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0]
      push_cast
      rw [mul_one_div_cancel h2q.ne', Real.rpow_one]
    rwa [e] at this
  have e2 : ((C : ℝ) * (n : ℝ) ^ (q - 2)) ^ (1 / (2 * (q : ℝ))) =
      (C : ℝ) ^ (1 / (2 * (q : ℝ))) * (n : ℝ) ^ (1 / 2 - 1 / (q : ℝ)) := by
    rw [Real.mul_rpow (Nat.cast_nonneg C) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hn0]
    congr 2
    rw [Nat.cast_sub (by omega : 2 ≤ q)]
    push_cast
    field_simp
  calc ((Erdos813.h n : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    _ ≤ _ := step
    _ = _ := e2
