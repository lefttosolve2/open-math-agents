import OMAStatements.S_mse_2496531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2496531.main := by
  rintro X _ a ⟨L1, h1⟩ ⟨L2, h2⟩ ⟨L3, h3⟩
  have s2 : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun c hc => by show b ≤ 2 * c; omega⟩
  have s3 : Filter.Tendsto (fun n : ℕ => 3 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun c hc => by show b ≤ 3 * c; omega⟩
  have s3' : Filter.Tendsto (fun n : ℕ => 3 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun c hc => by show b ≤ 3 * c + 1; omega⟩
  have s2' : Filter.Tendsto (fun n : ℕ => 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun c hc => by show b ≤ 2 * c + 1; omega⟩
  have e1 : Filter.Tendsto (fun n => a (6 * n)) Filter.atTop (nhds L1) := by
    refine (h1.comp s3).congr (fun n => ?_)
    simp only [Function.comp_apply]
    congr 1
    ring
  have e3 : Filter.Tendsto (fun n => a (6 * n)) Filter.atTop (nhds L3) := by
    refine (h3.comp s2).congr (fun n => ?_)
    simp only [Function.comp_apply]
    congr 1
    ring
  have o2 : Filter.Tendsto (fun n => a (6 * n + 3)) Filter.atTop (nhds L2) := by
    refine (h2.comp s3').congr (fun n => ?_)
    simp only [Function.comp_apply]
    congr 1
    ring
  have o3 : Filter.Tendsto (fun n => a (6 * n + 3)) Filter.atTop (nhds L3) := by
    refine (h3.comp s2').congr (fun n => ?_)
    simp only [Function.comp_apply]
    congr 1
    ring
  have hL1 : L1 = L3 := tendsto_nhds_unique e1 e3
  have hL2 : L2 = L3 := tendsto_nhds_unique o2 o3
  rw [hL1] at h1
  rw [hL2] at h2
  refine ⟨L3, ?_⟩
  rw [Metric.tendsto_atTop] at h1 h2 ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε
  refine ⟨2 * N1 + 2 * N2 + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact hN1 m (by omega)
  · exact hN2 m (by omega)
