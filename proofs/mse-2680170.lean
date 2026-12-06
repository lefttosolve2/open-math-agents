import OMAStatements.S_mse_2680170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2680170.main := by
  intro X _ x a b c ha hb hc
  have m2 : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) Filter.tendsto_id
  have m3 : Filter.Tendsto (fun n : ℕ => 3 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => show n ≤ 3 * n by omega) Filter.tendsto_id
  have m21 : Filter.Tendsto (fun n : ℕ => 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) Filter.tendsto_id
  have m31 : Filter.Tendsto (fun n : ℕ => 3 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => show n ≤ 3 * n + 1 by omega) Filter.tendsto_id
  have hac : a = c := by
    have h1 := ha.comp m3
    have h2 := (hc.comp m2).congr (fun n => by
      show x (3 * (2 * n)) = x (2 * (3 * n))
      rw [show 3 * (2 * n) = 2 * (3 * n) by ring])
    exact tendsto_nhds_unique h1 h2
  have hbc : b = c := by
    have h1 := hb.comp m31
    have h2 := (hc.comp m21).congr (fun n => by
      show x (3 * (2 * n + 1)) = x (2 * (3 * n + 1) + 1)
      rw [show 3 * (2 * n + 1) = 2 * (3 * n + 1) + 1 by ring])
    exact tendsto_nhds_unique h1 h2
  rw [hac] at ha
  rw [hbc] at hb
  refine ⟨c, ?_⟩
  rw [Metric.tendsto_atTop] at ha hb ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := ha ε hε
  obtain ⟨N2, hN2⟩ := hb ε hε
  refine ⟨2 * N1 + 2 * N2 + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)
