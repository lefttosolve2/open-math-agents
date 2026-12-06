import OMAStatements.S_mo_397788
import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem OMA.mo397788.bdd (b c : ℕ → ℝ≥0∞) (B : ℝ≥0∞) (hB : B ≠ ⊤) (hb : ∀ n, b n ≠ ⊤)
    (hle : ∀ n, b n ≤ c n + B) (hc : Tendsto c atTop (𝓝 0)) :
    ∃ C : ℝ≥0, ∀ n, b n ≤ C := by
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hc) 1 one_pos
  set T : ℝ≥0∞ := (∑ k ∈ Finset.range N, b k) + 1 + B with hT
  have hTt : T ≠ ⊤ := by
    rw [hT]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ENNReal.one_ne_top⟩, hB⟩
    exact ENNReal.sum_ne_top.mpr (fun k _ => hb k)
  refine ⟨T.toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal hTt]
  rcases lt_or_ge n N with h | h
  · calc b n ≤ ∑ k ∈ Finset.range N, b k :=
          Finset.single_le_sum (f := b) (fun _ _ => bot_le) (Finset.mem_range.mpr h)
      _ ≤ T := by rw [hT, add_assoc]; exact le_self_add
  · calc b n ≤ c n + B := hle n
      _ ≤ 1 + B := by gcongr; exact hN n h
      _ ≤ T := by rw [hT, add_assoc]; exact le_add_self

theorem OMA.solution : type_of% @OMA.S_mo_397788.main := by
  intro Ω m0 μ _ ℱ X p hp hpt hsub hmem
  constructor
  · rintro ⟨Y, hY, hconv⟩
    refine ⟨fun k => (hmem k).1, unifIntegrable_of_tendsto_Lp hp hpt hmem hY hconv, ?_⟩
    refine OMA.mo397788.bdd (fun k => eLpNorm (X k) p μ) (fun k => eLpNorm (X k - Y) p μ)
      (eLpNorm Y p μ) hY.2.ne (fun k => (hmem k).2.ne) (fun k => ?_) hconv
    have : X k = (X k - Y) + Y := by abel
    calc eLpNorm (X k) p μ = eLpNorm ((X k - Y) + Y) p μ := by rw [← this]
      _ ≤ eLpNorm (X k - Y) p μ + eLpNorm Y p μ :=
        eLpNorm_add_le ((hmem k).1.sub hY.1) hY.1 hp
  · intro hUI
    obtain ⟨C, hC⟩ := hUI.2.2
    have h1 : ∀ n, eLpNorm (X n) 1 μ ≤ C := fun n =>
      (eLpNorm_le_eLpNorm_of_exponent_le hp (hUI.1 n)).trans (hC n)
    have hae := hsub.ae_tendsto_limitProcess h1
    have hY : MemLp (ℱ.limitProcess X μ) p μ := hUI.memLp_of_ae_tendsto hae
    exact ⟨ℱ.limitProcess X μ, hY,
      tendsto_Lp_finite_of_tendsto_ae hp hpt hUI.1 hY hUI.2.1 hae⟩
