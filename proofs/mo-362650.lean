import OMAStatements.S_mo_362650
import Mathlib

-- Problem: principal ideals in Banach lattices (MathOverflow 362650)
-- Both claims fail for every nonempty bounded open set. Points of Ω come arbitrarily close to
-- the frontier (or u = 0 if the frontier is empty), so {x ∈ Ω | u x < ε} is a nonempty open set,
-- of positive measure. The constant 1 is in L^∞(Ω) but is not a.e. dominated by c u² or c u.

namespace OMA.P362650

open MeasureTheory OMA.S_mo_362650

theorem near {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (hne : Ω.Nonempty) (ε : ℝ)
    (hε : 0 < ε) : ∃ x ∈ Ω, u Ω x < ε := by
  rcases (frontier Ω).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    simp [u, h, hε]
  · obtain ⟨b, hb, hyb⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hy) ε hε
    refine ⟨b, hb, ?_⟩
    calc u Ω b ≤ dist b y := Metric.infDist_le_dist_of_mem hy
      _ = dist y b := dist_comm _ _
      _ < ε := hyb

theorem not_ae {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen Ω) (hne : Ω.Nonempty)
    (Q : EuclideanSpace ℝ (Fin n) → Prop) (ε : ℝ) (hε : 0 < ε)
    (hQ : ∀ x ∈ Ω, u Ω x < ε → ¬ Q x) : ¬ ∀ᵐ x ∂(volume.restrict Ω), Q x := by
  intro h
  set W := Ω ∩ {x | u Ω x < ε}
  have hWo : IsOpen W :=
    hO.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  obtain ⟨x, hx, hxu⟩ := near Ω hne ε hε
  have hWpos : 0 < volume W := hWo.measure_pos volume ⟨x, hx, hxu⟩
  rw [ae_iff] at h
  have hsub : W ⊆ {x | ¬ Q x} := fun y hy => hQ y hy.1 hy.2
  have h0 : volume.restrict Ω W = 0 := measure_mono_null hsub h
  rw [Measure.restrict_apply hWo.measurableSet, Set.inter_eq_left.2 Set.inter_subset_left] at h0
  exact hWpos.ne' h0

end OMA.P362650

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362650.main) := by
  rintro ⟨n, Ω, hO, hB, hne, h⟩
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Ω) := by
    have : MeasureTheory.volume Ω < ⊤ := hB.measure_lt_top
    exact ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact this⟩
  rcases h with ⟨p, hp1, hptop, hL⟩ | hC
  · have h1 := (hL (fun _ => 1)).2 (MeasureTheory.memLp_top_const 1)
    obtain ⟨c, hc, hae⟩ := h1.2
    apply OMA.P362650.not_ae Ω hO hne _ (1 / (c + 1)) (by positivity) _ hae
    intro x _ hx hle
    have hu0 : 0 ≤ OMA.S_mo_362650.u Ω x := Metric.infDist_nonneg
    simp only [abs_one] at hle
    have hc1 : 0 < c + 1 := by linarith
    have h2 : OMA.S_mo_362650.u Ω x * (c + 1) < 1 := by
      rw [lt_div_iff₀ hc1] at hx; linarith
    nlinarith [mul_nonneg hc hu0, mul_nonneg (mul_nonneg hc hu0) hu0]
  · obtain ⟨f, _, _, ⟨c, hc, hdom⟩, hae⟩ := (hC (fun _ => 1)).1 (MeasureTheory.memLp_top_const 1)
    have hmem : ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), x ∈ Ω :=
      MeasureTheory.ae_restrict_mem hO.measurableSet
    have hQ : ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), 1 ≤ c * OMA.S_mo_362650.u Ω x := by
      filter_upwards [hae, hmem] with x hx hxm
      have := hdom x hxm
      rw [← hx] at this
      simpa using this
    apply OMA.P362650.not_ae Ω hO hne _ (1 / (c + 1)) (by positivity) _ hQ
    intro x _ hx hle
    have hu0 : 0 ≤ OMA.S_mo_362650.u Ω x := Metric.infDist_nonneg
    have hc1 : 0 < c + 1 := by linarith
    have h2 : OMA.S_mo_362650.u Ω x * (c + 1) < 1 := by
      rw [lt_div_iff₀ hc1] at hx; linarith
    nlinarith [mul_nonneg hc hu0]
