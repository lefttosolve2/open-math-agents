import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1
import Mathlib
namespace OMAProof85914H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1.H1 := by
  intro T L hL
  classical
  let F : ℝ × ℝ → Finset (ℝ × ℝ) := fun l => T.filter (fun q => q.2 = l.1 * q.1 + l.2 ∧
    (T.filter (fun r => r.1 = q.1)).card = 3)
  have hex : ∀ l ∈ L, ∃ q ∈ F l, ∃ r ∈ F l, q.1 < r.1 := by
    intro l hl
    obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.mp (hL l hl).2
    have hq' := (Finset.mem_filter.mp hq).2.1
    have hr' := (Finset.mem_filter.mp hr).2.1
    have hx : q.1 ≠ r.1 := by
      intro h; apply hqr; apply Prod.ext h; rw [hq', hr', h]
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨q, hq, r, hr, h⟩
    · exact ⟨r, hr, q, hq, h⟩
  let e : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun l =>
    if h : ∃ q ∈ F l, ∃ r ∈ F l, q.1 < r.1 then (h.choose, h.choose_spec.2.choose) else (0, 0)
  have he : ∀ l ∈ L, (e l).1 ∈ F l ∧ (e l).2 ∈ F l ∧ (e l).1.1 < (e l).2.1 := by
    intro l hl
    have h := hex l hl
    simp only [e, dif_pos h]
    exact ⟨h.choose_spec.1, h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2⟩
  have hinj : Set.InjOn e (L : Set (ℝ × ℝ)) := by
    intro l hl l' hl' h
    obtain ⟨h1, h2, h3⟩ := he l hl
    obtain ⟨h1', h2', -⟩ := he l' hl'
    have a1 := (Finset.mem_filter.mp h1).2.1
    have a2 := (Finset.mem_filter.mp h2).2.1
    have b1 := (Finset.mem_filter.mp h1').2.1
    have b2 := (Finset.mem_filter.mp h2').2.1
    rw [h] at a1 a2
    have hne : (e l').1.1 - (e l').2.1 ≠ 0 := by rw [← h]; linarith
    have hs : l.1 = l'.1 := by
      have : (l.1 - l'.1) * ((e l').1.1 - (e l').2.1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 hne
    have hi : l.2 = l'.2 := by rw [hs] at a1; linarith
    exact Prod.ext hs hi
  refine ⟨L.image e, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2, -⟩ := he l hl
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
  · rw [Finset.card_image_of_injOn hinj]
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2, h3⟩ := he l hl
    refine ⟨h3, (Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2, l.1, l.2,
      (Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1, (hL l hl).1⟩

end OMAProof85914H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1.H1 := OMAProof85914H1.main
