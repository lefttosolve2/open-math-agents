import OMAStatements.S_mo_64417
import Mathlib

namespace OMA.X_mo_64417
open OMA.S_mo_64417
open scoped InnerProductSpace

theorem seg_front (S : Set ℂ) (a b : ℂ) (ha : a ∈ S) (hb : b ∉ S) :
    (segment ℝ a b ∩ frontier S).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : segment ℝ a b ⊆ interior S ∪ (closure S)ᶜ := by
    intro z hz
    by_cases h1 : z ∈ interior S
    · exact Or.inl h1
    · right
      intro h2
      have : z ∈ frontier S := ⟨h2, h1⟩
      have : z ∈ segment ℝ a b ∩ frontier S := ⟨hz, this⟩
      rw [hne] at this
      exact this
  obtain ⟨z, hz, hz1, hz2⟩ := (convex_segment a b).isPreconnected (interior S) (closure S)ᶜ
    isOpen_interior isClosed_closure.isOpen_compl hsub
    ⟨a, left_mem_segment ℝ a b, (hsub (left_mem_segment ℝ a b)).resolve_right
      (fun h => h (subset_closure ha))⟩
    ⟨b, right_mem_segment ℝ a b, (hsub (right_mem_segment ℝ a b)).resolve_left
      (fun h => hb (interior_subset h))⟩
  exact hz2 (interior_subset_closure hz1)

theorem keyB (S : Set ℂ) (lam : ℂ) (R : ℝ) (hl : lam ∈ S) (hS : ∀ z ∈ S, ‖z‖ ≤ R) :
    Metric.infDist lam (frontier S) ≤ R - ‖lam‖ := by
  have hlR : ‖lam‖ ≤ R := hS lam hl
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨w, hw1, hw2⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ lam = (‖lam‖ : ℂ) * w := by
    by_cases h : lam = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · refine ⟨lam / (‖lam‖ : ℂ), ?_, ?_⟩
      · rw [norm_div]; simp [h]
      · have : (‖lam‖ : ℂ) ≠ 0 := by simp [h]
        field_simp
  set t : ℝ := R - ‖lam‖ + δ
  have ht : 0 ≤ t := by simp only [t]; linarith
  set q : ℂ := lam + (t : ℂ) * w
  have hqn : ‖q‖ = ‖lam‖ + t := by
    have : q = ((‖lam‖ + t : ℝ) : ℂ) * w := by
      simp only [q]; nth_rewrite 1 [hw2]; push_cast; ring
    rw [this, norm_mul, hw1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have hq : q ∉ S := by
    intro h
    have := hS q h
    rw [hqn] at this
    simp only [t] at this
    linarith
  obtain ⟨f, hf1, hf2⟩ := seg_front S lam q hl hq
  rw [segment_eq_image'] at hf1
  obtain ⟨s, hs, rfl⟩ := hf1
  calc Metric.infDist lam (frontier S) ≤ dist lam (lam + s • (q - lam)) :=
        Metric.infDist_le_dist_of_mem hf2
    _ = s * t := by
        rw [dist_eq_norm]
        simp only [q, add_sub_cancel_left, sub_add_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hs.1, norm_mul, hw1, Complex.norm_real, abs_of_nonneg ht]
        ring
    _ ≤ 1 * t := by gcongr; exact hs.2
    _ = R - ‖lam‖ + δ := by simp [t]

theorem sol : ∀ (n : ℕ) (A : Space n →L[ℂ] Space n) (eigenvalue : ℂ),
    (∃ x : Space n, x ≠ 0 ∧ A x = eigenvalue • x) →
    Metric.infDist eigenvalue (frontier (numericalRange A)) ≤ ‖A‖ - ‖eigenvalue‖ := by
  intro n A lam ⟨x, hx0, hx⟩
  apply keyB
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    set u : Space n := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu : ‖u‖ = 1 := by
      simp only [u]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hx0))]
      field_simp
    have hAu : A u = lam • u := by
      simp only [u]; rw [map_smul, hx, smul_comm]
    refine ⟨u, hu, ?_⟩
    rw [hAu, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  · rintro z ⟨y, hy, rfl⟩
    calc ‖⟪y, A y⟫_ℂ‖ ≤ ‖y‖ * ‖A y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖A‖ * ‖y‖) := by gcongr; exact A.le_opNorm y
      _ = ‖A‖ := by rw [hy]; ring

end OMA.X_mo_64417

theorem OMA.solution : type_of% @OMA.S_mo_64417.main := OMA.X_mo_64417.sol
