import OMAStatements.S_mo_334027
open OMA.S_mo_334027
open MeasureTheory Set
namespace OMAAux_S_mo_334027
open MeasureTheory Set
theorem main_aux : ¬ (∀ (N : Set ℝ), IsOpen N → ∀ (c : ℝ) (v : ℝ → ℝ),
    IntegrableOn v (Icc 0 1) →
    (∀ᵐ x ∂volume.restrict (Icc 0 1), rep c v x ∈ N) →
    rep c v 0 ∈ N ∧ rep c v 1 ∈ N) := by
  intro h
  have h0 : ∀ x : ℝ, rep 0 (fun _ => (1:ℝ)) x = x := by
    intro x
    simp [rep]
  have h1 := h {0}ᶜ isOpen_compl_singleton 0 (fun _ => (1:ℝ)) (integrableOn_const (by simp)) ?_
  · apply h1.1
    rw [h0]
    rfl
  · refine ae_restrict_of_ae ?_
    have : ∀ᵐ x : ℝ ∂volume, x ≠ (0:ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [this] with x hx
    rw [h0]
    exact hx
end OMAAux_S_mo_334027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334027.main) := by exact @OMAAux_S_mo_334027.main_aux
