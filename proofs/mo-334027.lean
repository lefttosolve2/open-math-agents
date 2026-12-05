import OMAStatements.S_mo_334027
import Mathlib

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334027.main) := by
  intro h
  have hint : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) :=
    continuous_const.integrableOn_Icc
  have hae : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 1),
      OMA.S_mo_334027.rep 0 (fun _ => 1) x ∈ ({0}ᶜ : Set ℝ) := by
    apply ae_restrict_of_ae
    have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0] with x hx
    simpa [OMA.S_mo_334027.rep] using hx
  have h1 := (h {0}ᶜ isOpen_compl_singleton 0 (fun _ => 1) hint hae).1
  simp [OMA.S_mo_334027.rep] at h1
