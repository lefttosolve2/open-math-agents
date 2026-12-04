import OMAStatements.S_mo_322350
import Mathlib

lemma OMA.proj_C_subsingleton (L M : Projectivization ℂ ℂ) : L = M := by
  induction L using Projectivization.ind with
  | h v hv =>
    induction M using Projectivization.ind with
    | h w hw =>
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨v / w, by rw [smul_eq_mul, div_mul_cancel₀ _ hw]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322350.main) := by
  intro h
  have key := (h Unit ℂ (⊤ : Subgroup Unit) (1 : (⊤ : Subgroup Unit) →* (ℂ ≃ₗ[ℂ] ℂ))).mp
    (by
      intro a b L M
      exact ⟨b * a⁻¹, 1, by simp, OMA.proj_C_subsingleton _ _⟩)
  obtain ⟨k, hk⟩ := key 0 1
  simp at hk
