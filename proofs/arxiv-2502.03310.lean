import OMAStatements.S_arxiv_2502_03310
import Mathlib.Tactic.Group

namespace OMA.P_arxiv_2502_03310

open OMA.S_arxiv_2502_03310

theorem solution : type_of% @OMA.S_arxiv_2502_03310.main := by
  intro G _ σ hσ H hH
  let descend : G ⧸ H → G ⧸ H :=
    Quotient.lift (fun g : G => (QuotientGroup.mk (σ g) : G ⧸ H)) fun a b hab => by
      change QuotientGroup.leftRel H a b at hab
      rw [QuotientGroup.leftRel_apply] at hab
      apply Quotient.sound
      change QuotientGroup.leftRel H (σ a) (σ b)
      rw [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
      exact hH _ hab
  let includeFixed : fixedSubgroup σ ⧸ H.comap (fixedSubgroup σ).subtype → G ⧸ H :=
    Quotient.lift (fun g : fixedSubgroup σ => (QuotientGroup.mk (g : G) : G ⧸ H)) fun a b hab => by
      change QuotientGroup.leftRel (H.comap (fixedSubgroup σ).subtype) a b at hab
      rw [QuotientGroup.leftRel_apply] at hab
      apply Quotient.sound
      change QuotientGroup.leftRel H (a : G) (b : G)
      rw [QuotientGroup.leftRel_apply]
      exact hab
  refine ⟨descend, includeFixed, fun _ => rfl, ?_, fun _ => rfl, ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h g =>
      change QuotientGroup.mk (σ (σ g)) = (QuotientGroup.mk g : G ⧸ H)
      rw [hσ g]
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h g₁ =>
      induction q₂ using Quotient.inductionOn with
      | h g₂ =>
        change (QuotientGroup.mk (g₁ : G) : G ⧸ H) = QuotientGroup.mk (g₂ : G) at hq
        apply Quotient.sound
        change QuotientGroup.leftRel (H.comap (fixedSubgroup σ).subtype) g₁ g₂
        rw [QuotientGroup.leftRel_apply]
        have hmem : (g₁ : G)⁻¹ * (g₂ : G) ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
        exact hmem
  · constructor
    · intro hrange
      ext x
      constructor
      · rintro ⟨h, hhH, rfl⟩
        exact ⟨H.mul_mem (H.inv_mem hhH) (hH h hhH), ⟨h, rfl⟩⟩
      · rintro ⟨hxH, g, rfl⟩
        have hfix_q : descend (QuotientGroup.mk g) = QuotientGroup.mk g := by
          change (QuotientGroup.mk (σ g) : G ⧸ H) = QuotientGroup.mk g
          symm
          apply Quotient.sound
          change QuotientGroup.leftRel H g (σ g)
          rw [QuotientGroup.leftRel_apply]
          exact hxH
        have hmem : (QuotientGroup.mk g : G ⧸ H) ∈ Set.range includeFixed := by
          rw [hrange]; exact hfix_q
        obtain ⟨q, hq⟩ := hmem
        induction q using Quotient.inductionOn with
        | h f =>
          change (QuotientGroup.mk (f : G) : G ⧸ H) = QuotientGroup.mk g at hq
          have hf_eq : (f : G)⁻¹ * g ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
          refine ⟨(f : G)⁻¹ * g, hf_eq, ?_⟩
          dsimp only [coboundary]
          have hσf : σ (f : G) = (f : G) := f.property
          rw [mul_inv_rev, inv_inv, map_mul, map_inv, hσf]
          group
    · intro hcob
      ext q
      induction q using Quotient.inductionOn with
      | h g =>
        constructor
        · rintro ⟨q', hq'⟩
          rw [← hq']
          induction q' using Quotient.inductionOn with
          | h f =>
            change (QuotientGroup.mk (σ (f : G)) : G ⧸ H) = QuotientGroup.mk (f : G)
            rw [f.property]
        · intro hfix
          change (QuotientGroup.mk (σ g) : G ⧸ H) = QuotientGroup.mk g at hfix
          have hgH : coboundary σ g ∈ H :=
            QuotientGroup.leftRel_apply.mp (Quotient.exact hfix.symm)
          have hmem : coboundary σ g ∈ coboundary σ '' (H : Set G) := by
            rw [hcob]
            exact ⟨hgH, ⟨g, rfl⟩⟩
          obtain ⟨h, hhH, hheq⟩ := hmem
          have hfix_gh : g * h⁻¹ ∈ fixedSubgroup σ := by
            change σ (g * h⁻¹) = g * h⁻¹
            dsimp only [coboundary] at hheq
            rw [map_mul, map_inv]
            have h1 : g * (h⁻¹ * σ h) = g * (g⁻¹ * σ g) := congrArg (g * ·) hheq
            rw [mul_inv_cancel_left] at h1
            calc σ g * (σ h)⁻¹
                = (g * (h⁻¹ * σ h)) * (σ h)⁻¹ := by rw [h1]
              _ = g * h⁻¹ := by group
          refine ⟨QuotientGroup.mk ⟨g * h⁻¹, hfix_gh⟩, ?_⟩
          change (QuotientGroup.mk (g * h⁻¹) : G ⧸ H) = QuotientGroup.mk g
          apply Quotient.sound
          change QuotientGroup.leftRel H (g * h⁻¹) g
          rw [QuotientGroup.leftRel_apply]
          have : (g * h⁻¹)⁻¹ * g = h := by group
          rw [this]
          exact hhH

end OMA.P_arxiv_2502_03310

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310.main :=
  OMA.P_arxiv_2502_03310.solution
