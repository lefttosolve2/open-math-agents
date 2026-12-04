import OMAStatements.S_mo_117540
open OMA.S_mo_117540
namespace OMAAux_S_mo_117540

theorem main_aux : ¬ (∃ P : C(ℝ, ℝ) → Prop,
    (∀ (f : C(ℝ, ℝ)) (h : ℝ ≃ₜ ℝ), P ((⟨h, h.continuous⟩ : C(ℝ, ℝ)).comp f) ↔ P f) ∧
    (∀ f : C(ℝ, ℝ), ContDiff ℝ ⊤ f → (P f ↔ ∀ x : ℝ, deriv f x ≠ 0))) := by
  rintro ⟨P, hinv, hsm⟩
  have surj : Function.Surjective (fun y : ℝ => y^3) := by
    intro z
    rcases le_total 0 z with hz | hz
    · exact ⟨z ^ ((3:ℕ):ℝ)⁻¹, Real.rpow_inv_natCast_pow hz (by norm_num)⟩
    · refine ⟨-((-z) ^ ((3:ℕ):ℝ)⁻¹), ?_⟩
      have h3 := Real.rpow_inv_natCast_pow (neg_nonneg.mpr hz) (n := 3) (by norm_num)
      show (-((-z) ^ ((3:ℕ):ℝ)⁻¹))^3 = z
      rw [Odd.neg_pow (by decide), h3, neg_neg]
  let h : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective (fun y : ℝ => y^3)
    (Odd.strictMono_pow (by decide : Odd 3)) surj).toHomeomorph
  have e1 := hinv (ContinuousMap.id ℝ) h
  have idP : P (ContinuousMap.id ℝ) := by
    refine (hsm _ contDiff_id).mpr (fun x => ?_)
    simp
  have smooth : ContDiff ℝ ⊤ ((⟨h, h.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ)) := by
    show ContDiff ℝ ⊤ (fun x : ℝ => x^3)
    exact contDiff_id.pow 3
  have h0 := (hsm _ smooth).mp (e1.mpr idP) 0
  apply h0
  show deriv (fun x : ℝ => x^3) 0 = 0
  simp
end OMAAux_S_mo_117540

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by exact @OMAAux_S_mo_117540.main_aux
