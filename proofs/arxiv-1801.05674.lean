import OMAStatements.S_arxiv_1801_05674
import Mathlib

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_05674.main) := by
  intro h
  have h1 := h ℚ ℚ ⟨inferInstance, inferInstance⟩
  have hj : Ring.jacobson ℚ = ⊥ := by
    exact IsSemisimpleModule.jacobson_eq_bot ℚ ℚ
  have hz : CategoryTheory.Limits.IsZero (ModuleCat.of ℚ (↥(Ring.jacobson ℚ))) := by
    have : Subsingleton (Ring.jacobson ℚ) := ⟨fun a b => Subtype.ext (by
      have ha : (a : ℚ) = 0 := by simpa [hj] using a.2
      have hb : (b : ℚ) = 0 := by simpa [hj] using b.2
      rw [ha, hb])⟩
    exact ModuleCat.isZero_of_subsingleton _
  rw [(CategoryTheory.injectiveDimension_eq_bot_iff _).mpr hz] at h1
  have h2 : projectiveDimension (ModuleCat.of ℚ ℚ) ≤ OMA.S_arxiv_1801_05674.leftGlobalDimension ℚ :=
    le_iSup (fun M : ModuleCat.{0} ℚ => projectiveDimension M) (ModuleCat.of ℚ ℚ)
  rw [ModuleCat.projectiveDimension_eq_zero_of_projective, ← h1] at h2
  exact absurd h2 (by simp)
