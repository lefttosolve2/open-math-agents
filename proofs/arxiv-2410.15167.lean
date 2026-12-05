import OMAStatements.S_arxiv_2410_15167
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bDual aDual trSR trAS _ _ hb ha
  refine ⟨b.smulTower a, ?_, ?_⟩
  · intro i
    rw [Module.Basis.smulTower_apply, Algebra.smul_def]
  · rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    have key : (b.smulTower a) (i1, i2) * (algebraMap S A (bDual j1) * aDual j2)
        = (b i1 * bDual j1) • (a i2 * aDual j2) := by
      rw [Module.Basis.smulTower_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    show trSR (trAS ((b.smulTower a) (i1, i2) * (algebraMap S A (bDual j1) * aDual j2))) = _
    rw [key, map_smul, ha, smul_eq_mul]
    by_cases h2 : i2 = j2
    · subst h2
      by_cases h1 : i1 = j1
      · subst h1
        simp [hb]
      · simp [hb, h1]
    · simp [h2]
