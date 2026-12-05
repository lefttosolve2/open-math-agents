import OMAStatements.S_arxiv_2410_15167
import Mathlib

/-!
Take the tower basis c = b.smulTower a, so c (i, k) = b i • a k. Then
c i * (bDual j.1 * aDual j.2) = (b i.1 * bDual j.1) • (a i.2 * aDual j.2), and S-linearity of
trAS followed by the two duality hypotheses gives the Kronecker delta on pairs.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bDual aDual trSR trAS _ _ hb ha
  refine ⟨b.smulTower a, fun i => ?_, fun i j => ?_⟩
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
  · have h1 : b.smulTower a i * (algebraMap S A (bDual j.1) * aDual j.2)
        = (b i.1 * bDual j.1) • (a i.2 * aDual j.2) := by
      rw [Module.Basis.smulTower_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    rw [h1, map_smul, ha, smul_eq_mul]
    by_cases h₂ : i.2 = j.2
    · rw [if_pos h₂, mul_one, hb]
      by_cases h₁ : i.1 = j.1
      · rw [if_pos h₁, if_pos (Prod.ext_iff.mpr ⟨h₁, h₂⟩)]
      · rw [if_neg h₁, if_neg (fun h => h₁ (Prod.ext_iff.mp h).1)]
    · rw [if_neg h₂, mul_zero, map_zero, if_neg (fun h => h₂ (Prod.ext_iff.mp h).2)]
