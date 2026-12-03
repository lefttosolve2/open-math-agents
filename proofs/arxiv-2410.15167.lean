import OMAStatements.S_arxiv_2410_15167
import Mathlib

open OMA.S_arxiv_2410_15167

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bDual aDual trSR trAS _ _ hb ha
  refine ⟨b.smulTower a, fun i => ?_, fun i j => ?_⟩
  · simp [Module.Basis.smulTower_apply, Algebra.smul_def]
  · simp only [Module.Basis.smulTower_apply, Algebra.smul_def]
    have hmul : (algebraMap S A (b i.1) * a i.2) * (algebraMap S A (bDual j.1) * aDual j.2) =
        (b i.1 * bDual j.1) • (a i.2 * aDual j.2) := by
      rw [Algebra.smul_def, map_mul]
      ring
    rw [hmul, LinearMap.map_smul, smul_eq_mul, ha i.2 j.2]
    by_cases h2 : i.2 = j.2
    · rw [if_pos h2, mul_one, hb i.1 j.1]
      by_cases h1 : i.1 = j.1
      · have hij : i = j := Prod.ext h1 h2
        simp [h1, hij]
      · have hij : i ≠ j := fun h => h1 (congr_arg Prod.fst h)
        simp [h1, hij]
    · have hij : i ≠ j := fun h => h2 (congr_arg Prod.snd h)
      rw [if_neg h2, mul_zero, map_zero, if_neg hij]
