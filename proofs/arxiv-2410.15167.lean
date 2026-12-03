import OMAStatements.S_arxiv_2410_15167
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bDual aDual trSR trAS _ _ h1 h2
  refine ⟨b.smulTower a, fun i => ?_, fun i j => ?_⟩
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
  · obtain ⟨i1, k1⟩ := i
    obtain ⟨j1, k2⟩ := j
    rw [Module.Basis.smulTower_apply, Algebra.smul_def]
    have e : algebraMap S A (b i1) * a k1 * (algebraMap S A (bDual j1) * aDual k2)
        = (b i1 * bDual j1) • (a k1 * aDual k2) := by
      rw [Algebra.smul_def, map_mul]; ring
    rw [e, map_smul, h2, smul_eq_mul]
    by_cases hk : k1 = k2
    · subst hk
      simp only [if_true, mul_one, h1]
      by_cases hi : i1 = j1
      · subst hi; simp
      · simp [hi]
    · simp [hk]
