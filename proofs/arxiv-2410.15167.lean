import OMAStatements.S_arxiv_2410_15167

namespace OMA.P_arxiv_2410_15167

open OMA.S_arxiv_2410_15167

theorem solution : ∀ {R S A ι κ : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    (b : Module.Basis ι R S) (a : Module.Basis κ S A)
    (bDual : ι → S) (aDual : κ → A)
    (trSR : S →ₗ[R] R) (trAS : A →ₗ[S] S) [DecidableEq ι] [DecidableEq κ],
    (∀ i j, trSR (b i * bDual j) = if i = j then 1 else 0) →
    (∀ i j, trAS (a i * aDual j) = if i = j then 1 else 0) →
    ∃ c : Module.Basis (ι × κ) R A,
      (∀ i, c i = algebraMap S A (b i.1) * a i.2) ∧
      ∀ i j, trSR (trAS (c i * (algebraMap S A (bDual j.1) * aDual j.2))) =
        if i = j then 1 else 0 := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bDual aDual trSR trAS _ _ hb ha
  refine ⟨b.smulTower a, fun i => ?_, fun ⟨i1, i2⟩ ⟨j1, j2⟩ => ?_⟩
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
    have hmul : algebraMap S A (b i1) * a i2 * (algebraMap S A (bDual j1) * aDual j2) =
        (b i1 * bDual j1) • (a i2 * aDual j2) := by
      rw [Algebra.smul_def, map_mul]
      ring
    rw [hmul, map_smul, ha i2 j2]
    by_cases h2 : i2 = j2
    · subst h2
      simp only [↓reduceIte, smul_eq_mul, mul_one, hb i1 j1]
      by_cases h1 : i1 = j1
      · subst h1; simp
      · simp [h1]
    · simp [h2]

end OMA.P_arxiv_2410_15167

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := OMA.P_arxiv_2410_15167.solution
