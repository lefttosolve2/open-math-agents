import OMAStatements.S_arxiv_2407_15222

open OMA.S_arxiv_2407_15222 Matrix
open scoped Matrix.Norms.Elementwise

private noncomputable def constantCoefficients {ι : Type} :
    SpMatrix ι ℚ → Square ι ℚ → ℂ := by
  classical
  exact fun _ T => if T = 0 then 1 else 0

private theorem zeroFrequency {ι : Type} (g : SpMatrix ι ℚ) (T : Square ι ℚ)
    (h : constantCoefficients g T ≠ 0) : T = 0 := by
  classical
  by_contra hn
  exact h (if_neg hn)

private theorem oneModular (s r : ℕ) :
    IsModularForm 1 0 (⊤ : Subgroup (symplecticGroup (Genus s r) ℤ))
      (fun _ _ => 1) (fun _ => 1) constantCoefficients := by
  classical
  refine ⟨by simp [SlashData], analyticOnNhd_const, ?_, ?_⟩
  · intro g Z hZ
    simp [factor]
  · intro g hg
    refine ⟨1, by decide, fun _ => rfl, ?_, ?_⟩
    · intro T hT
      rw [zeroFrequency g T hT]
      simp only [smul_zero]
      exact ⟨Matrix.PosSemidef.zero, fun _ => ⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩⟩
    · intro Z hZ
      have he (T : Square (Genus s r) ℚ) :
          constantCoefficients g T * exponential T Z = if T = 0 then 1 else 0 := by
        by_cases h : T = 0
        · subst T
          simp [constantCoefficients, exponential]
        · simp [constantCoefficients, h]
      simp only [he, factor, Nat.zero_div, pow_zero, Nat.zero_mod, if_true, mul_one,
        inv_one]
      exact hasSum_ite_eq 0 1

private theorem onlyZeroIndex (s r : ℕ) :
    ∃ E : Finset (Square (Fin r) ℚ), ∀ M, HalfIntegral M →
      (∀ B ∈ E, ¬ SameIndexClass B M) →
      JacobiCuspidal (s := s) 1 constantCoefficients M := by
  classical
  refine ⟨{0}, ?_⟩
  intro M _ hM g _ T hT hNZ
  rw [zeroFrequency (embedded g) T hNZ] at hT
  have hM0 : M = 0 := by
    simpa [show (0 : Square (Genus s r) ℚ).toBlocks₂₂ = 0 by rfl] using hT.symm
  exfalso
  apply hM 0 (Finset.mem_singleton_self 0)
  exact ⟨1, by simp, by simp [hM0]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_15222.main) := by
  intro h
  have hCusp := h 1 1 1 0 (by decide) (by decide) (by decide) ⊤
    (by simp [integralSymplectic]) _ _ _ (oneModular 1 1) (onlyZeroIndex 1 1)
  have hp : (0 : Square (Genus 1 1) ℚ).PosDef :=
    hCusp 1 (Submonoid.one_mem _) 0 (by simp [constantCoefficients])
  have hq : (fun _ : Genus 1 1 => (1 : ℚ)) ≠ 0 := by
    intro he
    have hv := congrFun he (Sum.inl 0)
    simp at hv
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hp).2 hq

