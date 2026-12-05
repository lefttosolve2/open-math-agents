import OMAStatements.S_arxiv_2610_02064

-- Problem: The critical Ising magnetization field can be reconstructed from its $+/-$ interfaces
-- Upstream: formal-conjectures statements/arxiv-2610.02064.lean:0 (declaration OMA.S_arxiv_2610_02064.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

open InnerProductSpace MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  refine ⟨?_, ?_⟩
  · have hstr : StronglyMeasurable (fun a : ℕ → ℝ => ∑' i, a i • toDual ℝ H (b i)) := by
      refine StronglyMeasurable.tsum (fun i => ?_)
      have h1 : Continuous (fun r : ℝ => r • toDual ℝ H (b i)) := by continuity
      have h2 : Measurable (fun a : ℕ → ℝ => a i) := measurable_pi_apply i
      exact (h1.stronglyMeasurable).comp_measurable h2
    exact hstr.measurable
  · intro φ
    set T := (toDual ℝ H : H ≃ₗᵢ[ℝ] StrongDual ℝ H) with hT
    set ψ : H := T.symm φ with hψ
    have hφ : T ψ = φ := T.apply_symm_apply φ
    have hs : HasSum (fun i => b.repr ψ i • b i) ψ := b.hasSum_repr ψ
    have hcts : Continuous T := T.continuous
    have hadd : ∀ x y, T (x + y) = T x + T y := fun x y => by simp
    have hsmul : ∀ (c : ℝ) x, T (c • x) = c • T x := fun c x => by simp
    let Tah : H →+ StrongDual ℝ H :=
      { toFun := T, map_zero' := by simp, map_add' := hadd }
    have hcts' : Continuous Tah := hcts
    have hs2 : HasSum (fun i => T (b.repr ψ i • b i)) (T ψ) := hs.map Tah hcts'
    simp_rw [hsmul] at hs2
    rw [hφ] at hs2
    have hcoef : ∀ i, b.repr ψ i = φ (b i) := by
      intro i
      rw [b.repr_apply_apply, real_inner_comm]
      show T ψ (b i) = φ (b i)
      rw [hφ]
    simp_rw [hcoef] at hs2
    exact hs2.tsum_eq
