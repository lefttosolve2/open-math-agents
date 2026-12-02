import OMAStatements.S_arxiv_2406_16760
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_16760.main := by
  intro V W _ _ _ _ _ _ U hdim hinj
  suffices h : Module.finrank ℂ U ≤ 1 by omega
  by_cases hU : ∃ u0 ∈ U, u0 ≠ 0
  · obtain ⟨u0, hu0U, hu0⟩ := hU
    have hi : Function.Injective u0 := hinj u0 hu0U hu0
    have hs : Function.Surjective u0 :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
    have hnt : Nontrivial V := by
      by_contra hc
      rw [not_nontrivial_iff_subsingleton] at hc
      apply hu0
      ext v
      rw [Subsingleton.elim v 0]
      simp
    let e : V ≃ₗ[ℂ] W := LinearEquiv.ofBijective u0 ⟨hi, hs⟩
    apply finrank_le_one (⟨u0, hu0U⟩ : U)
    rintro ⟨u, huU⟩
    let f : Module.End ℂ V := e.symm.toLinearMap ∘ₗ u
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hfv : f v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
    have hv0 : v ≠ 0 := hv.2
    have huv : u v = μ • u0 v := by
      have h1 : e (f v) = u v := by simp [f]
      have h2 : e (μ • v) = μ • u0 v := by rw [map_smul]; rfl
      rw [← h1, hfv, h2]
    refine ⟨μ, ?_⟩
    have hmem : u - μ • u0 ∈ U := U.sub_mem huU (U.smul_mem μ hu0U)
    by_cases hz : u - μ • u0 = 0
    · ext1
      simp only [SetLike.mk_smul_mk]
      rw [sub_eq_zero] at hz
      exact hz.symm
    · exfalso
      apply hv0
      apply hinj _ hmem hz
      simp [huv]
  · push Not at hU
    have : U = ⊥ := by
      rw [Submodule.eq_bot_iff]
      exact hU
    rw [this]
    simp
