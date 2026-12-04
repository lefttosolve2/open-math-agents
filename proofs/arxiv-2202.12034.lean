import OMAStatements.S_arxiv_2202_12034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_12034.main := by
  intro n A _ x Δ
  constructor
  · rintro ⟨a, ha, b, hb, hab, hmin⟩
    let F : Set (Fin n → ℝ) := {y | y ∈ Δ ∧ ∀ c ∈ Δ, dotProduct y x ≤ dotProduct c x}
    refine ⟨F, ?_, ?_, ?_⟩
    · intro _
      let l : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, (-x i) • ContinuousLinearMap.proj i
      have hl : ∀ z, l z = -dotProduct z x := by
        intro z
        simp [l, dotProduct, Finset.sum_neg_distrib, mul_comm]
      refine ⟨l, ?_⟩
      ext y
      simp only [F, Set.mem_setOf_eq, hl, neg_le_neg_iff]
    · intro hs
      exact hab (hs ⟨ha, fun c hc => (hmin c hc).1⟩ ⟨hb, fun c hc => (hmin c hc).2⟩)
    · intro a' ha' b' hb'
      exact ha'.2 b' hb'
  · rintro ⟨F, hF, hns, hx⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hns
    exact ⟨a, hF.subset ha, b, hF.subset hb, hab, fun c hc => ⟨hx a ha c hc, hx b hb c hc⟩⟩
