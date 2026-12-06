import OMAStatements.S_arxiv_2202_12034
import Mathlib

open OMA.S_arxiv_2202_12034 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_12034.main := by
  intro n A _ x Δ
  let l : StrongDual ℝ (Point n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => - dotProduct v x
        map_add' := fun u v => by simp [add_dotProduct]; ring
        map_smul' := fun c v => by simp [smul_dotProduct] }
  have hl : ∀ v, l v = - dotProduct v x := by
    intro v; rfl
  constructor
  · rintro ⟨a, ha, b, hb, hab, h⟩
    refine ⟨{y ∈ Δ | ∀ c ∈ Δ, dotProduct y x ≤ dotProduct c x}, ?_, ?_, ?_⟩
    · intro _
      refine ⟨l, ?_⟩
      ext y; simp only [Set.mem_setOf_eq, hl, neg_le_neg_iff]
    · intro hs
      exact hab (hs ⟨ha, fun c hc => (h c hc).1⟩ ⟨hb, fun c hc => (h c hc).2⟩)
    · intro y hy c hc; exact hy.2 c hc
  · rintro ⟨F, hF, hns, hx⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hns
    exact ⟨a, hF.subset ha, b, hF.subset hb, hab, fun c hc => ⟨hx a ha c hc, hx b hb c hc⟩⟩
