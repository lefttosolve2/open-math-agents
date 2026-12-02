import OMAStatements.S_mo_93192
import Mathlib

open Filter Set
open scoped Topology

namespace OMA.S_mo_93192

lemma aux (k : ℕ) : ∀ (E ι : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      (U : Set E) (f : E → ι → ℝ),
      Bastiani k U f ↔ ∀ i : ι, Bastiani k U (fun x => f x i) := by
  induction k with
  | zero =>
    intro E ι _ _ _ U f
    simp only [Bastiani]
    exact continuousOn_pi
  | succ k ih =>
    intro E ι _ _ _ U f
    constructor
    · rintro ⟨hc, df, hd, hb⟩ i
      refine ⟨continuousOn_pi.1 hc i, fun p => df p i, ?_, ?_⟩
      · intro x hx v
        have := hd x hx v
        rw [tendsto_pi_nhds] at this
        have h := this i
        simpa using h
      · exact ((ih (E × E) ι _ df).1 hb) i
    · intro h
      choose df hd hb using fun i => (h i).2
      refine ⟨continuousOn_pi.2 fun i => (h i).1, fun p i => df i p, ?_, ?_⟩
      · intro x hx v
        rw [tendsto_pi_nhds]
        intro i
        simpa using hd i x hx v
      · exact (ih (E × E) ι _ _).2 hb

theorem mainIff :
    ∀ (E ι : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
      (U : Set E) (_ : IsOpen U) (f : E → ι → ℝ),
      (∀ k : ℕ, Bastiani k U f) ↔
        ∀ i : ι, ∀ k : ℕ, Bastiani k U (fun x => f x i) := by
  intro E ι _ _ _ _ _ _ U _ f
  constructor
  · intro h i k
    exact (aux k E ι U f).1 (h k) i
  · intro h k
    exact (aux k E ι U f).2 fun i => h i k

end OMA.S_mo_93192

theorem OMA.solution : type_of% @OMA.S_mo_93192.main := OMA.S_mo_93192.mainIff
