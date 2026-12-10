import OMAStatements.S_mo_381633
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_381633 in
theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  intro Ω ι mΩ μ _ m hle
  have partA : ∀ (k : ℕ) (G : SimpleGraph ι), (∀ i, (G.neighborSet i).encard ≤ k) →
      iIndep m μ → GraphDependent m μ k G := by
    intro k G hdeg hind
    refine ⟨hdeg, fun i => ?_⟩
    have := indep_iSup_of_disjoint hle hind (S := {i}) (T := {j | j ≠ i ∧ ¬ G.Adj i j})
      (Set.disjoint_singleton_left.mpr (fun h => h.1 rfl))
    simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using this
  refine ⟨partA, ⟨?_, fun h => ⟨⊥, partA 0 ⊥ (fun i => by simp) h⟩⟩⟩
  rintro ⟨G, hdeg, hG⟩
  have hnadj : ∀ i j, ¬ G.Adj i j := by
    intro i j hij
    have h0 := hdeg i
    have : G.neighborSet i = ∅ := by
      rw [← Set.encard_eq_zero]; exact_mod_cast nonpos_iff_eq_zero.mp h0
    have hj : j ∈ G.neighborSet i := hij
    rw [this] at hj; exact hj
  classical
  rw [iIndep_iff]
  intro s
  induction s using Finset.induction_on with
  | empty => intro f _; simp
  | insert a s ha ih =>
    intro f hf
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hB : MeasurableSet[⨆ j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}, m j] (⋂ i ∈ s, f i) := by
      refine Finset.measurableSet_biInter s fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      exact (le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}) => m j) i ⟨hia, hnadj a i⟩) _
        (hf i (Finset.mem_insert_of_mem hi))
    rw [(Indep_iff _ _ μ).mp (hG a) (f a) _ (hf a (Finset.mem_insert_self a s)) hB,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
