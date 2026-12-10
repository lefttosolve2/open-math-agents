import OMAStatements.S_mo_381633

namespace OMA.Helpers

open MeasureTheory ProbabilityTheory

theorem m381_part1 {Ω : Type*} {ι : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (m : ι → MeasurableSpace Ω) (hle : ∀ i, m i ≤ mΩ) (h : iIndep m μ) (i : ι) (T : Set ι)
    (hiT : i ∉ T) : Indep (m i) (⨆ j ∈ T, m j) μ := by
  have := indep_iSup_of_disjoint hle h (S := {i}) (T := T)
    (Set.disjoint_singleton_left.mpr hiT)
  simpa using this

end OMA.Helpers

open MeasureTheory ProbabilityTheory OMA.S_mo_381633 in
theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  intro Ω ι mΩ μ _ m hle
  have p1 : ∀ (k : ℕ) (G : SimpleGraph ι), (∀ i, (G.neighborSet i).encard ≤ k) →
      iIndep m μ → GraphDependent m μ k G := by
    intro k G hdeg h
    exact ⟨hdeg, fun i => OMA.Helpers.m381_part1 μ m hle h i _ (fun hi => hi.1 rfl)⟩
  refine ⟨p1, ⟨fun ⟨G, hdeg, hind⟩ => ?_, fun h => ⟨⊥, p1 0 ⊥ (fun i => by simp) h⟩⟩⟩
  classical
  have hnoadj : ∀ i j, ¬ G.Adj i j := by
    intro i j hij
    have h0 := hdeg i
    rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h0
    have hj : j ∈ G.neighborSet i := hij
    rw [h0] at hj
    exact hj
  have hind' : ∀ i, Indep (m i) (⨆ j ∈ {j | j ≠ i}, m j) μ := by
    intro i
    have := hind i
    have hset : {j | j ≠ i ∧ ¬ G.Adj i j} = {j | j ≠ i} := by
      ext j; simp [hnoadj i j]
    rwa [hset] at this
  rw [iIndep_iff]
  intro s
  induction s using Finset.induction_on with
  | empty => intro f _; simp
  | insert a s has ih =>
    intro f hf
    rw [Finset.set_biInter_insert, Finset.prod_insert has]
    have hrest : MeasurableSet[⨆ j ∈ {j | j ≠ a}, m j] (⋂ i ∈ s, f i) := by
      apply Finset.measurableSet_biInter
      intro i hi
      have hia : i ≠ a := fun h => has (h ▸ hi)
      have hmi : MeasurableSet[m i] (f i) := hf i (Finset.mem_insert_of_mem hi)
      exact (le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ a}) => m j) i hia) _ hmi
    rw [(Indep_iff _ _ μ).mp (hind' a) (f a) _ (hf a (Finset.mem_insert_self a s)) hrest,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
