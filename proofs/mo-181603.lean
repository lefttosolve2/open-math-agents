import OMAStatements.S_mo_181603
open OMA.S_mo_181603

theorem OMA.solution : type_of% @OMA.S_mo_181603.main := by
  intro V ι K _ _ _ P D T M d b Smooth space time stat prod bound gain embed ρ hp eq
  have add (k : ℕ) (u v : V) (hu : Spatial P D k u) (hv : Spatial P D k v) :
      Spatial P D k (u + v) := by
    induction k generalizing u v with
    | zero => exact P.add_mem hu hv
    | succ k ih =>
      rw [Spatial] at hu hv ⊢
      refine ⟨P.add_mem hu.1 hv.1, fun i => ?_⟩
      rw [map_add]
      exact ih _ _ (hu.2 i) (hv.2 i)
  have mult (k : ℕ) (a : K) (u : V) (h : Spatial P D k u) : Spatial P D k (M a u) := by
    induction k generalizing a u with
    | zero => exact bound a u h
    | succ k ih =>
      have lower (l : ℕ) (v : V) (hv : Spatial P D (l+1) v) : Spatial P D l v := by
        induction l generalizing v with
        | zero => rw [Spatial] at hv; exact hv.1
        | succ l hl =>
          rw [Spatial] at hv ⊢
          exact ⟨hv.1, fun i => hl _ (hv.2 i)⟩
      have hk := lower k u h
      rw [Spatial] at h ⊢
      refine ⟨bound _ _ h.1, fun i => ?_⟩
      rw [prod]
      exact add k _ _ (ih _ _ hk) (ih _ _ (h.2 i))
  have lift (k : ℕ) (v : V) (hv : v ∈ P) (f : ι → V) (he : Heat D T v f)
      (hf : ∀ i, Spatial P D k (f i)) : Spatial P D (k+1) v := by
    induction k generalizing v f with
    | zero => exact ⟨hv, gain _ hv f he hf⟩
    | succ k ih =>
      simp only [Spatial] at hf
      refine ⟨hv, fun j => ih _ (gain v hv f he (fun i => (hf i).1) j)
        (fun i => D j (f i)) ?_ (fun i => (hf i).2 j)⟩
      unfold Heat at he ⊢
      rw [time, he, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [space j i, map_add, space j i]
  have mixed (j : ℕ) : T^[j] ρ ∈ P ∧ Heat D T (T^[j] ρ) (fun i => M (b i) (T^[j] ρ)) ∧
      ∀ k, Spatial P D k (T^[j] ρ) := by
    have spatial (v : V) (hv : v ∈ P) (he : Heat D T v (fun i => M (b i) v)) :
        ∀ k, Spatial P D k v := by
      intro k
      induction k with
      | zero => exact hv
      | succ k ih => exact lift k v hv _ he (fun i => mult _ _ _ ih)
    induction j with
    | zero => exact ⟨hp, eq, spatial _ hp eq⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      let v := T^[j] ρ
      have hv : Heat D T v (fun i => M (b i) v) := ih.2.1
      unfold Heat at hv
      have ht : T v ∈ P := by
        rw [hv]
        apply P.sum_mem
        intro i _
        have two := ih.2.2 2
        have one := mult 1 (b i) v (ih.2.2 1)
        simp only [Spatial] at two one
        rw [map_add]
        exact P.add_mem ((two.2 i).2 i) (one.2 i)
      have next : Heat D T (T v) (fun i => M (b i) (T v)) := by
        have h := congrArg T hv
        rw [map_sum] at h
        simp only [time, map_add, stat] at h
        simpa only [Heat, map_add] using h
      exact ⟨ht, next, spatial _ ht next⟩
  have all := fun j => (mixed j).2.2
  exact ⟨all, embed _ all⟩
