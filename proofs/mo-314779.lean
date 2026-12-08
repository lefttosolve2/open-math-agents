import OMAStatements.S_mo_314779
open MvPolynomial
private noncomputable def cut {V : Type*} (s : Set V) : MvPolynomial V ℂ →ₐ[ℂ] MvPolynomial V ℂ := by
  classical
  exact aeval (fun i => if i ∈ s then X i else 0)
private theorem cut_X {V : Type*} (s : Set V) (i : V) [Decidable (i ∈ s)] : cut s (X i) = (if i ∈ s then X i else 0) := by classical simp [cut]
private theorem compcut {V : Type*} {s t : Set V} (h : s ⊆ t) : (cut s).comp (cut t) = cut s := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hs : i ∈ s
  · simp [cut_X, hs, h hs]
  · by_cases ht : i ∈ t <;> simp [cut_X, hs, ht]
private noncomputable def pt {V : Type*} (s : Set V) : PrimeSpectrum (MvPolynomial V ℂ) := ⟨RingHom.ker (cut s).toRingHom, RingHom.ker_isPrime _⟩
private theorem pt_spec {V : Type*} (s t : Set V) : s ⊆ t ↔ pt s ∈ closure ({pt t} : Set _) := by
  classical
  rw [PrimeSpectrum.closure_singleton]
  change s ⊆ t ↔ RingHom.ker (cut t).toRingHom ≤ RingHom.ker (cut s).toRingHom
  constructor
  · intro h p (hp : cut t p = 0)
    show cut s p = 0
    rw [← compcut h]
    simp [hp]
  · intro h i hi
    by_contra ht
    have hh : cut s (X i) = 0 := h (show cut t (X i) = 0 by simp [cut_X, ht])
    simp [cut_X, hi] at hh
theorem OMA.solution : type_of% @OMA.S_mo_314779.main := by
  intro G V _ _ _
  refine ⟨MvPolynomial V ℂ, inferInstance, inferInstance, fun s => pt s.val, fun s t h => ?_, fun s t => pt_spec _ _⟩
  beta_reduce at h
  refine Subtype.ext (Set.Subset.antisymm ((pt_spec _ _).2 ?_) ((pt_spec _ _).2 ?_)) <;> rw [h] <;> exact subset_closure rfl
