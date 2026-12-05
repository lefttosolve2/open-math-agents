import OMAStatements.S_mo_339004

-- Problem: Constructing $\delta$ to show Chevalley-Eilenberg complex $\Lambda \mathfrak g \otimes \mathcal U\mathfrak g \rightarrow k$ is null homotopic
-- Upstream: formal-conjectures statements/mo-339004.lean:0 (declaration OMA.S_mo_339004.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_339004

universe v

lemma split_step {K : Type v} [Field K] (C : ℕ → Type v) [∀ n, AddCommGroup (C n)]
    [∀ n, Module K (C n)] (d : ∀ n, C (n+1) →ₗ[K] C n)
    (hex : ∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n))
    (n : ℕ) (δ : C n →ₗ[K] C (n+1)) (hinv : d n ∘ₗ δ ∘ₗ d n = d n) :
    ∃ δ' : C (n+1) →ₗ[K] C (n+1+1),
      d (n+1) ∘ₗ δ' = LinearMap.id - δ ∘ₗ d n := by
  let φ : C (n+1) →ₗ[K] C (n+1) := LinearMap.id - δ ∘ₗ d n
  have hφ : ∀ x, φ x ∈ LinearMap.range (d (n+1)) := by
    intro x
    rw [hex n, LinearMap.mem_ker]
    have := LinearMap.congr_fun hinv x
    simp only [LinearMap.comp_apply] at this
    simp [φ, this]
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (d (n+1)).rangeRestrict
    (φ.codRestrict _ hφ) (LinearMap.surjective_rangeRestrict _)
  refine ⟨h, ?_⟩
  ext x
  have := LinearMap.congr_fun hh x
  have h2 := congrArg Subtype.val this
  simpa [φ] using h2

lemma split_inv {K : Type v} [Field K] (C : ℕ → Type v) [∀ n, AddCommGroup (C n)]
    [∀ n, Module K (C n)] (d : ∀ n, C (n+1) →ₗ[K] C n)
    (hex : ∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n))
    (n : ℕ) (δ : C n →ₗ[K] C (n+1)) (δ' : C (n+1) →ₗ[K] C (n+1+1))
    (hδ' : d (n+1) ∘ₗ δ' = LinearMap.id - δ ∘ₗ d n) :
    d (n+1) ∘ₗ δ' ∘ₗ d (n+1) = d (n+1) := by
  have hz : d n ∘ₗ d (n+1) = 0 := by
    ext x
    have : d (n+1) x ∈ LinearMap.ker (d n) := by
      rw [← hex n]; exact LinearMap.mem_range_self _ x
    simpa using this
  rw [← LinearMap.comp_assoc, hδ', LinearMap.sub_comp, LinearMap.comp_assoc, hz]
  simp

theorem split_all {K : Type v} [Field K] (C : ℕ → Type v) [∀ n, AddCommGroup (C n)]
    [∀ n, Module K (C n)] (d : ∀ n, C (n+1) →ₗ[K] C n)
    (h0 : Function.Surjective (d 0))
    (hex : ∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) :
    ∃ δ : ∀ n, C n →ₗ[K] C (n+1),
      d 0 ∘ₗ δ 0 = LinearMap.id ∧
      ∀ n, d (n+1) ∘ₗ δ (n+1) + δ n ∘ₗ d n = LinearMap.id := by
  obtain ⟨δ0, hδ0⟩ := Module.projective_lifting_property (d 0) LinearMap.id h0
  have hinv0 : d 0 ∘ₗ δ0 ∘ₗ d 0 = d 0 := by
    rw [← LinearMap.comp_assoc, hδ0, LinearMap.id_comp]
  choose step hstep using split_step C d hex
  let seq : ∀ n, {δ : C n →ₗ[K] C (n+1) // d n ∘ₗ δ ∘ₗ d n = d n} := fun n =>
    Nat.rec (motive := fun n => {δ : C n →ₗ[K] C (n+1) // d n ∘ₗ δ ∘ₗ d n = d n})
      ⟨δ0, hinv0⟩
      (fun n p => ⟨step n p.1 p.2, split_inv C d hex n p.1 _ (hstep n p.1 p.2)⟩) n
  refine ⟨fun n => (seq n).1, hδ0, fun n => ?_⟩
  have e : (seq (n+1)).1 = step n (seq n).1 (seq n).2 := rfl
  show d (n+1) ∘ₗ (seq (n+1)).1 + (seq n).1 ∘ₗ d n = LinearMap.id
  rw [e, hstep]
  simp

theorem solution_aux : type_of% @OMA.S_mo_339004.main := by
  intro K G _ _ _ _ d ε hε hd0 _ _ hex
  apply split_all (CE K G) d _ hex
  intro k
  refine ⟨exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K]
    algebraMap K (UniversalEnvelopingAlgebra K G) k, ?_⟩
  rw [hd0]
  exact ε.commutes k

end OMA.S_mo_339004

theorem OMA.solution : type_of% @OMA.S_mo_339004.main := by
  exact OMA.S_mo_339004.solution_aux
