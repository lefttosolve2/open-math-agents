import OMAStatements.S_arxiv_2011_14851

-- Problem: arxiv-2011.14851
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main := by
  intro n a x₀ t
  have hinj : ∀ᵐ times : Fin (n + 1) → ℝ ∂(MeasureTheory.volume.restrict
      (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)), Function.Injective times := by
    apply MeasureTheory.ae_restrict_of_ae
    have hpair : ∀ i j : Fin (n + 1), i ≠ j →
        ∀ᵐ times : Fin (n + 1) → ℝ, times i ≠ times j := by
      intro i j hij
      have hker : MeasureTheory.volume ((LinearMap.ker
          ((LinearMap.proj i : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j) :
            Submodule ℝ (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ)) = 0 := by
        refine MeasureTheory.Measure.addHaar_submodule _ _ ?_
        intro htop
        have hmem : (Pi.single i 1 : Fin (n + 1) → ℝ) ∈ LinearMap.ker
            ((LinearMap.proj i : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j) := by
          rw [htop]
          trivial
        simp [LinearMap.mem_ker, hij] at hmem
      rw [MeasureTheory.ae_iff]
      convert hker using 2
      ext times
      simp [LinearMap.mem_ker, sub_eq_zero]
    have hall : ∀ᵐ times : Fin (n + 1) → ℝ,
        ∀ i j : Fin (n + 1), i ≠ j → times i ≠ times j := by
      rw [MeasureTheory.ae_all_iff]
      intro i
      rw [MeasureTheory.ae_all_iff]
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall (fun _ h => absurd hij h)
      · filter_upwards [hpair i j hij] with times h _ using h
    filter_upwards [hall] with times h i j hij
    by_contra hne
    exact h i j hne hij
  filter_upwards [hinj] with times htimes
  have huniq : ∀ σ τ : Equiv.Perm (Fin (n + 1)), σ ≠ τ →
      OMA.S_arxiv_2011_14851.orderedTerm a x₀ t times σ * OMA.S_arxiv_2011_14851.orderedTerm a x₀ t times τ = 0 := by
    intro σ τ hστ
    unfold OMA.S_arxiv_2011_14851.orderedTerm
    by_cases h1 : Monotone (times ∘ σ) ∧ times (σ (Fin.last n)) ≤ t
    · by_cases h2 : Monotone (times ∘ τ) ∧ times (τ (Fin.last n)) ≤ t
      · exfalso
        apply hστ
        have hst := Tuple.unique_monotone h1.1 h2.1
        exact Equiv.ext (fun i => htimes (congrFun hst i))
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.sum_eq_single σ (fun τ _ hτ => huniq σ τ (Ne.symm hτ))
    (fun h => absurd (Finset.mem_univ σ) h), sq]
