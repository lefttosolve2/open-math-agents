import OMAStatements.S_arxiv_2011_14851

open MeasureTheory

lemma OMA.aux_null (n : ℕ) (i j : Fin (n + 1)) (hij : i ≠ j) :
    volume {x : Fin (n + 1) → ℝ | x i = x j} = 0 := by
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j
  have hs : {x : Fin (n + 1) → ℝ | x i = x j} = (LinearMap.ker L : Set _) := by
    ext x; simp [L, sub_eq_zero]
  rw [hs]
  apply Measure.addHaar_submodule
  intro h
  have : (Pi.single i (1:ℝ) : Fin (n + 1) → ℝ) ∈ LinearMap.ker L := by rw [h]; trivial
  simp [L, Pi.single_apply, hij.symm] at this

lemma OMA.aux_ae (n : ℕ) :
    ∀ᵐ times : Fin (n + 1) → ℝ ∂volume, Function.Injective times := by
  have : ∀ i j : Fin (n + 1), ∀ᵐ times : Fin (n + 1) → ℝ ∂volume, i ≠ j → times i ≠ times j := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ h => absurd hij h)
    · have := OMA.aux_null n i j hij
      rw [ae_iff]
      refine measure_mono_null ?_ this
      intro x hx
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨_, h⟩ := hx
      exact h
  have hall : ∀ᵐ times : Fin (n + 1) → ℝ ∂volume, ∀ i j : Fin (n + 1), i ≠ j → times i ≠ times j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact this i
  clear this
  filter_upwards [hall] with times h
  intro a b hab
  by_contra hne
  exact h a b hne hab

lemma OMA.aux_perm (n : ℕ) (times : Fin (n + 1) → ℝ) (hinj : Function.Injective times)
    (σ τ : Equiv.Perm (Fin (n + 1))) (hσ : Monotone (times ∘ σ)) (hτ : Monotone (times ∘ τ)) :
    σ = τ := by
  have h1 : StrictMono (times ∘ σ) := hσ.strictMono_of_injective (hinj.comp σ.injective)
  have h2 : StrictMono (times ∘ τ) := hτ.strictMono_of_injective (hinj.comp τ.injective)
  have hr : Set.range (times ∘ σ) = Set.range (times ∘ τ) := by
    rw [Set.range_comp, Set.range_comp, σ.range_eq_univ, τ.range_eq_univ]
  have := (h1.range_inj h2).1 hr
  ext k
  exact congrArg Fin.val (hinj (congrFun this k))

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main := by
  intro n a x₀ t
  refine ae_restrict_of_ae ?_
  filter_upwards [OMA.aux_ae n] with times hinj
  have hz : ∀ σ τ : Equiv.Perm (Fin (n + 1)), σ ≠ τ →
      OMA.S_arxiv_2011_14851.orderedTerm a x₀ t times σ *
        OMA.S_arxiv_2011_14851.orderedTerm a x₀ t times τ = 0 := by
    intro σ τ hne
    unfold OMA.S_arxiv_2011_14851.orderedTerm
    split_ifs with h1 h2 <;> try simp
    exact absurd (OMA.aux_perm n times hinj σ τ h1.1 h2.1) hne
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.sum_eq_single σ, sq]
  · intro τ _ h; exact hz σ τ (Ne.symm h)
  · intro h; exact absurd (Finset.mem_univ σ) h
