import OMAStatements.S_arxiv_2011_14851

open MeasureTheory
open scoped BigOperators

namespace OMA.X_arxiv_2011_14851

theorem ae_injective_times (m : ℕ) :
    ∀ᵐ x : Fin m → ℝ ∂volume, Function.Injective x := by
  classical
  have h : ∀ i j : Fin m, ∀ᵐ x : Fin m → ℝ ∂volume, x i = x j → i = j := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    · let f : (Fin m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i - LinearMap.proj j
      have hproper : LinearMap.ker f ≠ ⊤ := by
        intro htop
        have hmem : (Pi.single i (1 : ℝ)) ∈ LinearMap.ker f := by rw [htop]; trivial
        simpa [f, Pi.single_eq_of_ne (Ne.symm hij)] using LinearMap.mem_ker.mp hmem
      have hnull := Measure.addHaar_submodule (volume : Measure (Fin m → ℝ))
        (LinearMap.ker f) hproper
      rw [ae_iff]
      have heq : {x : Fin m → ℝ | ¬ (x i = x j → i = j)} =
          (LinearMap.ker f : Set (Fin m → ℝ)) := by
        ext x
        simp [f, LinearMap.mem_ker, hij, sub_eq_zero]
      rwa [heq]
  simpa only [Function.Injective, ae_all_iff] using h

theorem square_sum_ordered {n : ℕ} (a x₀ : ℝ → ℝ) (t : ℝ)
    (times : Fin (n + 1) → ℝ) (hinj : Function.Injective times) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), S_arxiv_2011_14851.orderedTerm a x₀ t times σ) ^ 2 =
      ∑ σ : Equiv.Perm (Fin (n + 1)), (S_arxiv_2011_14851.orderedTerm a x₀ t times σ) ^ 2 := by
  classical
  let σ₀ := Tuple.sort times
  let term := S_arxiv_2011_14851.orderedTerm a x₀ t times
  have hzero (σ : Equiv.Perm (Fin (n + 1))) (hne : σ ≠ σ₀) : term σ = 0 := by
    have hnot : ¬ Monotone (times ∘ σ) := by
      intro hσ
      apply hne
      apply Equiv.ext
      intro i
      exact hinj (congrFun (Tuple.unique_monotone hσ (Tuple.monotone_sort times)) i)
    simp [term, S_arxiv_2011_14851.orderedTerm, hnot]
  have hsum : (∑ σ, term σ) = term σ₀ :=
    Finset.sum_eq_single σ₀ (fun σ _ hne => hzero σ hne) (by simp)
  have hsq : (∑ σ, (term σ) ^ 2) = (term σ₀) ^ 2 :=
    Finset.sum_eq_single σ₀ (fun σ _ hne => by simp [hzero σ hne]) (by simp)
  change (∑ σ, term σ) ^ 2 = ∑ σ, (term σ) ^ 2
  rw [hsum, hsq]

end OMA.X_arxiv_2011_14851

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main := by
  intro n a x₀ t
  filter_upwards [ae_restrict_of_ae (OMA.X_arxiv_2011_14851.ae_injective_times (n + 1))]
    with times hinj
  exact OMA.X_arxiv_2011_14851.square_sum_ordered a x₀ t times hinj
