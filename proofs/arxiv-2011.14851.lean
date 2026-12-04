import OMAStatements.S_arxiv_2011_14851
import Mathlib

open OMA.S_arxiv_2011_14851
open MeasureTheory

lemma ae_inj (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Fin (n + 1) → ℝ)), Function.Injective x := by
  have h : ∀ i j : Fin (n + 1), ∀ᵐ x ∂(volume : Measure (Fin (n + 1) → ℝ)), i ≠ j → x i ≠ x j := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun x h => absurd hij h)
    · have hS : volume ((LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j)) : Set (Fin (n + 1) → ℝ)) = 0 := by
        apply Measure.addHaar_submodule
        intro htop
        have : (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) ∈ LinearMap.ker
            (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j) := by
          rw [htop]; exact Submodule.mem_top
        simp [Pi.single_apply, Ne.symm hij] at this
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hS
      have hx' : x i = x j := by
        by_contra h
        exact hx (fun _ => h)
      simp [sub_eq_zero, hx']
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => h i j))] with x hx
  intro i j hxij
  by_contra hne
  exact hx i j hne hxij

lemma mono_eq_sort {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin (n + 1))) (h : Monotone (x ∘ σ)) : σ = Tuple.sort x := by
  rw [Tuple.eq_sort_iff]
  refine ⟨h, fun i j hij hfij => ?_⟩
  exact absurd (σ.injective (hx hfij)) (ne_of_lt hij)

theorem X_main : ∀ (n : ℕ) (a x₀ : ℝ → ℝ) (t : ℝ),
    ∀ᵐ times : Fin (n + 1) → ℝ ∂volume.restrict (Set.univ.pi fun _ => Set.Icc 0 1),
    (∑ σ : Equiv.Perm (Fin (n + 1)), orderedTerm a x₀ t times σ) ^ 2 =
      ∑ σ : Equiv.Perm (Fin (n + 1)), (orderedTerm a x₀ t times σ) ^ 2 := by
  intro n a x₀ t
  filter_upwards [ae_restrict_of_ae (ae_inj n)] with x hx
  have hz : ∀ σ, σ ≠ Tuple.sort x → orderedTerm a x₀ t x σ = 0 := by
    intro σ hσ
    unfold orderedTerm
    rw [if_neg]
    rintro ⟨hm, -⟩
    exact hσ (mono_eq_sort x hx σ hm)
  rw [Finset.sum_eq_single (Tuple.sort x) (fun σ _ hσ => hz σ hσ) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (Tuple.sort x) (fun σ _ hσ => by rw [hz σ hσ]; ring)
      (fun h => absurd (Finset.mem_univ _) h)]


theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main := X_main
