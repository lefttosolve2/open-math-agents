import OMAStatements.S_mo_29067
import Mathlib

-- Credit: @Oceanswave
/-! A continuous injection from a densely ordered linear order with its order topology into the
discrete space `ℕ` pulls back open singletons to open singletons, making the domain discrete.
Since a discrete densely ordered space with the order topology must be a subsingleton, no such
map can be surjective onto `ℕ`. -/

namespace OMA.RefutB43_mo_29067

private lemma not_injective_of_continuous_surjective
    (X : Type) [TopologicalSpace X] [LinearOrder X] [OrderTopology X] [DenselyOrdered X]
    (f : X → ℕ) (hf : Continuous f) (hsurj : Function.Surjective f) :
    ¬ Function.Injective f := by
  intro hinj
  have : DiscreteTopology X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hpre : f ⁻¹' {f x} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
    rw [← hpre]
    exact hf.isOpen_preimage {f x} (isOpen_discrete _)
  have hsub : Subsingleton X := DenselyOrdered.subsingleton_of_discreteTopology
  rcases hsurj 0 with ⟨x₀, hx₀⟩
  rcases hsurj 1 with ⟨x₁, hx₁⟩
  have h01 : (0 : ℕ) = 1 := by
    rw [← hx₀, ← hx₁, hsub.allEq x₀ x₁]
  exact Nat.zero_ne_one h01

end OMA.RefutB43_mo_29067

theorem OMA.solution : type_of% @OMA.S_mo_29067.main :=
  OMA.RefutB43_mo_29067.not_injective_of_continuous_surjective
