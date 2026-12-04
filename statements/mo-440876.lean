import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.ZMod.Basic

/-!
# Writing an element of a free product of C_2 copies as a product of order-2 elements

Source: https://mathoverflow.net/questions/440876
Credit: @gawydion

Suppose `G` is the free product of finitely many copies of the cyclic group of order 2.
The question asks whether every element `g ∈ G` can be written as a product `g = s₁ ... sₘ`
where each `sᵢ` has order 2 and for `i ≠ j` the elements `sᵢ` and `sⱼ` lie in distinct
conjugacy classes of the subgroup `⟨s₁, ..., sₘ⟩ ⊆ G`.
-/

namespace OMA.S_mo_440876

/-- The free product of `n` copies of the cyclic group of order 2. -/
abbrev FreeProdC2 (n : ℕ) :=
  Monoid.CoprodI (fun _ : Fin n => Multiplicative (ZMod 2))

theorem main :
    ∀ (n : ℕ) (g : FreeProdC2 n),
      ∃ (m : ℕ) (s : Fin m → FreeProdC2 n),
        (List.ofFn s).prod = g ∧
        (∀ i : Fin m, orderOf (s i) = 2) ∧
        ∀ i j : Fin m, i ≠ j →
          ¬ IsConj
            (⟨s i, Subgroup.subset_closure ⟨i, rfl⟩⟩ : Subgroup.closure (Set.range s))
            ⟨s j, Subgroup.subset_closure ⟨j, rfl⟩⟩ := by
  sorry

end OMA.S_mo_440876
