import OMAStatements.S_mo_397528
import Mathlib

namespace OMA.P_mo_397528

theorem gap_lt (S : AddSubmonoid ℕ) (g : ℕ) (hg : ((S : Set ℕ)ᶜ).encard = g) (x : ℕ)
    (hx : x ∉ S) : x < 2 * g := by
  classical
  set A := (Finset.range (x + 1)).filter (fun i => i ∉ S) with hA
  set B := (Finset.range (x + 1)).filter (fun i => x - i ∉ S) with hB
  have hcov : Finset.range (x + 1) ⊆ A ∪ B := by
    intro i hi
    have hi' : i ≤ x := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    by_contra hnot
    simp only [Finset.mem_union, hA, hB, Finset.mem_filter, not_or, not_and, not_not] at hnot
    have h1 := hnot.1 hi
    have h2 := hnot.2 hi
    apply hx
    have : x = i + (x - i) := by omega
    rw [this]; exact S.add_mem h1 h2
  have hBA : B.card = A.card := by
    apply Finset.card_nbij' (fun i => x - i) (fun i => x - i)
    · intro i hi
      simp only [hA, hB, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi ⊢
      exact ⟨by omega, hi.2⟩
    · intro i hi
      simp only [hA, hB, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi ⊢
      refine ⟨by omega, ?_⟩
      have : x - (x - i) = i := by omega
      rw [this]; exact hi.2
    · intro i hi
      simp only [hB, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi
      show x - (x - i) = i
      omega
    · intro i hi
      simp only [hA, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi
      show x - (x - i) = i
      omega
  have hAg : A.card ≤ g := by
    have hsub : (A : Set ℕ) ⊆ (S : Set ℕ)ᶜ := by
      intro i hi
      simp only [hA, Finset.coe_filter, Set.mem_setOf_eq] at hi
      exact hi.2
    have := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, hg] at this
    exact_mod_cast this
  have h1 : x + 1 ≤ (A ∪ B).card := by
    have := Finset.card_le_card hcov
    simpa using this
  have h2 := Finset.card_union_le A B
  omega

end OMA.P_mo_397528

theorem OMA.solution : type_of% @OMA.S_mo_397528.main := by
  intro g
  have hfin : {t : Set ℕ | t ⊆ Set.Iio (2 * g)}.Finite := (Set.finite_Iio _).finite_subsets
  have hinj : Set.InjOn (fun S : AddSubmonoid ℕ => (S : Set ℕ)ᶜ)
      {S : AddSubmonoid ℕ | ((S : Set ℕ)ᶜ).encard = g} := by
    intro S _ T _ h
    exact SetLike.coe_injective (compl_injective h)
  apply Set.Finite.of_finite_image _ hinj
  apply hfin.subset
  rintro _ ⟨S, hS, rfl⟩
  intro x hx
  exact OMA.P_mo_397528.gap_lt S g hS x hx
