import OMAReductions.R_Erdos338_erdos_338_variants_basis_after_finite_removal_R1
import Mathlib

-- Proof of Erdos338.erdos_338.variants.basis_after_finite_removal.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos338.erdos_338.variants.basis_after_finite_removal.R1.H1`

Establishes subset monotonicity of `HasOrder` and `HasRestrictedOrder`, proves that `∅` is not a
basis of any order (forcing `A.Infinite`), and shows that `∀ F.Finite, ∃ h, HasOrder (A \ F) h`
is equivalent to `∀ N, ∃ h, HasOrder (A ∩ Set.Ici N) h`.
-/

namespace OMA.P_Erdos338_erdos_338_variants_basis_after_finite_removal_R1_H1

open Filter Erdos338

private lemma hasOrder_subset {A B : Set ℕ} {h : ℕ} (hAB : A ⊆ B) (hA : HasOrder A h) :
    HasOrder B h := by
  filter_upwards [hA] with m ⟨S, hSA, hScard, hSsum⟩
  exact ⟨S, fun x hx => hAB (hSA x hx), hScard, hSsum⟩

private lemma hasRestrictedOrder_subset {A B : Set ℕ} {t : ℕ} (hAB : A ⊆ B)
    (hA : HasRestrictedOrder A t) : HasRestrictedOrder B t := by
  filter_upwards [hA] with m ⟨S, hSA, hScard, hSsum⟩
  exact ⟨S, fun x hx => hAB (hSA x hx), hScard, hSsum⟩

private lemma not_hasOrder_empty (h : ℕ) : ¬ HasOrder (∅ : Set ℕ) h := by
  intro hE
  obtain ⟨N, hN⟩ := eventually_atTop.mp hE
  obtain ⟨S, hS, _, hSsum⟩ := hN (max N 1) (le_max_left _ _)
  have hS0 : S = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx => hS x hx
  rw [hS0, Multiset.sum_zero] at hSsum
  have : 1 ≤ max N 1 := le_max_right _ _
  omega

theorem proof : OMA.R_Erdos338_erdos_338_variants_basis_after_finite_removal_R1.H1 := by
  constructor
  · intro h A _ _ htail
    refine h A fun F hF => ?_
    obtain ⟨N, hN⟩ := hF.bddAbove
    obtain ⟨k, hk⟩ := htail (N + 1)
    refine ⟨k, hasOrder_subset ?_ hk⟩
    intro x ⟨hxA, hxge⟩
    refine ⟨hxA, fun hxF => ?_⟩
    have hxle : x ≤ N := hN hxF
    have : N + 1 ≤ x := hxge
    omega
  · intro h A hfin
    have hinf : (A \ {0}).Infinite := by
      intro hF
      have hA_fin : A.Finite := (hF.union (Set.finite_singleton 0)).subset fun x hx => by
        by_cases h0 : x = 0
        · right; exact h0
        · left; exact ⟨hx, h0⟩
      obtain ⟨k, hk⟩ := hfin A hA_fin
      rw [Set.diff_self] at hk
      exact not_hasOrder_empty k hk
    have htail : ∀ N : ℕ, ∃ k, HasOrder ((A \ {0}) ∩ Set.Ici N) k := by
      intro N
      have hF : (Set.Iio N ∪ {0}).Finite := (Set.finite_lt_nat N).union (Set.finite_singleton 0)
      obtain ⟨k, hk⟩ := hfin (Set.Iio N ∪ {0}) hF
      refine ⟨k, hasOrder_subset ?_ hk⟩
      intro x ⟨hxA, hxnot⟩
      refine ⟨⟨hxA, fun hx0 => hxnot (Or.inr hx0)⟩, ?_⟩
      change N ≤ x
      by_contra hlt
      exact hxnot (Or.inl (Nat.lt_of_not_ge hlt))
    obtain ⟨t, ht⟩ := h (A \ {0}) hinf (by simp) htail
    exact ⟨t, hasRestrictedOrder_subset Set.diff_subset ht⟩

end OMA.P_Erdos338_erdos_338_variants_basis_after_finite_removal_R1_H1

theorem OMA.solution : OMA.R_Erdos338_erdos_338_variants_basis_after_finite_removal_R1.H1 :=
  OMA.P_Erdos338_erdos_338_variants_basis_after_finite_removal_R1_H1.proof
