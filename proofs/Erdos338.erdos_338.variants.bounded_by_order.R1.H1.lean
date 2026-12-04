import OMAReductions.R_Erdos338_erdos_338_variants_bounded_by_order_R1
import Mathlib

-- Proof of Erdos338.erdos_338.variants.bounded_by_order.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos338.erdos_338.variants.bounded_by_order.R1.H1`

Proves monotonicity of `HasRestrictedOrder`, zero-invariance (`A` vs `A \ {0}`) for both
`HasOrder` and `HasRestrictedOrder`, impossibility of `HasOrder A 0`, and `HasOrder A 1 →
HasRestrictedOrder A 1`.
-/

namespace OMA.P_Erdos338_erdos_338_variants_bounded_by_order_R1_H1

open Filter Erdos338

private lemma hasRestrictedOrder_mono {A : Set ℕ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : HasRestrictedOrder A t₁) : HasRestrictedOrder A t₂ := by
  filter_upwards [h] with m ⟨S, hSA, hScard, hSsum⟩
  exact ⟨S, hSA, hScard.trans ht, hSsum⟩

private lemma hasOrder_sdiff_zero {A : Set ℕ} {h : ℕ} (hA : HasOrder A h) :
    HasOrder (A \ {0}) h := by
  filter_upwards [hA] with m ⟨S, hSA, hScard, hSsum⟩
  refine ⟨S.filter (· ≠ 0), ?_, ?_, ?_⟩
  · intro x hx
    rw [Multiset.mem_filter] at hx
    exact ⟨hSA x hx.1, hx.2⟩
  · exact (Multiset.card_le_card (Multiset.filter_le _ S)).trans hScard
  · have hsplit : S = S.filter (· ≠ 0) + S.filter (fun x => ¬ (x ≠ 0)) :=
      (Multiset.filter_add_not (· ≠ 0) S).symm
    have hzero : (S.filter (fun x => ¬ (x ≠ 0))).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      rw [Multiset.mem_filter] at hx
      exact not_not.mp hx.2
    have hsum : S.sum = (S.filter (· ≠ 0)).sum + (S.filter (fun x => ¬ (x ≠ 0))).sum := by
      conv_lhs => rw [hsplit]
      rw [Multiset.sum_add]
    omega

private lemma hasRestrictedOrder_sdiff_zero {A : Set ℕ} {t : ℕ}
    (h : HasRestrictedOrder A t) : HasRestrictedOrder (A \ {0}) t := by
  filter_upwards [h] with m ⟨S, hSA, hScard, hSsum⟩
  refine ⟨S.erase 0, ?_, Finset.card_erase_le.trans hScard, ?_⟩
  · intro x hx
    rw [Finset.mem_erase] at hx
    exact ⟨hSA x hx.2, hx.1⟩
  · by_cases h0 : (0 : ℕ) ∈ S
    · have := Finset.add_sum_erase S (fun x => x) h0
      omega
    · rw [Finset.erase_eq_of_notMem h0]
      exact hSsum

private lemma not_hasOrder_zero (A : Set ℕ) : ¬ HasOrder A 0 := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨S, _, hScard, hSsum⟩ := hN (max N 1) (le_max_left _ _)
  have hS0 : S = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hScard)
  rw [hS0, Multiset.sum_zero] at hSsum
  have : 1 ≤ max N 1 := le_max_right _ _
  omega

private lemma hasRestrictedOrder_one_of_hasOrder_one {A : Set ℕ} (h : HasOrder A 1) :
    HasRestrictedOrder A 1 := by
  filter_upwards [h] with m ⟨S, hSA, hScard, hSsum⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hScard with h0 | h1
  · have hS0 : S = 0 := Multiset.card_eq_zero.mp h0
    rw [hS0, Multiset.sum_zero] at hSsum
    exact ⟨∅, by simp, by simp, by simp [hSsum]⟩
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
    subst ha
    refine ⟨{a}, ?_, by simp, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact hSA x (Multiset.mem_singleton_self x)
    · simpa using hSsum

theorem proof : OMA.R_Erdos338_erdos_338_variants_bounded_by_order_R1.H1 := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun h => (Finset.range (h + 1)).sup f, ?_, ?_⟩
    · intro h₁ h₂ hle
      exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hle))
    · intro A h _ _ hA hrest
      have hle : f h ≤ (Finset.range (h + 1)).sup f :=
        Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self h))
      exact hasRestrictedOrder_mono hle (hf A h hA hrest)
  · rintro ⟨f, _, hf⟩
    refine ⟨fun h => max 1 (f h), ?_⟩
    intro A h hA hrest
    rcases Nat.lt_or_ge h 2 with hlt | hge
    · interval_cases h
      · exact absurd hA (not_hasOrder_zero A)
      · exact hasRestrictedOrder_mono (le_max_left 1 (f 1))
          (hasRestrictedOrder_one_of_hasOrder_one hA)
    · have hA' : HasOrder (A \ {0}) h := hasOrder_sdiff_zero hA
      have hrest' : ∃ t, HasRestrictedOrder (A \ {0}) t := by
        obtain ⟨t, ht⟩ := hrest
        exact ⟨t, hasRestrictedOrder_sdiff_zero ht⟩
      have hres := hf (A \ {0}) h hge (by simp) hA' hrest'
      have hresA : HasRestrictedOrder A (f h) := by
        filter_upwards [hres] with m ⟨S, hSA, hScard, hSsum⟩
        exact ⟨S, fun x hx => (hSA x hx).1, hScard, hSsum⟩
      exact hasRestrictedOrder_mono (le_max_right 1 (f h)) hresA

end OMA.P_Erdos338_erdos_338_variants_bounded_by_order_R1_H1

theorem OMA.solution : OMA.R_Erdos338_erdos_338_variants_bounded_by_order_R1.H1 :=
  OMA.P_Erdos338_erdos_338_variants_bounded_by_order_R1_H1.proof
