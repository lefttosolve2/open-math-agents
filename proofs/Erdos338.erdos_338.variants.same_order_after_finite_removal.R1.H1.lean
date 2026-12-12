import OMAReductions.R_Erdos338_erdos_338_variants_same_order_after_finite_removal_R1
import Mathlib

-- Proof of Erdos338.erdos_338.variants.same_order_after_finite_removal.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos338.erdos_338.variants.same_order_after_finite_removal.R1.H1`

Shows `basisOrder B ≤ h` whenever `HasOrder B h`, attainment `basisOrder B = h → HasOrder B h`,
antitonicity `B₁ ⊆ B₂ → basisOrder B₂ ≤ basisOrder B₁`, and extracts a maximal finite removal `F₀`
to pass from uniformly bounded tail orders to constant exact order on `A \ F₀`.
-/

namespace OMA.P_Erdos338_erdos_338_variants_same_order_after_finite_removal_R1_H1

open Filter Erdos338

private lemma hasOrder_subset {A B : Set ℕ} {h : ℕ} (hAB : A ⊆ B) (hA : HasOrder A h) :
    HasOrder B h := by
  filter_upwards [hA] with m ⟨S, hSA, hScard, hSsum⟩
  exact ⟨S, fun x hx => hAB (hSA x hx), hScard, hSsum⟩

private lemma hasRestrictedOrder_subset {A B : Set ℕ} {t : ℕ} (hAB : A ⊆ B)
    (hA : HasRestrictedOrder A t) : HasRestrictedOrder B t := by
  filter_upwards [hA] with m ⟨S, hSA, hScard, hSsum⟩
  exact ⟨S, fun x hx => hAB (hSA x hx), hScard, hSsum⟩

private lemma basisOrder_le_of_hasOrder {B : Set ℕ} {h : ℕ} (hB : HasOrder B h) :
    basisOrder B ≤ (h : ℕ∞) := by
  unfold basisOrder
  exact iInf₂_le h hB

private lemma basisOrder_anti {B₁ B₂ : Set ℕ} (hsub : B₁ ⊆ B₂) :
    basisOrder B₂ ≤ basisOrder B₁ := by
  unfold basisOrder
  refine le_iInf₂ fun h hh => ?_
  exact iInf₂_le h (hasOrder_subset hsub hh)

private lemma hasOrder_of_basisOrder_eq {B : Set ℕ} {h : ℕ} (heq : basisOrder B = (h : ℕ∞)) :
    HasOrder B h := by
  by_contra hnot
  have hge : ((h + 1 : ℕ) : ℕ∞) ≤ basisOrder B := by
    unfold basisOrder
    refine le_iInf₂ fun k hk => ?_
    have hk_ne : k ≠ h := fun hkh => hnot (hkh ▸ hk)
    have hle : (h : ℕ∞) ≤ (k : ℕ∞) := by
      rw [← heq]
      exact iInf₂_le k hk
    have hle' : h ≤ k := ENat.coe_le_coe.mp hle
    exact ENat.coe_le_coe.mpr (by omega)
  rw [heq] at hge
  have : h + 1 ≤ h := ENat.coe_le_coe.mp hge
  omega

private lemma exists_nat_of_basisOrder_le {B : Set ℕ} {H : ℕ} (hle : basisOrder B ≤ (H : ℕ∞)) :
    ∃ k : ℕ, k ≤ H ∧ basisOrder B = (k : ℕ∞) := by
  have hne : basisOrder B ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top H) hle
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨k, ?_, hk.symm⟩
  rw [← hk] at hle
  exact ENat.coe_le_coe.mp hle

theorem proof : OMA.R_Erdos338_erdos_338_variants_same_order_after_finite_removal_R1.H1 := by
  constructor
  · intro hconst A ⟨H, hH⟩
    have hbound : ∀ F : Set ℕ, F.Finite → basisOrder (A \ F) ≤ (H : ℕ∞) := by
      intro F hF
      obtain ⟨N, hN⟩ := hF.bddAbove
      have hsub : A ∩ Set.Ici (N + 1) ⊆ A \ F := by
        intro x ⟨hxA, hxge⟩
        refine ⟨hxA, fun hxF => ?_⟩
        have hxle : x ≤ N := hN hxF
        have : N + 1 ≤ x := hxge
        omega
      exact (basisOrder_anti hsub).trans (basisOrder_le_of_hasOrder (hH (N + 1)))
    set S : Set ℕ := {k : ℕ | ∃ F : Set ℕ, F.Finite ∧ basisOrder (A \ F) = (k : ℕ∞)}
    have hSne : S.Nonempty := by
      obtain ⟨k, _, hk⟩ := exists_nat_of_basisOrder_le (hbound ∅ Set.finite_empty)
      exact ⟨k, ∅, Set.finite_empty, hk⟩
    have hSbdd : BddAbove S := by
      refine ⟨H, ?_⟩
      rintro k ⟨F, hF, hk⟩
      have hle := hbound F hF
      rw [hk] at hle
      exact ENat.coe_le_coe.mp hle
    set h₀ := sSup S
    have hh₀_mem : h₀ ∈ S := Nat.sSup_mem hSne hSbdd
    obtain ⟨F₀, hF₀, hF₀_eq⟩ := hh₀_mem
    have hconst_A' : ∀ F : Set ℕ, F.Finite → basisOrder ((A \ F₀) \ F) = (h₀ : ℕ∞) := by
      intro F hF
      have hdiff : (A \ F₀) \ F = A \ (F₀ ∪ F) := Set.diff_diff
      rw [hdiff]
      have hUfin : (F₀ ∪ F).Finite := hF₀.union hF
      have hge : (h₀ : ℕ∞) ≤ basisOrder (A \ (F₀ ∪ F)) := by
        rw [← hF₀_eq]
        exact basisOrder_anti (Set.diff_subset_diff_right Set.subset_union_left)
      obtain ⟨k, _, hk⟩ := exists_nat_of_basisOrder_le (hbound (F₀ ∪ F) hUfin)
      have hkle : k ≤ h₀ := le_csSup hSbdd ⟨F₀ ∪ F, hUfin, hk⟩
      have hle : basisOrder (A \ (F₀ ∪ F)) ≤ (h₀ : ℕ∞) := by
        rw [hk]
        exact ENat.coe_le_coe.mpr hkle
      exact le_antisymm hle hge
    obtain ⟨t, ht⟩ := hconst (A \ F₀) ⟨h₀, hconst_A'⟩
    exact ⟨t, hasRestrictedOrder_subset Set.diff_subset ht⟩
  · intro htail A ⟨h, hh⟩
    refine htail A ⟨h, fun N => ?_⟩
    have heq : A ∩ Set.Ici N = A \ Set.Iio N := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_diff, Set.mem_Iio, not_lt]
    rw [heq]
    exact hasOrder_of_basisOrder_eq (hh (Set.Iio N) (Set.finite_lt_nat N))

end OMA.P_Erdos338_erdos_338_variants_same_order_after_finite_removal_R1_H1

theorem OMA.solution : OMA.R_Erdos338_erdos_338_variants_same_order_after_finite_removal_R1.H1 :=
  OMA.P_Erdos338_erdos_338_variants_same_order_after_finite_removal_R1_H1.proof
