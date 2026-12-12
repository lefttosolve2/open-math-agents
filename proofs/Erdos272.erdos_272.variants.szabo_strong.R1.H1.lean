import OMAReductions.R_Erdos272_erdos_272_variants_szabo_strong_R1
import Mathlib

-- Proof of Erdos272.erdos_272.variants.szabo_strong.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos272.erdos_272.variants.szabo_strong.R1.H1`

Constructs the star-triple family $A_N = \{\{1, x, y\} : 2 \le x < y \le N\}$ as the image of
`((Finset.Icc 2 N).powersetCard 2)` under `insert 1`:
1. Every $S \in A_N$ is a subset of `Finset.Icc 1 N`;
2. Distinct $S, T \in A_N$ both contain $1$ and have $|S| = |T| = 3$, so $|S \cap T| \in \{1, 2\}$,
   hence $S \cap T$ is either $\{1\}$ (AP of length $1$) or $\{1, z\}$ (AP of length $2$);
3. `insert 1` is injective on 2-subsets of `Icc 2 N`, giving
   $|A_N| = \binom{N - 1}{2} = (N - 1)(N - 2) / 2 \le \mathrm{maxArithInterCard}(N)$.
-/

namespace OMA.P_Erdos272_erdos_272_variants_szabo_strong_R1_H1

open Finset Erdos272

private lemma isAP_singleton (a : ℕ) : (SetLike.coe ({a} : Finset ℕ)).IsAPOfLength 1 := by
  refine ⟨a, 0, ?_, ?_⟩
  · simp
  · ext x
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro rfl; exact ⟨0, by norm_num, by simp⟩
    · rintro ⟨n, hn, rfl⟩
      have hn0 : n = 0 := by
        have : (n : ℕ∞) < (1 : ℕ∞) := hn
        have : n < 1 := ENat.coe_lt_coe.mp this
        omega
      simp [hn0]

private lemma isAP_pair {a b : ℕ} (hab : a < b) :
    (SetLike.coe ({a, b} : Finset ℕ)).IsAPOfLength 2 := by
  refine ⟨a, b - a, ?_, ?_⟩
  · have hne : a ≠ b := ne_of_lt hab
    simp [Finset.coe_pair, hne]
  · ext x
    simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp; omega⟩
    · rintro ⟨n, hn, rfl⟩
      have hn2 : n < 2 := ENat.coe_lt_coe.mp hn
      interval_cases n
      · left; simp
      · right; simp; omega

theorem proof : OMA.R_Erdos272_erdos_272_variants_szabo_strong_R1.H1 := by
  intro N hN
  set P := (Finset.Icc 2 N).powersetCard 2
  set A : Finset (Finset ℕ) := P.image (insert 1)
  have hA_valid : IsArithInterSet N A := by
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [Finset.mem_image] at hS
      obtain ⟨U, hU, rfl⟩ := hS
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxU
      · exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
      · have hxIcc := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hU).1 hxU)
        exact Finset.mem_Icc.mpr ⟨by omega, hxIcc.2⟩
    · intro S hS T hT hST
      rw [Finset.mem_coe, Finset.mem_image] at hS hT
      obtain ⟨U, hU, rfl⟩ := hS
      obtain ⟨V, hV, rfl⟩ := hT
      have hUsub := (Finset.mem_powersetCard.mp hU).1
      have hUcard := (Finset.mem_powersetCard.mp hU).2
      have hVsub := (Finset.mem_powersetCard.mp hV).1
      have hVcard := (Finset.mem_powersetCard.mp hV).2
      have h1U : 1 ∉ U := fun h => by have := (Finset.mem_Icc.mp (hUsub h)).1; omega
      have h1V : 1 ∉ V := fun h => by have := (Finset.mem_Icc.mp (hVsub h)).1; omega
      have hUV_ne : U ≠ V := fun h => hST (by rw [h])
      have hinter_eq : insert 1 U ∩ insert 1 V = insert 1 (U ∩ V) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
      have hUV_lt : (U ∩ V).card < 2 := by
        by_contra hge
        push_neg at hge
        have hle : (U ∩ V).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
        have hEqU : U ∩ V = U := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub : U ⊆ V := fun x hx => (Finset.mem_inter.mp (hEqU ▸ hx)).2
        exact hUV_ne (Finset.eq_of_subset_of_card_le hsub (by omega))
      rw [hinter_eq]
      rcases Nat.lt_succ_iff.mp hUV_lt with hcard_le
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
      · have hE : U ∩ V = ∅ := Finset.card_eq_zero.mp h0
        rw [hE]
        exact ⟨1, by norm_num, isAP_singleton 1⟩
      · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        rw [hz]
        have hzU : z ∈ U := (Finset.mem_inter.mp (hz ▸ Finset.mem_singleton_self z)).1
        have hz2 : 2 ≤ z := (Finset.mem_Icc.mp (hUsub hzU)).1
        exact ⟨2, by norm_num, isAP_pair (by omega : 1 < z)⟩
  have hA_card : A.card = (N - 1) * (N - 2) / 2 := by
    have hinj : Set.InjOn (insert (1 : ℕ)) (P : Set (Finset ℕ)) := by
      intro U hU V hV heq
      have h1U : 1 ∉ U := fun h => by
        have := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)).1 h)).1
        omega
      have h1V : 1 ∉ V := fun h => by
        have := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hV)).1 h)).1
        omega
      have herase := congrArg (fun s : Finset ℕ => s.erase 1) heq
      simpa [Finset.erase_insert h1U, Finset.erase_insert h1V] using herase
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Nat.card_Icc]
    have hsub : N + 1 - 2 = N - 1 := by omega
    rw [hsub, Nat.choose_two_right]
    have hsub2 : N - 1 - 1 = N - 2 := by omega
    rw [hsub2]
  have hbdd : BddAbove {(#B) | (B : Finset (Finset ℕ)) (_ : IsArithInterSet N B)} := by
    refine ⟨((Finset.Icc 1 N).powerset).card, ?_⟩
    rintro m ⟨B, hB, rfl⟩
    exact Finset.card_le_card hB.1
  rw [← hA_card]
  exact le_csSup hbdd ⟨A, hA_valid, rfl⟩

end OMA.P_Erdos272_erdos_272_variants_szabo_strong_R1_H1

theorem OMA.solution : OMA.R_Erdos272_erdos_272_variants_szabo_strong_R1.H1 :=
  OMA.P_Erdos272_erdos_272_variants_szabo_strong_R1_H1.proof
