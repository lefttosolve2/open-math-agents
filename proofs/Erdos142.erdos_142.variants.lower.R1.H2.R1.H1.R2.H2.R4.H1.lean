import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R4.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R4
-- Credit: @perturbedmuffin
-- Cut the interval into blocks of k consecutive integers; a block entirely inside S would be a progression
-- of difference one, so each block holds at most k - 1 members, and there are at most (N + k - 1) / k blocks.

namespace BlockBound

/-- A set of naturals in the interval from 1 to N without k consecutive members of an arithmetic
progression of difference one has at most k - 1 elements in each block of k consecutive integers. -/
theorem block_bound (k N : ℕ) (S : Finset ℕ) (hk : 2 ≤ k) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    k * S.card ≤ (k - 1) * (N + k - 1) := by
  classical
  have hkpos : 0 < k := by omega
  have h1 : S.card ≤ (k - 1) * (S.image (fun x => (x - 1) / k)).card := by
    refine Finset.card_le_mul_card_image S (k - 1) (fun b _ => ?_)
    obtain ⟨m, hm⟩ : ∃ m, m = b * k := ⟨_, rfl⟩
    have hmiss : ∃ i < k, m + 1 + i ∉ S := by
      by_contra h
      push_neg at h
      refine hfree ⟨m + 1, 1, one_pos, fun i hi => ?_⟩
      rw [mul_one]
      exact h i hi
    obtain ⟨i, hi, hni⟩ := hmiss
    have hsub : S.filter (fun x => (fun x => (x - 1) / k) x = b)
        ⊆ (Finset.Icc (m + 1) (m + k)).erase (m + 1 + i) := by
      intro x hx
      obtain ⟨hxS, hxb⟩ := Finset.mem_filter.mp hx
      have hxb' : (x - 1) / k = b := hxb
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hS hxS)).1
      have g1 : m ≤ x - 1 := by
        rw [hm, ← hxb']
        exact Nat.div_mul_le_self (x - 1) k
      have g2 : x - 1 < m + k := by
        rw [hm, ← hxb']
        exact Nat.lt_div_mul_add hkpos
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rintro rfl
      exact hni hxS
    calc (S.filter (fun x => (fun x => (x - 1) / k) x = b)).card
        ≤ ((Finset.Icc (m + 1) (m + k)).erase (m + 1 + i)).card := Finset.card_le_card hsub
      _ = (Finset.Icc (m + 1) (m + k)).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      _ = k - 1 := by
          rw [Nat.card_Icc]
          omega
  have h2 : (S.image (fun x => (x - 1) / k)).card ≤ (N + k - 1) / k := by
    calc (S.image (fun x => (x - 1) / k)).card
        ≤ (Finset.range ((N + k - 1) / k)).card := by
          apply Finset.card_le_card
          intro b hb
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hS hx)
          rw [Finset.mem_range]
          have e : N + k - 1 = (N - 1) + k := by omega
          have g1 : (x - 1) / k ≤ (N - 1) / k := Nat.div_le_div_right (by omega)
          rw [e, Nat.add_div_right _ hkpos]
          omega
      _ = (N + k - 1) / k := Finset.card_range _
  calc k * S.card ≤ k * ((k - 1) * ((N + k - 1) / k)) :=
        Nat.mul_le_mul_left k (h1.trans (Nat.mul_le_mul_left (k - 1) h2))
    _ = (k - 1) * (k * ((N + k - 1) / k)) := by ring
    _ ≤ (k - 1) * (N + k - 1) := Nat.mul_le_mul_left (k - 1) (Nat.mul_div_le (N + k - 1) k)

end BlockBound

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4.H1 := by
  intro k N S hk hS hfree
  exact BlockBound.block_bound k N S hk hS hfree
