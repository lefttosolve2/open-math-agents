import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R2
import Mathlib

namespace Erdos142AP4

open Filter Real Finset Erdos142
open scoped Classical Pointwise Combinatorics.Additive

lemma ap4 (A : Finset ℕ) (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (a e : ℕ) (he : 0 < e)
    (h0 : a ∈ A) (h1 : a + e ∈ A) (h2 : a + 2 * e ∈ A) (h3 : a + 3 * e ∈ A) : False := by
  have hsub : (({a, a + e, a + 2 * e, a + 3 * e} : Finset ℕ) : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, a + e, a + 2 * e, a + 3 * e} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp <;> omega
  have hap : (({a, a + e, a + 2 * e, a + 3 * e} : Finset ℕ) : Set ℕ).IsAPOfLength 4 := by
    refine ⟨a, e, ?_, ?_⟩
    · have := Set.encard_coe_eq_coe_finsetCard ({a, a + e, a + 2 * e, a + 3 * e} : Finset ℕ)
      rw [hcard] at this
      exact this
    · ext x
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_setOf_eq]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by norm_num, by simp⟩
        · exact ⟨1, by norm_num, by simp⟩
        · exact ⟨2, by norm_num, by simp [two_mul]⟩
        · exact ⟨3, by norm_num, by simp [mul_comm]⟩
      · rintro ⟨n, hn, rfl⟩
        have : n < 4 := by exact_mod_cast hn
        interval_cases n <;> simp [mul_comm]
  have := hfree _ hsub hap
  norm_num at this

theorem sol : ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    A.card ^ 4 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ∧
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
  intro N hN A hA hfree
  constructor
  · have h := Finset.le_card_add_mul_addEnergy A A
    rw [Finset.image_add_product]
    have hE : (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
        Finset.addEnergy A A := by
      unfold Finset.addEnergy
      apply Finset.card_nbij' (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      · intro q hq
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hq ⊢
        refine ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.1.1.2, hq.1.2.2⟩, ?_⟩
        omega
      · intro q hq
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hq ⊢
        refine ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.1.1.2, hq.1.2.2⟩, ?_⟩
        omega
      · intro q _; rfl
      · intro q _; rfl
    rw [hE]
    calc A.card ^ 4 = A.card ^ 2 * A.card ^ 2 := by ring
      _ ≤ _ := h
  · obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
    haveI := Fact.mk hp
    have hAlt : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N := fun x hx => by
      have := hA hx; simpa using this
    have hinj : ∀ x ∈ A, ∀ y ∈ A, (x : ZMod p) = y → x = y := by
      intro x hx y hy hxy
      have := (ZMod.natCast_eq_natCast_iff x y p).mp hxy
      have := Nat.ModEq.eq_of_lt_of_lt this (by have := hAlt x hx; omega) (by have := hAlt y hy; omega)
      exact this
    refine ⟨p, hp, hp1, by omega, ?_, ?_⟩
    · apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      exact hinj x hx y hy hxy
    · rintro ⟨a, d, hd, hmem⟩
      have get : ∀ i : ℕ, i < 4 → ∃ x ∈ A, (x : ZMod p) = a + (i : ZMod p) * d := by
        intro i hi
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hmem i hi)
        exact ⟨x, hx, hxe⟩
      obtain ⟨x0, hx0, e0⟩ := get 0 (by norm_num)
      obtain ⟨x1, hx1, e1⟩ := get 1 (by norm_num)
      obtain ⟨x2, hx2, e2⟩ := get 2 (by norm_num)
      obtain ⟨x3, hx3, e3⟩ := get 3 (by norm_num)
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at e0 e1
      have e2' : (x2 : ZMod p) = a + 2 * d := by rw [e2]; norm_num
      have e3' : (x3 : ZMod p) = a + 3 * d := by rw [e3]; norm_num
      have b0 := hAlt x0 hx0
      have b1 := hAlt x1 hx1
      have b2 := hAlt x2 hx2
      have b3 := hAlt x3 hx3
      -- differences
      have key : ∀ u v : ℕ, (u : ZMod p) + d = v → ∀ u' v' : ℕ, (u' : ZMod p) + d = v' →
          1 ≤ u → u ≤ N → 1 ≤ v → v ≤ N → 1 ≤ u' → u' ≤ N → 1 ≤ v' → v' ≤ N →
          (v : ℤ) - u = (v' : ℤ) - u' := by
        intro u v huv u' v' huv' a1 a2 a3 a4 a5 a6 a7 a8
        have h0 : (((v : ℤ) - u - ((v' : ℤ) - u') : ℤ) : ZMod p) = 0 := by
          push_cast
          have : (v : ZMod p) - u = (v' : ZMod p) - u' := by
            rw [← huv, ← huv']; ring
          linear_combination this
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        have := Int.eq_zero_of_abs_lt_dvd h0 (by
          rw [abs_lt]; constructor <;> omega)
        omega
      have d01 : (x0 : ZMod p) + d = x1 := by rw [e0, e1]
      have d12 : (x1 : ZMod p) + d = x2 := by rw [e1, e2']; ring
      have d23 : (x2 : ZMod p) + d = x3 := by rw [e2', e3']; ring
      have k1 := key _ _ d01 _ _ d12 b0.1 b0.2 b1.1 b1.2 b1.1 b1.2 b2.1 b2.2
      have k2 := key _ _ d12 _ _ d23 b1.1 b1.2 b2.1 b2.2 b2.1 b2.2 b3.1 b3.2
      have hne : (x1 : ℤ) - x0 ≠ 0 := by
        intro h0
        have : x1 = x0 := by omega
        subst this
        apply hd
        have : (x1 : ZMod p) + d = x1 := d01
        simpa using this
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- decreasing: use reversed
        refine ap4 A hfree x3 ((x0 - x1)) (by omega) hx3 ?_ ?_ ?_ 
        · have : x3 + (x0 - x1) = x2 := by omega
          rw [this]; exact hx2
        · have : x3 + 2 * (x0 - x1) = x1 := by omega
          rw [this]; exact hx1
        · have : x3 + 3 * (x0 - x1) = x0 := by omega
          rw [this]; exact hx0
      · refine ap4 A hfree x0 (x1 - x0) (by omega) hx0 ?_ ?_ ?_
        · have : x0 + (x1 - x0) = x1 := by omega
          rw [this]; exact hx1
        · have : x0 + 2 * (x1 - x0) = x2 := by omega
          rw [this]; exact hx2
        · have : x0 + 3 * (x1 - x0) = x3 := by omega
          rw [this]; exact hx3

end Erdos142AP4

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R2.H1 := Erdos142AP4.sol
