import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R2
import Mathlib

/-!
# Sumset size and Cauchy–Schwarz energy bound for B in {0, ..., N-1}

Step H1 of reduction R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R2.H1.R2 of Erdős 142 (reduction by @drdedge):
for nonempty B ⊆ range N: |B + B| < 2N, and if |B + B|^2 ≤ r |B|^2 then |B|^6 ≤ r E(B)^2, where
E(B) counts quadruples with a + b = c + d. Elementary.

Proof. sums of two elements of B lie in [0, 2N - 2]. Cauchy–Schwarz gives |B|^4 ≤ |B + B| · E(B)
(Mathlib's Finset.le_card_add_mul_addEnergy, after matching the image and quadruple forms);
squaring and using the sumset bound gives |B|^8 ≤ r |B|^2 E(B)^2, and |B| > 0 cancels.
-/

namespace OMAEnergy2

open Finset
open scoped Pointwise

/-- Cauchy–Schwarz in the form |A|^4 ≤ |A + A| · E(A), with the sumset written as an image and
the energy as a count of quadruples. -/
theorem cs (A : Finset ℕ) :
    A.card ^ 2 * A.card ^ 2 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  classical
  have hS : (A ×ˢ A).image (fun p => p.1 + p.2) = A + A := Finset.image_add_product
  have hEn : Finset.addEnergy A A
      = (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    unfold Finset.addEnergy
    apply Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq
      simp only [mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, hq.2⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ _ hab
      simp only [Prod.mk.injEq] at hab ⊢
      tauto
    · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ hq
      simp only [mem_filter, mem_product] at hq
      refine ⟨((a, b), (c, d)), ?_, rfl⟩
      simp only [mem_filter, mem_product]
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, hq.2⟩
  have hCS := Finset.le_card_add_mul_addEnergy A A
  rw [hEn, ← hS] at hCS
  exact hCS

/-- For nonempty B in {0, ..., N'-1}: |B + B| < 2N', and a sumset bound |B + B|^2 ≤ r |B|^2 gives
|B|^6 ≤ r E(B)^2. -/
theorem energy2 (N' r : ℕ) (B : Finset ℕ) (hN : 0 < N') (hB : B ⊆ Finset.range N')
    (hne : B.Nonempty) :
    ((B ×ˢ B).image (fun p => p.1 + p.2)).card < 2 * N' ∧
    (((B ×ˢ B).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * B.card ^ 2 →
      B.card ^ 6 ≤ r *
        (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2) := by
  classical
  constructor
  · have hsub : (B ×ˢ B).image (fun p => p.1 + p.2) ⊆ Finset.range (2 * N' - 1) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hp' := Finset.mem_product.mp hp
      have h1 := Finset.mem_range.mp (hB hp'.1)
      have h2 := Finset.mem_range.mp (hB hp'.2)
      exact Finset.mem_range.mpr (by omega)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    omega
  · intro h
    have hCS := cs B
    obtain ⟨a, ha⟩ : ∃ a : ℕ, a = B.card := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ((B ×ˢ B).image (fun p => p.1 + p.2)).card := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := ⟨_, rfl⟩
    rw [← ha, ← hs] at h
    rw [← ha, ← hs, ← hE] at hCS
    rw [← ha, ← hE]
    have hpos : 0 < a := by
      rw [ha]
      exact Finset.card_pos.mpr hne
    have h1 : (a ^ 2 * a ^ 2) ^ 2 ≤ (s * E) ^ 2 := Nat.pow_le_pow_left hCS 2
    have h2 : a ^ 2 * a ^ 6 ≤ a ^ 2 * (r * E ^ 2) := by
      calc a ^ 2 * a ^ 6 = (a ^ 2 * a ^ 2) ^ 2 := by ring
        _ ≤ (s * E) ^ 2 := h1
        _ = s ^ 2 * E ^ 2 := by ring
        _ ≤ (r * a ^ 2) * E ^ 2 := Nat.mul_le_mul_right _ h
        _ = a ^ 2 * (r * E ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (pow_pos hpos 2)

end OMAEnergy2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R2.H1 := by
  intro N' r B hN hB hne
  exact OMAEnergy2.energy2 N' r B hN hB hne
