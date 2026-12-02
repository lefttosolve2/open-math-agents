import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H1_R2
import Mathlib

/-!
# A popular sum when the sumset is small

Step H1 of reduction R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R1.H1.R2 of Erdős 142 (reduction by @drdedge):
for nonempty A with |A + A|^2 ≤ r |A|^2 there is s whose number of representations s = a + b, a, b
in A, satisfies |A|^2 ≤ r · rep(s)^2. Elementary pigeonhole.

Proof. the representation counts over the sumset add up to |A|^2, so the most popular sum s has
|A|^2 ≤ |A + A| · rep(s); squaring and using the sumset bound gives |A|^4 ≤ r |A|^2 rep(s)^2, and
|A| > 0 cancels.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H1_R2.H1 := by
  intro A r hne h
  classical
  have hsum : (A ×ˢ A).card
      = ∑ s ∈ (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2),
          ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
  have hSne : ((A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2)).Nonempty :=
    (hne.product hne).image _
  obtain ⟨s0, _, hmax⟩ := Finset.exists_max_image
    ((A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2))
    (fun s : ℕ => ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s)).card) hSne
  beta_reduce at hmax
  refine ⟨s0, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s0)).card :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ((A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2)).card := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = A.card := ⟨_, rfl⟩
  rw [← hm] at hmax ⊢
  rw [← hS, ← ha] at h
  rw [← ha]
  have h1 : a * a ≤ S * m := by
    rw [ha, ← Finset.card_product, hsum, hS]
    calc _ ≤ ∑ _s ∈ (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2), m := Finset.sum_le_sum hmax
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hpos : 0 < a := by
    rw [ha]
    exact Finset.card_pos.mpr hne
  have h2 : a ^ 2 * a ^ 2 ≤ a ^ 2 * (r * m ^ 2) := by
    calc a ^ 2 * a ^ 2 = (a * a) ^ 2 := by ring
      _ ≤ (S * m) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = S ^ 2 * m ^ 2 := by ring
      _ ≤ (r * a ^ 2) * m ^ 2 := Nat.mul_le_mul_right _ h
      _ = a ^ 2 * (r * m ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (pow_pos hpos 2)
