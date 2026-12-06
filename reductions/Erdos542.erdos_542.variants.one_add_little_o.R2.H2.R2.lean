import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2

/-! A cutoff on small prime exponents bounds the K-smooth part of every
surviving member independently of the packing scale n. -/
namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R2
open Finset Filter Erdos542

/-- Packings whose small prime exponents are uniformly bounded. -/
def H1 : Prop :=
  ∀ K e : ℕ, 1 ≤ K → 0 < e → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset ℕ, IsLcmFree n A → (∀ a ∈ A, n < K * a) →
    (∀ a ∈ A, ∀ p ∈ Icc 2 K, ¬ p ^ e ∣ a) → ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + ε

/-- High powers carry arbitrarily little reciprocal weight, even without packing. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ ε : ℝ, 0 < ε → ∃ e : ℕ, 0 < e ∧
    ∀ n : ℕ, 0 < n → ∀ A : Finset ℕ, A ⊆ Icc 1 n → (∀ a ∈ A, n < K * a) →
    (∀ a ∈ A, ∃ p ∈ Icc 2 K, p ^ e ∣ a) → ∑ a ∈ A, (1 : ℝ) / a ≤ ε

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2.H2 := by
  intro small tail K hK η hη
  obtain ⟨e, he, ht⟩ := tail K hK (η / 2) (by positivity)
  filter_upwards [small K e hK he (η / 2) (by positivity), eventually_ge_atTop 1] with n hs hn
  intro A hA hcut
  classical
  let B := A.filter (fun a => ∀ p ∈ Icc 2 K, ¬ p ^ e ∣ a)
  have hB : B ⊆ A := filter_subset _ _
  have hC : A \ B ⊆ A := sdiff_subset
  have hgood := hs B ⟨hB.trans hA.1, hA.2.mono hB⟩ (fun a ha => hcut a (hB ha))
    (fun a ha => (mem_filter.mp ha).2)
  have hbad := ht n hn (A \ B) (hC.trans hA.1) (fun a ha => hcut a (hC ha)) (by
    intro a ha
    have hh := (mem_sdiff.mp ha).2
    simpa [B, (mem_sdiff.mp ha).1, and_assoc] using hh)
  linarith [sum_sdiff hB (f := fun a : ℕ => (1 : ℝ) / a)]

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R2
