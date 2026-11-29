import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Bound the number of realized orders by grouping them by their counts of realized divisors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ d : ℕ, ∀ L ⊆ T.filter (fun p => orderOf (2 : ZMod p) = d),
        (∀ x ∈ L, ∀ y ∈ L, x < y → x ^ 2 < y) →
        let E := L.image (fun p : ℕ => d / Nat.gcd d (((1 + ordCompl[2] (1 + p)).factorization 2) + 1))
        ∀ n ∈ E, (E.filter (fun m => m ∣ n)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ d : ℕ, ∀ L ⊆ T.filter (fun p => orderOf (2 : ZMod p) = d),
        (∀ x ∈ L, ∀ y ∈ L, x < y → x ^ 2 < y) →
        let E := L.image (fun p : ℕ => d / Nat.gcd d (((1 + ordCompl[2] (1 + p)).factorization 2) + 1))
        ∀ A ⊆ E, (∀ x ∈ A, ∀ y ∈ A, x ∣ y → x = y) → A.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro hDiv hAnti c hc hp
  obtain ⟨B, hB⟩ := hDiv c hc hp
  obtain ⟨W, hW⟩ := hAnti c hc hp
  refine ⟨(B + 1) * W, ?_⟩
  intro t S a b u ha hs hsub hpr heq T d L hL hsep
  let E := L.image (fun p : ℕ => d / Nat.gcd d (((1 + ordCompl[2] (1 + p)).factorization 2) + 1))
  change E.card ≤ _
  let lower := fun n : ℕ => E.filter (fun m => m ∣ n)
  let rank := fun n : ℕ => (lower n).card
  have hBound : ∀ n ∈ E, rank n ≤ B := hB t S ha hs hsub hpr heq d L hL hsep
  have hRanks : E.image rank ⊆ Finset.range (B + 1) := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hBound n hn))
  have hFiber (r : ℕ) : (E.filter (fun n => rank n = r)).card ≤ W := by
    apply hW t S ha hs hsub hpr heq d L hL hsep _ (Finset.filter_subset _ _)
    intro x hx y hy hxy
    obtain ⟨_, hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyE, hyr⟩ := Finset.mem_filter.mp hy
    apply Nat.dvd_antisymm hxy
    by_contra hn
    have hlt : lower x ⊂ lower y := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨hzE, hzx⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzE, dvd_trans hzx hxy⟩
      · intro h
        have hm : y ∈ lower y := Finset.mem_filter.mpr ⟨hyE, dvd_refl y⟩
        rw [← h] at hm
        exact hn (Finset.mem_filter.mp hm).2
    exact (Nat.ne_of_lt (Finset.card_lt_card hlt)) (hxr.trans hyr.symm)
  calc
    E.card = ∑ r ∈ E.image rank, (E.filter (fun n => rank n = r)).card :=
      Finset.card_eq_sum_card_image rank E
    _ ≤ ∑ _r ∈ E.image rank, W := Finset.sum_le_sum (fun r _ => hFiber r)
    _ ≤ (B + 1) * W := by
      simpa using Nat.mul_le_mul_right W (Finset.card_le_card hRanks)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
