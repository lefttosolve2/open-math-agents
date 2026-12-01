import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H2_R1

/-! Group realized orders by how many realized orders divide them. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H2_R1_H1_R1

-- Bound families of realized orders incomparable under divisibility.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 5 →
      let orders := (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧
          orderOf (-(q : ZMod p)) ≠ 1 ∧ orderOf (-(q : ZMod p)) ∣ n.factorization q)).image (fun q : ℕ => orderOf (-(q : ZMod p)))
      ∀ t : Finset ℕ, t ⊆ orders →
        (∀ a ∈ t, ∀ b ∈ t, a ∣ b → a = b) → t.card ≤ K

-- Bound the realized divisors of any one realized order.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 5 →
      let orders := (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧
          orderOf (-(q : ZMod p)) ≠ 1 ∧ orderOf (-(q : ZMod p)) ∣ n.factorization q)).image (fun q : ℕ => orderOf (-(q : ZMod p)))
      ∀ d ∈ orders, (orders.filter (fun a => a ∣ d)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A * (B + 1), ?_⟩
  intro n hn hc p hp hm
  classical
  let s := (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧
          orderOf (-(q : ZMod p)) ≠ 1 ∧ orderOf (-(q : ZMod p)) ∣ n.factorization q)).image (fun q : ℕ => orderOf (-(q : ZMod p)))
  let divs := fun d : ℕ => s.filter (fun a => a ∣ d)
  let rank := fun d : ℕ => (divs d).card
  change s.card ≤ _
  have strict {a b : ℕ} (hb' : b ∈ s) (hab : a ∣ b) (hne : a ≠ b) :
      rank a < rank b := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hx, hxa⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, dvd_trans hxa hab⟩
    · intro heq
      have hmem : b ∈ divs b := Finset.mem_filter.mpr ⟨hb', dvd_refl b⟩
      rw [← heq] at hmem
      exact hne (Nat.dvd_antisymm hab (Finset.mem_filter.mp hmem).2)
  apply le_trans (Finset.card_le_mul_card_image (f := rank) s A ?_)
  · apply Nat.mul_le_mul_left
    rw [← Finset.card_range (B + 1)]
    apply Finset.card_le_card
    intro r hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb n hn hc p hp hm d hd))
  · intro r _
    apply ha n hn hc p hp hm
    · exact Finset.filter_subset _ _
    · intro a ha' b hb' hab
      obtain ⟨_, har⟩ := Finset.mem_filter.mp ha'
      obtain ⟨hb', hbr⟩ := Finset.mem_filter.mp hb'
      by_contra hne
      have hlt := strict hb' hab hne
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H2_R1_H1_R1
