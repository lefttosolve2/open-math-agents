import OMAReductions.R_Erdos325_erdos_325_R3

/-!
Count ordered triples in [0,n]³ by their sum. It suffices that at most half
of the triples lie in fibers larger than a fixed threshold depending on k.
This permits arbitrarily large exceptional fibers without a second moment bound.
-/

namespace OMA.R_Erdos325_erdos_325_R3_H2_R1

open Finset

/-- Partition the box into fibers of the sum map. -/
def H1 : Prop :=
  ∀ k n : ℕ,
    let box := range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)
    let value := fun t : ℕ × ℕ × ℕ => t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k
    let sums := box.image value
    let reps := fun m : ℕ => (box.filter fun t => value t = m).card
    (n+1)^3 = ∑ m ∈ sums, reps m

/-- Uniform control of the fraction of triples in large fibers. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ,
    let box := range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)
    let value := fun t : ℕ × ℕ × ℕ => t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k
    let sums := box.image value
    let reps := fun m : ℕ => (box.filter fun t => value t = m).card
    2 * (∑ m ∈ sums, if B < reps m then reps m else 0) ≤ (n+1)^3

lemma count_fibers : H1 := by
  intro k n
  let box := range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)
  let value := fun t : ℕ × ℕ × ℕ => t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k
  have h : (n+1)^3 = box.card := by
    simp only [box, card_product, card_range]
    ring
  exact h.trans (card_eq_sum_card_fiberwise
    (show (box : Set (ℕ × ℕ × ℕ)).MapsTo value (box.image value) from
      fun _ ht => mem_image_of_mem value ht))

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_R3.H2 := by
  intro mass tail k hk
  obtain ⟨B, hB, htail⟩ := tail k hk
  refine ⟨3^3 * (2*B)^k, 0, by exact Nat.succ_le_of_lt (by positivity), ?_⟩
  intro x _
  have hex : ∃ i : ℕ, x < 3 * (i+1)^k := by
    refine ⟨x, ?_⟩
    have := Nat.le_self_pow (by omega : k ≠ 0) (x+1)
    omega
  let n := Nat.find hex
  have upper : x < 3 * (n+1)^k := Nat.find_spec hex
  have lower : 3 * n^k ≤ x := by
    by_cases hn : n = 0
    · simp [hn, zero_pow (by omega : k ≠ 0)]
    have h := Nat.find_min hex (show n-1 < Nat.find hex from
      show n-1 < n by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    exact le_of_not_gt h
  let box := range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)
  let value := fun t : ℕ × ℕ × ℕ => t.1 ^ k + t.2.1 ^ k + t.2.2 ^ k
  let sums := box.image value
  let reps := fun m : ℕ => (box.filter fun t => value t = m).card
  have hc : (sums).card ≤ Erdos325.cardIsSumThreePowerBelow k x := by
    rw [← Set.ncard_coe_finset]
    unfold Erdos325.cardIsSumThreePowerBelow
    apply Set.ncard_le_ncard _ ((Set.finite_Iic x).subset (Set.sep_subset _ _))
    intro m hm
    obtain ⟨⟨a,b,c⟩, ht, rfl⟩ := mem_image.mp hm
    simp only [box, mem_product, mem_range, Nat.lt_succ_iff] at ht
    refine ⟨?_, a,b,c,rfl⟩
    change a^k + b^k + c^k ≤ x
    have ha := Nat.pow_le_pow_left ht.1 k
    have hb := Nat.pow_le_pow_left ht.2.1 k
    have hh := Nat.pow_le_pow_left ht.2.2 k
    omega
  have bound : (n+1)^3 ≤ 2*B * Erdos325.cardIsSumThreePowerBelow k x := by
    have hs : (n+1)^3 ≤ ∑ m ∈ sums,
        (B + if B < reps m then reps m else 0) := by
      have hmass : (n+1)^3 = ∑ m ∈ sums, reps m := mass k n
      rw [hmass]
      apply sum_le_sum
      intro m _
      split <;> omega
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hs
    have ht := htail n
    change 2 * (∑ m ∈ sums, if B < reps m then reps m else 0) ≤ (n+1)^3 at ht
    apply le_trans _ (Nat.mul_le_mul_left (2*B) hc)
    rw [mul_assoc, mul_comm B]
    omega
  calc
    x^3 ≤ (3 * (n+1)^k)^3 := Nat.pow_le_pow_left upper.le _
    _ = 3^3 * ((n+1)^3)^k := by rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]
    _ ≤ 3^3 * (2*B * Erdos325.cardIsSumThreePowerBelow k x)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = _ := by rw [mul_pow, mul_assoc]

end OMA.R_Erdos325_erdos_325_R3_H2_R1
