import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1

-- Credit: @NathanNT
open Finset

-- For a fixed position, recover a sample from the requested value and slope.
private lemma position (m i : ℕ) (A : Finset ℕ) (hm : 0 < m) (sub : A ⊆ range m) :
    A.card * m ≤ ((range m ×ˢ range m).filter
      (fun s => (s.1 + i * s.2) % m ∈ A)).card := by
  let f := fun s : ℕ × ℕ => ((s.1 + (m - i * s.2 % m)) % m, s.2)
  have read (s : ℕ × ℕ) (hs : s ∈ A ×ˢ range m) :
      ((f s).1 + i * (f s).2) % m = s.1 := by
    have lt := mem_range.mp (sub (mem_product.mp hs).1)
    change ((s.1 + (m - i * s.2 % m)) % m + i * s.2) % m = s.1
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod, add_assoc,
      Nat.sub_add_cancel (Nat.mod_lt _ hm).le, Nat.add_mod_right, Nat.mod_eq_of_lt lt]
  rw [show A.card * m = (A ×ˢ range m).card by simp]
  apply card_le_card_of_injOn f
  · intro s hs
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
      (mem_product.mp hs).2⟩, ?_⟩
    rw [read s hs]
    exact (mem_product.mp hs).1
  · intro s hs t ht eq
    have h2 : (f s).2 = (f t).2 := congrArg Prod.snd eq
    refine Prod.ext ?_ h2
    rw [← read s hs, ← read t ht, eq]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1.H1 := by
  intro m K L t A hm sub dense threshold G
  let W := range m ×ˢ range m
  let hits := fun s : ℕ × ℕ =>
    ((range L).filter (fun i => (s.1 + i * s.2) % m ∈ A)).card
  have lower : L * (A.card * m) ≤ ∑ s ∈ W, hits s := by
    unfold hits
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range L, A.card * m := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        simpa only [W, card_filter] using position m i A hm sub
  have upper : (∑ s ∈ W, hits s) ≤ m ^ 2 * t + G.card * L := by
    calc
      _ ≤ ∑ s ∈ W, (t + if t < hits s then L else 0) := by
        apply sum_le_sum
        intro s _
        have cap : hits s ≤ L := by
          exact (card_filter_le _ _).trans (card_range L).le
        split <;> omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [W, G, hits, sum_const, smul_eq_mul, card_product, card_range, pow_two]
  have low := Nat.mul_le_mul_left (L * m) dense
  have lower' : L * m ^ 2 ≤ K * (m ^ 2 * t + G.card * L) := by
    calc
      _ = L * m * m := by ring
      _ ≤ L * m * (K * A.card) := low
      _ = K * (L * (A.card * m)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (lower.trans upper)
  by_contra! h
  have ht := Nat.mul_lt_mul_of_pos_right threshold (show 0 < m ^ 2 by positivity)
  have hc := Nat.mul_lt_mul_of_pos_right h (show 0 < L by omega)
  nlinarith only [ht, hc, lower']
