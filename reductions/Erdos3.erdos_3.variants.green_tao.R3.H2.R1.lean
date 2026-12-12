import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R3

/-!
At density strictly above 2^(-j-1), seek a shorter interval supporting
a four-term-progression-free set above the next density threshold.
A fixed factor loss in logarithmic length can be absorbed by enlarging k.
Strict thresholds make the final density level impossible even for a full interval.
-/

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R3_H2_R1


/-- Attainment of the extremal cardinality. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ A : Finset ℕ, (A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree 4) ∧ A.card = Erdos3.r 4 N

/-- One density increment with a uniform power lower bound on the new length. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ (j N : ℕ) (A : Finset ℕ), (A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree 4) →
    N < 2 ^ (j + 1) * A.card → (2 ^ k) ^ (j + 1) < Nat.log 2 N →
    ∃ (M : ℕ) (B : Finset ℕ), M < N ∧ (B ⊆ Finset.Icc 1 M ∧ (B : Set ℕ).IsAPOfLengthFree 4) ∧ M < 2 ^ j * B.card ∧
      Nat.log 2 N ≤ 2 ^ k * Nat.log 2 M

lemma attained : H1 := by
  intro N
  let s := {n : ℕ | ∃ A : Finset ℕ, (A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree 4) ∧ A.card = n}
  have hn : s.Nonempty := by
    refine ⟨0, ∅, ⟨Finset.empty_subset _, ?_⟩, rfl⟩
    intro t ht hap
    have he : t = ∅ := Set.eq_empty_of_subset_empty (by simpa using ht)
    subst t
    exact (Set.not_isAPOfLength_empty (by norm_num) hap).elim
  have hb : BddAbove s := by
    refine ⟨N, ?_⟩
    rintro n ⟨A, hA, rfl⟩
    exact (Finset.card_le_card hA.1).trans_eq (Nat.card_Icc _ _)
  obtain ⟨A, hA, ha⟩ := Nat.sSup_mem hn hb
  refine ⟨A, hA, ha.trans ?_⟩
  unfold Erdos3.r Set.IsAPOfLengthFree.maxCard
  congr 1
  ext n
  simp [s, and_comm]

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_green_tao_R3.H2 := by
  rintro hmax ⟨k, hk, step⟩
  have bound (j N : ℕ) (A : Finset ℕ) (hf : (A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree 4))
      (hd : N < 2 ^ j * A.card) : Nat.log 2 N ≤ (2 ^ k) ^ j := by
    induction j generalizing N A with
    | zero =>
      have hc := (Finset.card_le_card hf.1).trans_eq (Nat.card_Icc _ _)
      simp only [pow_zero, one_mul] at hd
      exact (hd.not_ge hc).elim
    | succ j ih =>
      by_contra! h
      obtain ⟨M, B, _, hb, hm, hl⟩ := step j N A hf hd h
      apply h.not_ge
      rw [pow_succ']
      exact hl.trans (Nat.mul_le_mul_left _ (ih M B hb hm))
  refine ⟨k, 2, 1, hk, ?_⟩
  intro N _
  obtain ⟨A, hf, ha⟩ := hmax N
  rw [← ha]
  by_cases hz : A.card = 0
  · simp [hz, zero_pow hk.ne']
  have hex : ∃ j : ℕ, N < 2 ^ j * A.card :=
    ⟨N, (Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz))⟩
  have hd := Nat.find_spec hex
  have hc : 2 ^ Nat.find hex * A.card ≤ 2 * N := by
    cases hj : Nat.find hex with
    | zero =>
      have h := (Finset.card_le_card hf.1).trans_eq (Nat.card_Icc _ _)
      simp only [pow_zero, one_mul]
      omega
    | succ j =>
      have h : 2 ^ j * A.card ≤ N :=
        le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega))
      rw [pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left _ h
  calc
    _ ≤ A.card ^ k * (2 ^ k) ^ Nat.find hex :=
      Nat.mul_le_mul_left _ (bound _ N A hf hd)
    _ = (2 ^ Nat.find hex * A.card) ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k, mul_comm]
    _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left hc k
    _ = _ := mul_pow _ _ _

end OMA.R_Erdos3_erdos_3_variants_green_tao_R3_H2_R1
