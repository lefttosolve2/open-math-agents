import OMAReductions.R_oeis_a205510_R1

-- Credit: @eltociear
-- Let X = 8 N + 3. A prime power x = p ^ k ≤ X that is not prime has k ≥ 2, so p ≤ √X and
-- k ≤ log₂ X: x lies in the image of (p, k) ↦ p ^ k on [0, √X] × [0, log₂ X]. The maps
-- m ↦ 4 m + 1 and m ↦ 4 m + 3 are injective and land in [0, X] for m ∈ (N, 2 N], so each of the two
-- kinds of m numbers at most (√X + 1)(log₂ X + 1).

namespace OMA.A205510H2

private lemma mem_img {X x : ℕ} (hxX : x ≤ X) (hP : IsPrimePow x) (hnp : ¬ x.Prime) :
    x ∈ ((Finset.range (Nat.sqrt X + 1)) ×ˢ (Finset.range (Nat.log 2 X + 1))).image
      (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hP
  have hk2 : 2 ≤ k := by
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | h
    · exact absurd (by simpa using hp) hnp
    · exact h
  rw [Finset.mem_image]
  refine ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
    Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩, rfl⟩
  · apply Nat.le_sqrt.mpr
    calc p * p = p ^ 2 := (sq p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      _ ≤ X := hxX
  · apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      _ ≤ X := hxX

private lemma part (N i : ℕ) (hi : i ≤ 3) :
    ((Finset.Ioc N (2 * N)).filter fun m => IsPrimePow (4 * m + i) ∧ ¬ Nat.Prime (4 * m + i)).card
      ≤ (Nat.sqrt (8 * N + 3) + 1) * (Nat.log 2 (8 * N + 3) + 1) := by
  have hinj : Set.InjOn (fun m => 4 * m + i)
      ((Finset.Ioc N (2 * N)).filter fun m => IsPrimePow (4 * m + i) ∧ ¬ Nat.Prime (4 * m + i)) :=
    fun a _ b _ h => by
      simp only at h
      omega
  rw [← Finset.card_image_of_injOn hinj]
  calc _ ≤ (((Finset.range (Nat.sqrt (8 * N + 3) + 1)) ×ˢ
          (Finset.range (Nat.log 2 (8 * N + 3) + 1))).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_filter, Finset.mem_Ioc] at hm
        exact mem_img (by omega) hm.2.1 hm.2.2
    _ ≤ _ := Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range, Finset.card_range])

end OMA.A205510H2

theorem OMA.solution : OMA.R_oeis_a205510_R1.H2 := by
  intro N
  have h1 := OMA.A205510H2.part N 1 (by norm_num)
  have h3 := OMA.A205510H2.part N 3 (by norm_num)
  calc _ ≤ ((Finset.Ioc N (2 * N)).filter fun m => IsPrimePow (4 * m + 1) ∧ ¬ Nat.Prime (4 * m + 1)).card
        + ((Finset.Ioc N (2 * N)).filter fun m => IsPrimePow (4 * m + 3) ∧ ¬ Nat.Prime (4 * m + 3)).card := by
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_union] at hm ⊢
        tauto
    _ ≤ (Nat.sqrt (8 * N + 3) + 1) * (Nat.log 2 (8 * N + 3) + 1)
        + (Nat.sqrt (8 * N + 3) + 1) * (Nat.log 2 (8 * N + 3) + 1) := add_le_add h1 h3
    _ = _ := by ring
