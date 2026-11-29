import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H3_R1_H2_R1

-- With boundedly many blocks the product of the abundancy factors can
-- equal two for only finitely many sorted tuples of block sizes.
-- Here b is one additional block, of arbitrary size.
def H1 : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ m b : ℕ, 0 < b → m.primeFactors.card ≤ B →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + b) =
      2 * m * b → padicValNat 2 m ≤ A

-- Bound the number of cofactor blocks when an oversized prime is shared.
-- The two contributing blocks can be detected by counting a single fiber.
def H2 : Prop :=
  ∃ B : ℕ, ∀ m q k : ℕ, q.Prime → ¬ q ∣ m → 0 < k →
    2 * padicValNat 2 m < q →
    2 ≤ (m.primeFactors.filter (fun p => q ∣ 1 + p ^ m.factorization p)).card →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + q ^ (k + k)) =
      2 * m * q ^ (k + k) → m.primeFactors.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H3_R1.H2 := by
  rintro hfin ⟨B, hcount⟩
  obtain ⟨A, hA⟩ := hfin B
  refine ⟨A, ?_⟩
  intro m hm
  dsimp only
  intro q k hq hcop hk hpos heq p hp r hr hpr hd
  by_contra! hlarge
  let s := ∏ t ∈ m.primeFactors, (1 + t ^ m.factorization t)
  let b := q ^ (k + k)
  change 0 < 2 * m - s at hpos
  change (2 * m - s) * b = s at heq
  have hsum : s * (1 + b) = 2 * m * b := by
    calc
      s * (1 + b) = (2 * m - s) * b + s * b := by rw [heq]; ring
      _ = (2 * m - s + s) * b := by ring
      _ = 2 * m * b := by rw [Nat.sub_add_cancel (by omega : s ≤ 2 * m)]
  have hfiber : 1 < (m.primeFactors.filter (fun t => q ∣ 1 + t ^ m.factorization t)).card :=
    Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, dvd_trans hd (Nat.gcd_dvd_left _ _)⟩,
      r, Finset.mem_filter.mpr ⟨hr, dvd_trans hd (Nat.gcd_dvd_right _ _)⟩, hpr⟩
  have hc := hcount m q k hq hcop hk hlarge hfiber hsum
  exact (Nat.not_le_of_gt hm) (hA m b (pow_pos hq.pos _) hc hsum)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H3_R1_H2_R1
