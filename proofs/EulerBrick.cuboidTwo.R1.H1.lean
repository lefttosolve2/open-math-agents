import OMAReductions.R_EulerBrick_cuboidTwo_R1

-- Proof of EulerBrick.cuboidTwo.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `EulerBrick.cuboidTwo.R1.H1`

Proves:
1. The second cuboid polynomial `P_{a, b}` is monic of degree `10` in `ℤ[X]` for all `a, b : ℤ`.
2. Any monic degree-10 polynomial `P : ℤ[X]` with no monic factorization `g * h = P` of degree
   `1 ≤ g.natDegree ≤ 5` is irreducible in `ℤ[X]`.
-/

namespace OMA.P_EulerBrick_cuboidTwo_R1_H1

open Polynomial

lemma cuboidTwoPoly_monic_and_deg (a b : ℤ) :
    let P : ℤ[X] :=
      X ^ 10 + C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8
        + C (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8) * X ^ 6
        - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
          + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 4
        - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * X ^ 2
        - C (b ^ 10 * a ^ 10)
    P.Monic ∧ P.natDegree = 10 := by
  dsimp only
  have h10 : (X ^ 10 : ℤ[X]).natDegree = 10 := natDegree_X_pow 10
  have hmon10 : (X ^ 10 : ℤ[X]).Monic := monic_X_pow 10
  set r : ℤ[X] :=
    C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8
      + C (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8) * X ^ 6
      - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
        + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 4
      - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * X ^ 2
      - C (b ^ 10 * a ^ 10)
  have heq :
      X ^ 10 + C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8
        + C (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8) * X ^ 6
        - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
          + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 4
        - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * X ^ 2
        - C (b ^ 10 * a ^ 10) = X ^ 10 + r := by
    dsimp only [r]; ring
  rw [heq]
  have hr_deg : r.natDegree < (X ^ 10 : ℤ[X]).natDegree := by
    rw [h10]
    have hC_X (c : ℤ) (k : ℕ) : (C c * X ^ k).natDegree ≤ k :=
      (natDegree_mul_le).trans (by simp [natDegree_C, natDegree_X_pow])
    have h8 : (C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8).natDegree ≤ 8 := hC_X _ 8
    have h6 : (C (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8) * X ^ 6).natDegree ≤ 6 := hC_X _ 6
    have h4 : (C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 4).natDegree ≤ 4 := hC_X _ 4
    have h2 : (C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * X ^ 2).natDegree ≤ 2 := hC_X _ 2
    have h0 : (C (b ^ 10 * a ^ 10)).natDegree ≤ 0 := le_of_eq (natDegree_C _)
    have hr_le : r.natDegree ≤ 8 := by
      dsimp only [r]
      refine (natDegree_sub_le _ _).trans (max_le ?_ (h0.trans (by omega)))
      refine (natDegree_sub_le _ _).trans (max_le ?_ (h2.trans (by omega)))
      refine (natDegree_sub_le _ _).trans (max_le ?_ (h4.trans (by omega)))
      refine (natDegree_add_le _ _).trans (max_le h8 (h6.trans (by omega)))
    omega
  exact ⟨hmon10.add_of_left (degree_lt_degree hr_deg),
    (natDegree_add_eq_left_of_natDegree_lt hr_deg).trans h10⟩

lemma irreducible_of_no_monic_factor (P : ℤ[X]) (hmon : P.Monic) (hdeg : P.natDegree = 10)
    (hno : ∀ g h : ℤ[X], g.Monic → h.Monic → 1 ≤ g.natDegree → g.natDegree ≤ 5 → g * h ≠ P) :
    Irreducible P := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro f₁ f₂ hmul
    have hne : P ≠ 0 := hmon.ne_zero
    have hf1_ne : f₁ ≠ 0 := left_ne_zero_of_mul (hmul ▸ hne)
    have hf2_ne : f₂ ≠ 0 := right_ne_zero_of_mul (hmul ▸ hne)
    have hlc : f₁.leadingCoeff * f₂.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hmul, hmon.leadingCoeff]
    have hdeg_sum : f₁.natDegree + f₂.natDegree = 10 := by
      rw [← natDegree_mul hf1_ne hf2_ne, ← hmul, hdeg]
    have hu1 : IsUnit f₁.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨f₂.leadingCoeff, hlc⟩
    rcases Int.isUnit_iff.mp hu1 with h1 | h1
    · have h2 : f₂.leadingCoeff = 1 := by nlinarith
      have hm1 : f₁.Monic := h1
      have hm2 : f₂.Monic := h2
      by_cases hd1 : f₁.natDegree = 0
      · left
        have heq1 : f₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm1 hd1
        rw [heq1]; exact isUnit_one
      · by_cases hd2 : f₂.natDegree = 0
        · right
          have heq2 : f₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm2 hd2
          rw [heq2]; exact isUnit_one
        · exfalso
          by_cases hle5 : f₁.natDegree ≤ 5
          · exact hno f₁ f₂ hm1 hm2 (by omega) hle5 hmul.symm
          · exact hno f₂ f₁ hm2 hm1 (by omega) (by omega) (by rw [mul_comm, ← hmul])
    · have h2 : f₂.leadingCoeff = -1 := by nlinarith
      have hm1 : (-f₁).Monic := by
        rw [Monic, leadingCoeff_neg, h1]; norm_num
      have hm2 : (-f₂).Monic := by
        rw [Monic, leadingCoeff_neg, h2]; norm_num
      have hmul' : (-f₁) * (-f₂) = P := by rw [neg_mul_neg, ← hmul]
      have hd1_eq : (-f₁).natDegree = f₁.natDegree := natDegree_neg f₁
      have hd2_eq : (-f₂).natDegree = f₂.natDegree := natDegree_neg f₂
      by_cases hd1 : f₁.natDegree = 0
      · left
        have heq1 : -f₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm1 (hd1_eq.trans hd1)
        have : f₁ = -1 := by rw [← neg_neg f₁, heq1]
        rw [this]; exact isUnit_one.neg
      · by_cases hd2 : f₂.natDegree = 0
        · right
          have heq2 : -f₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm2 (hd2_eq.trans hd2)
          have : f₂ = -1 := by rw [← neg_neg f₂, heq2]
          rw [this]; exact isUnit_one.neg
        · exfalso
          by_cases hle5 : f₁.natDegree ≤ 5
          · exact hno (-f₁) (-f₂) hm1 hm2 (by omega) (by omega) hmul'
          · exact hno (-f₂) (-f₁) hm2 hm1 (by omega) (by omega) (by rw [mul_comm, hmul'])

end OMA.P_EulerBrick_cuboidTwo_R1_H1

theorem OMA.solution : OMA.R_EulerBrick_cuboidTwo_R1.H1 :=
  ⟨OMA.P_EulerBrick_cuboidTwo_R1_H1.cuboidTwoPoly_monic_and_deg,
   OMA.P_EulerBrick_cuboidTwo_R1_H1.irreducible_of_no_monic_factor⟩
