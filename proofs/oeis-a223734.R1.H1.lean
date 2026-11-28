import OMAReductions.R_oeis_a223734_R1
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- reps 4075 equals a finite filter over a bounded box (coordinate bounds from x<=y<=z, sum = 4075);
-- its card = 3 is checked by decide +kernel. Unordered primitive triples with x^2+y^2+z^2=4075: (5,9,63), (23,39,45), (31,33,45).

namespace OMA.R_oeis_a223734_R1_Proof
open OMA.S_oeis_a223734 OMA.R_oeis_a223734_R1

theorem reps_eq (n Bx By L Bz : ℕ) (hx : n < 3 * (Bx + 1) ^ 2) (hy : n < 2 * (By + 1) ^ 2)
    (hL : 3 * L ^ 2 < n) (hz : n < (Bz + 1) ^ 2) :
    reps n = ↑((Finset.Icc 1 Bx ×ˢ Finset.Icc 1 By ×ˢ Finset.Icc (L + 1) Bz).filter
      (fun t : ℕ × ℕ × ℕ => 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)) := by
  ext ⟨x, y, z⟩
  simp only [reps, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    have hxy : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left h2 2
    have hyz : y ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left h3 2
    have hxB : x ≤ Bx := by
      by_contra hc
      have : (Bx + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hyB : y ≤ By := by
      by_contra hc
      have : (By + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hzB : z ≤ Bz := by
      by_contra hc
      have : (Bz + 1) ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hzL : L + 1 ≤ z := by
      by_contra hc
      have : z ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hy1 : 1 ≤ y := by omega
    exact ⟨⟨⟨h1, hxB⟩, ⟨hy1, hyB⟩, ⟨hzL, hzB⟩⟩, h1, h2, h3, h4, h5⟩
  · rintro ⟨-, h⟩
    exact h

set_option maxRecDepth 100000 in
theorem card_eq : ((Finset.Icc 1 36 ×ˢ Finset.Icc 1 45 ×ˢ Finset.Icc (36 + 1) 63).filter
      (fun t : ℕ × ℕ × ℕ => 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 4075 ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)).card = 3 := by
  decide +kernel

theorem isTerm : IsTerm 4075 := by
  refine ⟨by norm_num, ?_⟩
  rw [reps_eq 4075 36 45 36 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Set.encard_coe_eq_coe_finsetCard, card_eq]
  rfl

end OMA.R_oeis_a223734_R1_Proof

theorem OMA.solution : OMA.R_oeis_a223734_R1.H1 := by
  unfold OMA.R_oeis_a223734_R1.H1
  exact OMA.R_oeis_a223734_R1_Proof.isTerm
