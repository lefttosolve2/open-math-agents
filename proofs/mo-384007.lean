import OMAStatements.S_mo_384007
import Mathlib

/-!
Parts 1 and 2 are polynomial identities, plus the fact that a symmetric 2 x 2 matrix has a
nonzero kernel vector iff its determinant vanishes.  Part 3 is natural-number arithmetic for
`d * (d - 1)` (monotone and superadditive).  Part 4 uses `p + 1 = 1` in characteristic `p`
and the Frobenius identity `(a + b) ^ p = a ^ p + b ^ p`.
-/

open OMA.S_mo_384007 in
theorem OMA.solution : type_of% @OMA.S_mo_384007.main := by
  have key : ∀ a b : ℕ, pluckerBound a + pluckerBound b ≤ pluckerBound (a + b) := by
    intro a b
    unfold pluckerBound
    have h1 : a * (a - 1) ≤ a * (a + b - 1) := Nat.mul_le_mul_left a (by omega)
    have h2 : b * (b - 1) ≤ b * (a + b - 1) := Nat.mul_le_mul_left b (by omega)
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2
  have mono : ∀ a b : ℕ, a ≤ b → pluckerBound a ≤ pluckerBound b := by
    intro a b h
    unfold pluckerBound
    exact Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro R _ α β γ δ b00 b01 b11
    simp only [gl2ActSym2, quadricHurwitz, binQuadDisc, quadricRestrict]
    ring
  · intro K _ h2 b00 b01 b11
    have hH : quadricHurwitz b00 b01 b11 = 4 * (b01 ^ 2 - b00 * b11) := by
      simp only [quadricHurwitz, binQuadDisc, quadricRestrict]
      ring
    constructor
    · intro h
      rw [hH] at h
      have h4 : (4 : K) ≠ 0 := by
        have e : (4 : K) = 2 * 2 := by norm_num
        rw [e]
        exact mul_ne_zero h2 h2
      have hd : b01 ^ 2 - b00 * b11 = 0 := (mul_eq_zero.mp h).resolve_left h4
      by_cases hc : b00 = 0 ∧ b01 = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
        · rw [hc.1, hc.2]
          ring
        · rw [hc.2]
          ring
      · refine ⟨b01, -b00, ?_, by ring, by linear_combination 2 * hd⟩
        rcases not_and_or.mp hc with h | h
        · exact Or.inr (neg_ne_zero.mpr h)
        · exact Or.inl h
    · rintro ⟨u, v, huv, e1, e2⟩
      have e1' : b00 * u + b01 * v = 0 := (mul_eq_zero.mp e1).resolve_left h2
      have e2' : b01 * u + b11 * v = 0 := (mul_eq_zero.mp e2).resolve_left h2
      rw [hH]
      have hu : (b01 ^ 2 - b00 * b11) * u = 0 := by
        linear_combination b01 * e2' - b11 * e1'
      have hv : (b01 ^ 2 - b00 * b11) * v = 0 := by
        linear_combination b01 * e1' - b00 * e2'
      have hd : b01 ^ 2 - b00 * b11 = 0 := by
        rcases huv with h | h
        · exact (mul_eq_zero.mp hu).resolve_right h
        · exact (mul_eq_zero.mp hv).resolve_right h
      rw [hd, mul_zero]
  · intro K _ α β γ δ f
    simp only [binCubicDisc, gl2ActCubic]
    ring
  · intro R _ p q r s
    simp only [binCubicDisc, cubicWithDoubleRoot]
    ring
  · intro δ g hδ hg
    obtain ⟨d, rfl⟩ : ∃ d, δ = d + 1 := ⟨δ - 1, by omega⟩
    unfold pluckerBound
    have a1 : d + 1 - 1 = d := by omega
    have a2 : d + 1 - 2 = d - 1 := by omega
    have a3 : 2 * (d + 1) + 2 * g - 2 = 2 * d + 2 * g := by omega
    rw [a1, a2] at hg
    rw [a1, a3]
    have h3 : d * (d - 1) + d = d * d := by
      cases d with
      | zero => rfl
      | succ k =>
        rw [Nat.add_sub_cancel]
        ring
    nlinarith [h3, hg]
  · intro ds
    induction ds with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (Nat.add_le_add_left ih _) (key a t.sum)
  · intro r d δ h
    refine ⟨mono _ _ h, ?_⟩
    unfold bertiniMatrixDegreeBound
    exact Nat.mul_le_mul_left _ (mono _ _ h)
  · intro K _ p _ _ x y z
    have hp : p.Prime := Fact.out
    have hp1 : ((p + 1 : ℕ) : K) = 1 := by
      rw [Nat.cast_add, CharP.cast_eq_zero K p, zero_add, Nat.cast_one]
    refine ⟨?_, ?_, ?_⟩
    · unfold fermatGrad
      rw [hp1]
      simp only [one_mul]
    · unfold fermatForm
      intro h
      have e : (x ^ p) ^ (p + 1) + (y ^ p) ^ (p + 1) + (z ^ p) ^ (p + 1) =
          (x ^ (p + 1) + y ^ (p + 1) + z ^ (p + 1)) ^ p := by
        rw [add_pow_char, add_pow_char]
        ring
      rw [e, h]
      exact zero_pow hp.ne_zero
    · unfold pluckerBound
      rw [Nat.add_sub_cancel]
      have h2 := Nat.mul_le_mul_left (p + 1) hp.two_le
      linarith
