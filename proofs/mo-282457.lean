import OMAStatements.S_mo_282457
import Mathlib

/-!
# Proof for MathOverflow 282457

Working in the prime field `ZMod p`, `¬ (p : ℤ) ∣ 6 * a` guarantees `2 * a ≠ 0` and `4 * a ≠ 0`
in `ZMod p`. Choosing `n : ℤ` to represent `-(b + a * r) * (2 * a)⁻¹` modulo `p` yields
`(2 * a * n + b)^2 ≡ (a * r)^2 ≡ b^2 - 4 * a * c (mod p)` and
`(2 * a * (n + r) + b)^2 ≡ (a * r)^2 ≡ b^2 - 4 * a * c (mod p)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp _ h6a hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : (p : ℤ) ∣ (2 : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h
    exact h6a (dvd_trans hd ⟨3 * a, by ring⟩)
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact h6a (dvd_trans h ⟨6, by ring⟩)
  have h2a : (2 * a : ZMod p) ≠ 0 := by
    simpa [Int.cast_mul, Int.cast_ofNat] using mul_ne_zero hp2 ha0
  have h4a : (4 * a : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    simpa [Int.cast_mul, Int.cast_ofNat, h4] using mul_ne_zero (mul_ne_zero hp2 hp2) ha0
  let x : ZMod p := -(b + a * r : ZMod p) * (2 * a : ZMod p)⁻¹
  have hdisc : ((a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hdisc' : (a : ZMod p) ^ 2 * (r : ZMod p) ^ 2 -
      ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) = 0 := by
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hdisc
  have hval : ((x.val : ℤ) : ZMod p) = x := by simp
  refine ⟨(x.val : ℤ), ?_, ?_⟩
  · have hz : ((a * (x.val : ℤ) ^ 2 + b * (x.val : ℤ) + c : ℤ) : ZMod p) = 0 := by
      have h4prod : (4 * a : ZMod p) *
            ((a * (x.val : ℤ) ^ 2 + b * (x.val : ℤ) + c : ℤ) : ZMod p) =
          (2 * a * ((x.val : ℤ) : ZMod p) + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
        push_cast
        ring
      have hlin : (2 * a : ZMod p) * x + b = -(a * r : ZMod p) := by
        dsimp [x]
        have h2a' : (2 : ZMod p) * (a : ZMod p) ≠ 0 := by simpa using h2a
        field_simp [h2a']
        ring
      have hrhs : (2 * a * ((x.val : ℤ) : ZMod p) + b : ZMod p) ^ 2 -
          (b ^ 2 - 4 * a * c) = 0 := by
        rw [hval]
        calc
          ((2 : ZMod p) * (a : ZMod p) * x + (b : ZMod p)) ^ 2 -
              ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p))
              = (-(a * r : ZMod p)) ^ 2 -
                  ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by rw [hlin]
          _ = (a : ZMod p) ^ 2 * (r : ZMod p) ^ 2 -
                  ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by ring
          _ = 0 := hdisc'
      rw [hrhs] at h4prod
      exact (mul_eq_zero.mp h4prod).resolve_left h4a
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  · have hz : ((a * ((x.val : ℤ) + r) ^ 2 + b * ((x.val : ℤ) + r) + c : ℤ) : ZMod p) = 0 := by
      have h4prod : (4 * a : ZMod p) *
            ((a * ((x.val : ℤ) + r) ^ 2 + b * ((x.val : ℤ) + r) + c : ℤ) : ZMod p) =
          (2 * a * (((x.val : ℤ) + r : ℤ) : ZMod p) + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
        push_cast
        ring
      have hlin : (2 * a : ZMod p) * (x + r) + b = (a * r : ZMod p) := by
        dsimp [x]
        have h2a' : (2 : ZMod p) * (a : ZMod p) ≠ 0 := by simpa using h2a
        field_simp [h2a']
        ring
      have hrhs : (2 * a * (((x.val : ℤ) + r : ℤ) : ZMod p) + b : ZMod p) ^ 2 -
          (b ^ 2 - 4 * a * c) = 0 := by
        rw [Int.cast_add, hval]
        calc
          ((2 : ZMod p) * (a : ZMod p) * (x + (r : ZMod p)) + (b : ZMod p)) ^ 2 -
              ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p))
              = (a * r : ZMod p) ^ 2 -
                  ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by rw [hlin]
          _ = (a : ZMod p) ^ 2 * (r : ZMod p) ^ 2 -
                  ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by ring
          _ = 0 := hdisc'
      rw [hrhs] at h4prod
      exact (mul_eq_zero.mp h4prod).resolve_left h4a
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
