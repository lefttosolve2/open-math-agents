import OMAStatements.S_mo_282457
import Mathlib

-- Credit: @Oceanswave

/-!
Degree-2 close-roots lemma modulo a prime `p ∤ 6a` (`mo-282457`).

Working in the field `ZMod p`, the hypothesis `p ∤ 6a` gives `2a ≠ 0` and `4a ≠ 0`.
Lifting `-(b + a * r) * (2 * a)⁻¹ ∈ ZMod p` to an integer `n` yields
`2an + b ≡ -ar (mod p)` and `2a(n + r) + b ≡ ar (mod p)`. Completing the square via
`4a(a y² + b y + c) = (2ay + b)² - (b² - 4ac)` then shows that both `f(n)` and `f(n + r)`
are divisible by `p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp _ h6a hdisc
  have : Fact p.Prime := ⟨hp⟩
  have h6a' : ((6 * a : ℤ) : ZMod p) ≠ 0 := by
    intro h
    exact h6a ((ZMod.intCast_zmod_eq_zero_iff_dvd (6 * a) p).mp h)
  have h2a : (2 : ZMod p) * (a : ZMod p) ≠ 0 := by
    intro h
    apply h6a'
    push_cast
    calc
      (6 : ZMod p) * (a : ZMod p) = 3 * ((2 : ZMod p) * (a : ZMod p)) := by ring
      _ = 0 := by rw [h, mul_zero]
  have h2 : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul h2a
  have h4a : (4 : ZMod p) * (a : ZMod p) ≠ 0 := by
    have h : (2 : ZMod p) * ((2 : ZMod p) * (a : ZMod p)) ≠ 0 := mul_ne_zero h2 h2a
    rwa [show (2 : ZMod p) * ((2 : ZMod p) * (a : ZMod p)) = 4 * (a : ZMod p) by ring] at h
  have hdisc' : ((a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdisc
  push_cast at hdisc'
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective
    (-((b : ZMod p) + (a : ZMod p) * (r : ZMod p)) * ((2 : ZMod p) * (a : ZMod p))⁻¹)
  have h2an : (2 : ZMod p) * (a : ZMod p) * (n : ZMod p) =
      -((b : ZMod p) + (a : ZMod p) * (r : ZMod p)) := by
    rw [hn, mul_comm ((2 : ZMod p) * (a : ZMod p)), mul_assoc, inv_mul_cancel₀ h2a, mul_one]
  refine ⟨n, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmul : (4 : ZMod p) * (a : ZMod p) * ((a * n ^ 2 + b * n + c : ℤ) : ZMod p) = 0 := by
      push_cast
      calc
        4 * (a : ZMod p) *
            ((a : ZMod p) * (n : ZMod p) ^ 2 + (b : ZMod p) * (n : ZMod p) + (c : ZMod p))
            = (2 * (a : ZMod p) * (n : ZMod p) + (b : ZMod p)) ^ 2 -
                ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by ring
        _ = (-(a : ZMod p) * (r : ZMod p)) ^ 2 -
              ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by
            rw [h2an]; ring
        _ = (a : ZMod p) ^ 2 * (r : ZMod p) ^ 2 -
              ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by ring
        _ = 0 := hdisc'
    exact (mul_eq_zero.mp hmul).resolve_left h4a
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmul :
        (4 : ZMod p) * (a : ZMod p) * ((a * (n + r) ^ 2 + b * (n + r) + c : ℤ) : ZMod p) = 0 := by
      push_cast
      calc
        4 * (a : ZMod p) *
            ((a : ZMod p) * ((n : ZMod p) + (r : ZMod p)) ^ 2 +
              (b : ZMod p) * ((n : ZMod p) + (r : ZMod p)) + (c : ZMod p))
            = (2 * (a : ZMod p) * (n : ZMod p) + 2 * (a : ZMod p) * (r : ZMod p) +
                (b : ZMod p)) ^ 2 -
                ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by ring
        _ = ((a : ZMod p) * (r : ZMod p)) ^ 2 -
              ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by
            rw [h2an]; ring
        _ = (a : ZMod p) ^ 2 * (r : ZMod p) ^ 2 -
              ((b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p)) := by ring
        _ = 0 := hdisc'
    exact (mul_eq_zero.mp hmul).resolve_left h4a
