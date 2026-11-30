import Mathlib

/-!
# A proposed relation between complete elliptic integrals

J Lundqvist, Relation between full elliptic integrals of the first and third kind.
https://mathoverflow.net/questions/14898

This is the five-term identity as posted, using the parameter m = k². The
parameters lie in the strict positive Ronkin chamber, and the inequalities
on m and the characteristics ensure the real integrals have no poles.
-/

namespace OMA.S_mo_14898

noncomputable def kernel (n m x : ℝ) : ℝ :=
  1 / ((1 - n * Real.sin x ^ 2) * Real.sqrt (1 - m * Real.sin x ^ 2))

noncomputable def ellipticPi (n m : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), kernel n m x

noncomputable def ellipticK (m : ℝ) : ℝ := ellipticPi 0 m

noncomputable def modulusSq (a b c : ℝ) : ℝ :=
  (1 + a + b - c) * (1 + a - b + c) * (1 - a + b + c) * (-1 + a + b + c) /
    (16 * a * b * c)

noncomputable def firstCharacteristic (a b c : ℝ) : ℝ :=
  (1 + a - b + c) * (-1 + a + b + c) / (4 * a * c)

noncomputable def secondCharacteristic (a b c : ℝ) : ℝ :=
  firstCharacteristic a b c * (a - c) ^ 2 / (1 - b) ^ 2

noncomputable def thirdCharacteristic (a b c : ℝ) : ℝ :=
  (1 - a + b + c) * (-1 + a + b + c) / (4 * a * c)

noncomputable def fourthCharacteristic (a b c : ℝ) : ℝ :=
  thirdCharacteristic a b c * (b - c) ^ 2 / (1 - a) ^ 2

noncomputable def relation (a b c : ℝ) : ℝ :=
  let m := modulusSq a b c
  (2 * (1 + a + b - c) * (1 - a - b + c) * (a - b) / ((a - c) * (b - c))) *
      ellipticK m
    + (1 - a - b + c) * (1 + a - b - c) * ellipticPi (firstCharacteristic a b c) m
    + ((a + c) * (1 + b) * (1 - a - b + c) * (-1 - a + b + c) / ((a - c) * (b - 1))) *
      ellipticPi (secondCharacteristic a b c) m
    + (1 - a - b + c) * (-1 + a + b + c) * ellipticPi (thirdCharacteristic a b c) m
    + ((1 + a) * (b + c) * (-1 - a + b + c) * (-1 + a + b - c) / ((1 - a) * (c - b))) *
      ellipticPi (fourthCharacteristic a b c) m

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    1 < a + b + c → b + c < 1 + a → a + c < 1 + b → a + b < 1 + c →
    a ≠ c → b ≠ c → a ≠ 1 → b ≠ 1 →
    0 < modulusSq a b c → modulusSq a b c < 1 →
    firstCharacteristic a b c < 1 → secondCharacteristic a b c < 1 →
    thirdCharacteristic a b c < 1 → fourthCharacteristic a b c < 1 →
    relation a b c = 0 := by
  sorry

end OMA.S_mo_14898
