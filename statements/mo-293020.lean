import Mathlib

/-!
# Simulate coin tossing by die tossing

Source: https://mathoverflow.net/questions/293020
Credit: @marcusbuffett

The exact L¹ distance is computed by the recurrence for the number of
ways to reach a sum after independent fair draws. A fair coin is the
two-sided case. The recurrence works for all toss counts and all positive
numbers of pairs of die faces, including mismatched parities.
-/

namespace OMA.S_mo_293020

def face {k : ℕ} (i : Fin (2 * k)) : ℤ := 2 * (i.val : ℤ) + 1 - 2 * (k : ℤ)

def total {k m : ℕ} (x : Fin m → Fin (2 * k)) : ℤ := ∑ i, face (x i)

def ways (k : ℕ) : ℕ → ℤ → ℕ
  | 0, s => if s = 0 then 1 else 0
  | m + 1, s => ∑ j : Fin (2 * k), ways k m (s - face j)

noncomputable def mass (k m : ℕ) (s : ℤ) : ℚ :=
  (Nat.card {x : Fin m → Fin (2 * k) // total x = s} : ℚ) / (2 * (k : ℚ)) ^ m

theorem main :
    (∀ (k m : ℕ) (s : ℤ),
      Nat.card {x : Fin m → Fin (2 * k) // total x = s} = ways k m s) ∧
    (∀ (n m k : ℕ), 0 < k →
      let B := max (n : ℤ) (m * (2 * (k : ℤ) - 1))
      (∑' s : ℤ, |mass 1 n s - mass k m s|) =
        ∑ s ∈ Finset.Icc (-B) B,
          |(ways 1 n s : ℚ) / 2 ^ n - (ways k m s : ℚ) / (2 * (k : ℚ)) ^ m|) := by
  sorry

end OMA.S_mo_293020
