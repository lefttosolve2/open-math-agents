import Mathlib

/-!
# The tower labels determine the starting point of a rotation

MathOverflow question 227180, asked by Stéphane Laurent.
https://mathoverflow.net/questions/227180/iterative-renormalizations-of-a-rotation
The positive labels count the translates of the tower base interval, zero
labels that interval, and minus one labels the singleton-class interval.
Half-open blocks assign the endpoints omitted by the open-interval description.
For steps above one half the coordinates are reflected, so both towers use
the same formulas.
-/

namespace OMA.S_mo_227180

noncomputable section

def orient (θ x : ℝ) : ℝ :=
  if θ < 1 / 2 then x else 1 - x

def shortStep (θ : ℝ) : ℝ := orient θ θ

def height (φ : ℝ) : ℤ := ⌊φ⁻¹⌋ - 1

def baseLength (φ : ℝ) : ℝ := 1 - (height φ : ℝ) * φ

def block (φ u : ℝ) : ℤ :=
  if u < (height φ : ℝ) * φ then ⌊u / φ⌋ + 1
  else if u < 1 - φ then -1 else 0

def shift (φ : ℝ) (i : ℤ) : ℝ := if 0 < i then 1 - (i : ℝ) * φ else 0

def renormalize (s : ℝ × ℝ) : ℝ × ℝ :=
  let φ := shortStep s.1
  let u := orient s.1 s.2
  (orient s.1 (φ / baseLength φ),
    orient s.1 ((u + shift φ (block φ u) - (height φ : ℝ) * φ) / baseLength φ))

def orbit (θ x : ℝ) (n : ℕ) : ℝ × ℝ := renormalize^[n] (θ, x)

def label (s : ℝ × ℝ) : ℤ := block (shortStep s.1) (orient s.1 s.2)

theorem main :
    ∀ θ : ℝ, Irrational θ → θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        (∀ n : ℕ, label (orbit θ x n) = label (orbit θ y n)) → x = y := by
  sorry

end

end OMA.S_mo_227180
