import OMAReductions.R_oeis_a272336_R1

/-!
# Binary norm forms for the restricted four-square problem A272336

The triples `(v, 2v, v)`, `(v, v, 3v)`, and `(v, 2v, 3v)` make
`x^4 + y^3*z` a square. Their squared lengths are `6v²`, `11v²`, and
`14v²`. A fourth coordinate therefore gives three binary norm forms.

For a squarefree integer congruent to 7 modulo 8, the first form applies
whenever all prime factors are 2, 3, or 1, 5, 7, 11 modulo 24. This
includes every prime congruent to 7 modulo 24. Square factors can be
restored by homogeneity. The remaining step concerns only squarefree
inputs with an inert prime factor that also miss the other two norm forms.
-/

-- Credit: @deepqntm
namespace OMA.R_oeis_a272336_R1_H2_R1

/-- The prime splitting criterion for discriminant -24, combined by CRT. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → (∀ p ∈ n.primeFactors, p % 24 < 12) →
    IsSquare (-6 : ZMod n)

/-- At 7 modulo 8 only the principal reduced form of determinant 6 can represent n. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 7 → IsSquare (-6 : ZMod n) → ∃ u v : ℕ, n = u ^ 2 + 6 * v ^ 2

/-- The outstanding squarefree inputs after the three binary forms are removed. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 7 → (∃ p ∈ n.primeFactors, 12 ≤ p % 24) →
    (∀ u v : ℕ, n ≠ u ^ 2 + 11 * v ^ 2) → (∀ u v : ℕ, n ≠ u ^ 2 + 14 * v ^ 2) →
    ∃ x y z w : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 4 + y ^ 3 * z)

theorem from_binary {n u v d : ℕ} (hn : n % 8 = 7) (h : n = u ^ 2 + d * v ^ 2)
    (a b c r : ℕ) (hc : 0 < c) (hd : a ^ 2 + b ^ 2 + c ^ 2 = d)
    (hr : a ^ 4 + b ^ 3 * c = r ^ 2) :
    ∃ x y z w : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 4 + y ^ 3 * z) := by
  have hv : 0 < v := by
    by_contra! hz
    have hu : u ^ 2 % 8 = 7 := by simpa [h, show v = 0 by omega] using hn
    rw [Nat.pow_mod] at hu
    have table : ∀ i : Fin 8, i.val ^ 2 % 8 ≠ 7 := by decide
    exact table ⟨u % 8, Nat.mod_lt _ (by decide)⟩ hu
  refine ⟨a * v, b * v, c * v, u, Nat.mul_pos hc hv, ?_, r * v ^ 2, ?_⟩
  · rw [h, ← hd]
    ring
  · calc
      (a * v) ^ 4 + (b * v) ^ 3 * (c * v) = (a ^ 4 + b ^ 3 * c) * v ^ 4 := by ring
      _ = _ := by rw [hr]; ring

private theorem squarefree_case (h₁ : H1) (h₂ : H2) (h₃ : H3) {n : ℕ}
    (hs : Squarefree n) (hn : n % 8 = 7) :
    ∃ x y z w : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 4 + y ^ 3 * z) := by
  by_cases good : ∀ p ∈ n.primeFactors, p % 24 < 12
  · obtain ⟨u, v, h⟩ := h₂ n hn (h₁ n hs good)
    exact from_binary hn h 1 2 1 3 (by decide) (by decide) (by decide)
  by_cases h11 : ∃ u v : ℕ, n = u ^ 2 + 11 * v ^ 2
  · obtain ⟨u, v, h⟩ := h11
    exact from_binary hn h 1 1 3 2 (by decide) (by decide) (by decide)
  by_cases h14 : ∃ u v : ℕ, n = u ^ 2 + 14 * v ^ 2
  · obtain ⟨u, v, h⟩ := h14
    exact from_binary hn h 1 2 3 5 (by decide) (by decide) (by decide)
  push Not at good h11 h14
  exact h₃ n hs hn good h11 h14

theorem main : H1 → H2 → H3 → OMA.R_oeis_a272336_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  obtain ⟨m, s, _, hs, he, hm⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n by omega)
  have residue : m % 8 = 7 := by
    have table : ∀ a b : Fin 8, (a.val ^ 2 * b.val) % 8 = 7 → b.val = 7 := by decide
    apply table ⟨s % 8, Nat.mod_lt _ (by decide)⟩ ⟨m % 8, Nat.mod_lt _ (by decide)⟩
    calc
      ((s % 8) ^ 2 * (m % 8)) % 8 = (s ^ 2 * m) % 8 :=
        ((Nat.mod_modEq s 8).pow 2).mul (Nat.mod_modEq m 8)
      _ = 7 := by rw [he]; exact hn
  obtain ⟨x, y, z, w, hz, hsum, r, hr⟩ := squarefree_case h₁ h₂ h₃ hm residue
  refine ⟨s * x, s * y, s * z, s * w, Nat.mul_pos hs hz, ?_, s ^ 2 * r, ?_⟩
  · rw [← he, hsum]
    ring
  · calc
      (s * x) ^ 4 + (s * y) ^ 3 * (s * z) = s ^ 4 * (x ^ 4 + y ^ 3 * z) := by ring
      _ = _ := by rw [hr]; ring

end OMA.R_oeis_a272336_R1_H2_R1
