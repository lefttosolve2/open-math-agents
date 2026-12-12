import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R1.H2.R1
-- Credit: @HrBDev

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R1

/-- An integral path ending with a single halving has a growth bound
when its endpoints exclude the trivial cycle and its start is prime to three. -/
def H1 : Prop :=
  ∀ (bs : List ℕ) (x z : ℤ),
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    (∀ d ∈ bs, 1 ≤ d) → 0 < z →
    2 ^ (bs.sum + 1) * z = 3 ^ (bs.length + 1) * x + C →
    x % 2 = 1 ∧ z % 3 ≠ 0 ∧ (z ≠ 2 → 3 ≤ x ∧ (x % 3 ≠ 0 →
      2 ^ (bs.sum + 1) * 5 ^ (bs.length + 1) * z ≤ 16 ^ (bs.length + 1) * x))

private lemma offset_pos (bs : List ℕ) :
    0 < (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [List.cons_append, List.foldr_cons]
    exact add_pos (by positivity) (mul_pos (by positivity) ih)

/-- Only the interval 3^L < 2^S ≤ (16/5)^L remains. -/
def H2 : Prop :=
  ∀ bs : List ℕ,
    let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    3 ≤ bs.length → (∀ d ∈ bs, 1 ≤ d) → 0 < D →
    (2 : ℤ) ^ (bs.sum + 1) * 5 ^ (bs.length + 1) ≤ 16 ^ (bs.length + 1) → ¬ D ∣ C

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h₁ h₂ bs
  dsimp only
  intro hlen hpos hD hd
  obtain ⟨x, hx⟩ := hd
  have hxpos : 0 < x := by
    have hc := offset_pos bs
    rw [hx] at hc
    exact pos_of_mul_pos_right hc hD.le
  obtain ⟨ho, ht, hg⟩ := h₁ bs x x hpos hxpos (by linear_combination -hx)
  have bound := (hg (by omega)).2 ht
  exact h₂ bs hlen hpos hD ((mul_le_mul_iff_left₀ hxpos).mp bound) ⟨x, hx⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R1
