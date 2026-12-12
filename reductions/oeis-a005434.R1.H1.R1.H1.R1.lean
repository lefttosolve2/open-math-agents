import OMAReductions.R_oeis_a005434_R1_H1_R1

/-! Split the twelve certified comparisons into four independent groups. -/
namespace OMA.R_oeis_a005434_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  let c (p : ℕ) (b : Fin p → Bool) (i : ℕ) :=
    if h : 0 < p then b ⟨i % p, Nat.mod_lt i h⟩ else false
  let count (p r : ℕ) :=
    (((univ : Finset (Fin p → Bool)).filter fun b =>
      ∀ t : Fin p, 0 < t.val → ∃ i : Fin p, c p b i ≠ c p b (i.val + t.val)).image
        fun b => (Ioo 0 p).filter fun l =>
          ∀ i : Fin p, i.val < l → c p b i = c p b (i.val + (r + p - l))).card
  let total (n : ℕ) := ∑ p ∈ Icc 1 (n / 2), count p (n % p)
  ∀ k : ℕ, k < 12 → k % 4 = 0 →
    (total (2*k+2) : ℤ) - total (2*k+1) < (total (2*k+14) : ℤ) - total (2*k+13)

def H2 : Prop :=
  let c (p : ℕ) (b : Fin p → Bool) (i : ℕ) :=
    if h : 0 < p then b ⟨i % p, Nat.mod_lt i h⟩ else false
  let count (p r : ℕ) :=
    (((univ : Finset (Fin p → Bool)).filter fun b =>
      ∀ t : Fin p, 0 < t.val → ∃ i : Fin p, c p b i ≠ c p b (i.val + t.val)).image
        fun b => (Ioo 0 p).filter fun l =>
          ∀ i : Fin p, i.val < l → c p b i = c p b (i.val + (r + p - l))).card
  let total (n : ℕ) := ∑ p ∈ Icc 1 (n / 2), count p (n % p)
  ∀ k : ℕ, k < 12 → k % 4 = 1 →
    (total (2*k+2) : ℤ) - total (2*k+1) < (total (2*k+14) : ℤ) - total (2*k+13)

def H3 : Prop :=
  let c (p : ℕ) (b : Fin p → Bool) (i : ℕ) :=
    if h : 0 < p then b ⟨i % p, Nat.mod_lt i h⟩ else false
  let count (p r : ℕ) :=
    (((univ : Finset (Fin p → Bool)).filter fun b =>
      ∀ t : Fin p, 0 < t.val → ∃ i : Fin p, c p b i ≠ c p b (i.val + t.val)).image
        fun b => (Ioo 0 p).filter fun l =>
          ∀ i : Fin p, i.val < l → c p b i = c p b (i.val + (r + p - l))).card
  let total (n : ℕ) := ∑ p ∈ Icc 1 (n / 2), count p (n % p)
  ∀ k : ℕ, k < 12 → k % 4 = 2 →
    (total (2*k+2) : ℤ) - total (2*k+1) < (total (2*k+14) : ℤ) - total (2*k+13)

def H4 : Prop :=
  let c (p : ℕ) (b : Fin p → Bool) (i : ℕ) :=
    if h : 0 < p then b ⟨i % p, Nat.mod_lt i h⟩ else false
  let count (p r : ℕ) :=
    (((univ : Finset (Fin p → Bool)).filter fun b =>
      ∀ t : Fin p, 0 < t.val → ∃ i : Fin p, c p b i ≠ c p b (i.val + t.val)).image
        fun b => (Ioo 0 p).filter fun l =>
          ∀ i : Fin p, i.val < l → c p b i = c p b (i.val + (r + p - l))).card
  let total (n : ℕ) := ∑ p ∈ Icc 1 (n / 2), count p (n % p)
  ∀ k : ℕ, k < 12 → k % 4 = 3 →
    (total (2*k+2) : ℤ) - total (2*k+1) < (total (2*k+14) : ℤ) - total (2*k+13)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a005434_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 k hk
  have rem : k % 4 < 4 := Nat.mod_lt k (by decide)
  interval_cases e : k % 4
  · exact h1 k hk e
  · exact h2 k hk e
  · exact h3 k hk e
  · exact h4 k hk e

end OMA.R_oeis_a005434_R1_H1_R1_H1_R1
