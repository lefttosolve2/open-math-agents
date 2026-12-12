import OMAStatements.S_arxiv_2609_31689

open scoped BigOperators
open OMA.S_arxiv_2609_31689 (kronecker)

namespace OMA.R_arxiv_2609_31689_R2

def H1 : Prop := ∀ X : Finset (Fin 4 → ℝ), X.card = 16 →
    (∀ x ∈ X, ∑ i : Fin 4, (x i)^2 = 1) →
    (∀ i : Fin 4, ∑ x ∈ X, x i = 0) →
    (∀ i j : Fin 4, ∑ x ∈ X, x i * x j = (16 : ℝ) / (4 : ℝ) * kronecker i j) →
    (∀ i j k : Fin 4, ∑ x ∈ X, x i * x j * x k = 0) →
    (∀ i j k l : Fin 4, ∑ x ∈ X, x i * x j * x k * x l =
      (16 : ℝ) / ((4 : ℝ) * (4 + 2)) *
        (kronecker i j * kronecker k l + kronecker i k * kronecker j l +
          kronecker i l * kronecker j k)) → False

def H2 : Prop := ∀ X : Finset (Fin 5 → ℝ), X.card = 22 →
    (∀ x ∈ X, ∑ i : Fin 5, (x i)^2 = 1) →
    (∀ i : Fin 5, ∑ x ∈ X, x i = 0) →
    (∀ i j : Fin 5, ∑ x ∈ X, x i * x j = (22 : ℝ) / (5 : ℝ) * kronecker i j) →
    (∀ i j k : Fin 5, ∑ x ∈ X, x i * x j * x k = 0) →
    (∀ i j k l : Fin 5, ∑ x ∈ X, x i * x j * x k * x l =
      (22 : ℝ) / ((5 : ℝ) * (5 + 2)) *
        (kronecker i j * kronecker k l + kronecker i k * kronecker j l +
          kronecker i l * kronecker j k)) → False

def H3 : Prop := ∀ X : Finset (Fin 7 → ℝ), X.card = 37 →
    (∀ x ∈ X, ∑ i : Fin 7, (x i)^2 = 1) →
    (∀ i : Fin 7, ∑ x ∈ X, x i = 0) →
    (∀ i j : Fin 7, ∑ x ∈ X, x i * x j = (37 : ℝ) / (7 : ℝ) * kronecker i j) →
    (∀ i j k : Fin 7, ∑ x ∈ X, x i * x j * x k = 0) →
    (∀ i j k l : Fin 7, ∑ x ∈ X, x i * x j * x k * x l =
      (37 : ℝ) / ((7 : ℝ) * (7 + 2)) *
        (kronecker i j * kronecker k l + kronecker i k * kronecker j l +
          kronecker i l * kronecker j k)) → False

def H4 : Prop := ∀ (d : ℕ), 4 ≤ d → d ≠ 4 → d ≠ 5 → d ≠ 7 →
    ∀ X : Finset (Fin d → ℝ), X.card = d * (d + 3) / 2 + 2 →
    (∀ x ∈ X, ∑ i : Fin d, (x i)^2 = 1) →
    (∀ i : Fin d, ∑ x ∈ X, x i = 0) →
    (∀ i j : Fin d, ∑ x ∈ X, x i * x j = (X.card : ℝ) / (d : ℝ) * kronecker i j) →
    (∀ i j k : Fin d, ∑ x ∈ X, x i * x j * x k = 0) →
    (∀ i j k l : Fin d, ∑ x ∈ X, x i * x j * x k * x l =
      (X.card : ℝ) / ((d : ℝ) * (d + 2)) *
        (kronecker i j * kronecker k l + kronecker i k * kronecker j l +
          kronecker i l * kronecker j k)) → False

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2609_31689.main := by
  intro h₄ h₅ h₇ ho d hd he
  rcases he with ⟨X, hN, hn, hu, ha, hb, hc, he⟩
  rcases (show d = 4 ∨ d = 5 ∨ d = 7 ∨ (d ≠ 4 ∧ d ≠ 5 ∧ d ≠ 7) by omega) with
      rfl | rfl | rfl | ⟨hd₄, hd₅, hd₇⟩
  · have hN' : X.card = 16 := hN
    have hR : (X.card : ℝ) = 16 := by exact_mod_cast hN'
    exact h₄ X hN' hu ha (by simpa only [hR, Nat.cast_ofNat] using hb)
      hc (by simpa only [hR, Nat.cast_ofNat] using he)
  · have hN' : X.card = 22 := hN
    have hR : (X.card : ℝ) = 22 := by exact_mod_cast hN'
    exact h₅ X hN' hu ha (by simpa only [hR, Nat.cast_ofNat] using hb)
      hc (by simpa only [hR, Nat.cast_ofNat] using he)
  · have hN' : X.card = 37 := hN
    have hR : (X.card : ℝ) = 37 := by exact_mod_cast hN'
    exact h₇ X hN' hu ha (by simpa only [hR, Nat.cast_ofNat] using hb)
      hc (by simpa only [hR, Nat.cast_ofNat] using he)
  · exact ho d hd hd₄ hd₅ hd₇ X hN hu ha hb hc he

end OMA.R_arxiv_2609_31689_R2
