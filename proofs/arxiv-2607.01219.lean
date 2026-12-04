import OMAStatements.S_arxiv_2607_01219
import Mathlib

namespace P2607

lemma sum_split (w : ℤ → ℚ) (a b c : ℤ) (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ m ∈ Finset.Ico a c, w m = ∑ m ∈ Finset.Ico a b, w m + ∑ m ∈ Finset.Ico b c, w m := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]

lemma sum_single (w : ℤ → ℚ) (a : ℤ) : ∑ m ∈ Finset.Ico a (a + 1), w m = w a := by
  rw [show Finset.Ico a (a + 1) = {a} by ext x; simp; omega, Finset.sum_singleton]

lemma window (w : ℤ → ℚ) (P Δ : ℤ) (hΔ : 0 < Δ) (hper : ∀ m ≥ P, w (m + Δ) = w m) :
    ∀ k : ℕ, ∑ m ∈ Finset.Ico (P + k) (P + k + Δ), w m = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 := sum_split w (P + k) (P + k + 1) (P + k + 1 + Δ) (by omega) (by omega)
    have e2 := sum_split w (P + k) (P + k + Δ) (P + k + 1 + Δ) (by omega) (by omega)
    rw [sum_single] at e1
    rw [show P + (k : ℤ) + 1 + Δ = P + k + Δ + 1 by ring, sum_single] at e2
    rw [show P + (k : ℤ) + 1 + Δ = P + k + Δ + 1 by ring] at e1
    have hp := hper (P + k) (by omega)
    push_cast
    rw [show P + ((k : ℤ) + 1) = P + k + 1 by ring, show P + (k : ℤ) + 1 + Δ = P + k + Δ + 1 by ring]
    linarith

end P2607

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hev hp _ hb j hj w χ f
  have hper : ∀ m ≥ P, w (m + Δ) = w m := by
    intro m hm
    show (-1 : ℚ) ^ (m + Δ) * (b (m + Δ) : ℚ) = (-1 : ℚ) ^ m * (b m : ℚ)
    rw [hb m hm, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), hev.neg_one_zpow, mul_one]
  have hW := P2607.window w P Δ hΔ hper (j + p + 1 - P).toNat
  rw [show P + ((j + p + 1 - P).toNat : ℤ) = j + p + 1 by omega] at hW
  have hsplit := P2607.sum_split w L (j + p + 1) (j + p + 1 + Δ) (by omega) (by omega)
  have hΔq : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hχ : (Δ : ℚ) * χ = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    show (Δ : ℚ) * ((∑ m ∈ Finset.Ico P (P + Δ), w m) / (Δ : ℚ)) = _
    field_simp
  show (j : ℚ) * χ - ∑ m ∈ Finset.Ico L (j + p + 1), w m =
    ((j + Δ : ℤ) : ℚ) * χ - ∑ m ∈ Finset.Ico L (j + Δ + p + 1), w m
  rw [show j + Δ + p + 1 = j + p + 1 + Δ by ring, hsplit, hW]
  push_cast
  linarith

