import OMAStatements.S_arxiv_2607_01219
import Mathlib

theorem OMA.X_arxiv_2607_01219.consec (g : ℤ → ℚ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ m ∈ Finset.Ico a c, g m = ∑ m ∈ Finset.Ico a b, g m + ∑ m ∈ Finset.Ico b c, g m := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]

theorem OMA.X_arxiv_2607_01219.single (g : ℤ → ℚ) (s : ℤ) :
    ∑ m ∈ Finset.Ico s (s + 1), g m = g s := by
  rw [show Finset.Ico s (s + 1) = {s} by ext x; simp; omega, Finset.sum_singleton]

theorem OMA.X_arxiv_2607_01219.window (g : ℤ → ℚ) (P Δ : ℤ) (hΔ : 0 < Δ)
    (hg : ∀ m ≥ P, g (m + Δ) = g m) (n : ℕ) :
    ∑ m ∈ Finset.Ico (P + n) (P + n + Δ), g m = ∑ m ∈ Finset.Ico P (P + Δ), g m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have e1 := OMA.X_arxiv_2607_01219.consec g (a := P + n) (b := P + n + 1)
      (c := P + n + Δ + 1) (by omega) (by omega)
    have e2 := OMA.X_arxiv_2607_01219.consec g (a := P + n) (b := P + n + Δ)
      (c := P + n + Δ + 1) (by omega) (by omega)
    rw [OMA.X_arxiv_2607_01219.single] at e1 e2
    have h3 := hg (P + n) (by omega)
    push_cast
    rw [show P + ((n : ℤ) + 1) = P + n + 1 by ring,
      show P + n + 1 + Δ = P + n + Δ + 1 by ring]
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hΔe hp hb0 hper j hj w χ f
  have hw : ∀ m ≥ P, w (m + Δ) = w m := by
    intro m hm
    show (-1 : ℚ) ^ (m + Δ) * (b (m + Δ) : ℚ) = (-1) ^ m * (b m : ℚ)
    rw [hper m hm, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), hΔe.neg_one_zpow, mul_one]
  show (j : ℚ) * χ - ∑ m ∈ Finset.Ico L (j + p + 1), w m =
    ((j + Δ : ℤ) : ℚ) * χ - ∑ m ∈ Finset.Ico L (j + Δ + p + 1), w m
  have hsplit := OMA.X_arxiv_2607_01219.consec w (a := L) (b := j + p + 1)
    (c := j + p + 1 + Δ) (by omega) (by omega)
  have hwin := OMA.X_arxiv_2607_01219.window w P Δ hΔ hw (j + p + 1 - P).toNat
  rw [show P + ((j + p + 1 - P).toNat : ℤ) = j + p + 1 by omega] at hwin
  rw [show j + Δ + p + 1 = j + p + 1 + Δ by ring]
  have hΔ0 : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hχ : (Δ : ℚ) * χ = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    show (Δ : ℚ) * ((∑ m ∈ Finset.Ico P (P + Δ), w m) / (Δ : ℚ)) = _
    field_simp
  push_cast
  linarith
