import OMAStatements.S_arxiv_2607_01219
import Mathlib

theorem OMA.splitIco (w : ℤ → ℚ) {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ m ∈ Finset.Ico a c, w m = ∑ m ∈ Finset.Ico a b, w m + ∑ m ∈ Finset.Ico b c, w m := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]

theorem OMA.single (w : ℤ → ℚ) (a : ℤ) : ∑ m ∈ Finset.Ico a (a+1), w m = w a := by
  have : Finset.Ico a (a+1) = {a} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [this, Finset.sum_singleton]

theorem OMA.window (w : ℤ → ℚ) (P Δ : ℤ) (hΔ : 0 ≤ Δ) (hw : ∀ m ≥ P, w (m + Δ) = w m) :
    ∀ n ≥ P, ∑ m ∈ Finset.Ico n (n+Δ), w m = ∑ m ∈ Finset.Ico P (P+Δ), w m := by
  intro n hn
  induction n, hn using Int.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    have e1 := OMA.splitIco w (show n ≤ n+1 by omega) (show n+1 ≤ n+1+Δ by omega)
    have e2 := OMA.splitIco w (show n ≤ n+Δ by omega) (show n+Δ ≤ n+1+Δ by omega)
    rw [OMA.single] at e1
    rw [show n+1+Δ = n+Δ+1 by ring, OMA.single] at e2
    rw [show n+1+Δ = n+Δ+1 by ring] at e1 ⊢
    have := hw n hn
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hEven hp hL hper j hj
  intro w χ f
  have hw : ∀ m ≥ P, w (m + Δ) = w m := by
    intro m hm
    simp only [w]
    rw [zpow_add₀ (by norm_num : (-1:ℚ) ≠ 0), hEven.neg_one_zpow, hper m hm]
    ring
  have hwin := OMA.window w P Δ hΔ.le hw (j+p+1) (by omega)
  have hsplit := OMA.splitIco w (show L ≤ j+p+1 by omega) (show j+p+1 ≤ j+p+1+Δ by omega)
  have hΔq : (Δ:ℚ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hχ : (Δ:ℚ) * χ = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    simp only [χ]; field_simp
  clear_value χ
  simp only [f]
  rw [show j + Δ + p + 1 = j+p+1+Δ by ring, hsplit, hwin]
  push_cast
  linear_combination (-1:ℚ) * hχ
