import OMAStatements.S_arxiv_2607_01219

lemma OMA.cons_sum (g : ℤ → ℚ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ m ∈ Finset.Ico a b, g m + ∑ m ∈ Finset.Ico b c, g m = ∑ m ∈ Finset.Ico a c, g m := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico hab hbc]

lemma OMA.single_sum (g : ℤ → ℚ) (a : ℤ) : ∑ m ∈ Finset.Ico a (a+1), g m = g a := by
  have : Finset.Ico a (a+1) = {a} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [this, Finset.sum_singleton]

lemma OMA.window (g : ℤ → ℚ) (P Δ : ℤ) (hΔ : 0 < Δ) (hg : ∀ m ≥ P, g (m + Δ) = g m) :
    ∀ n : ℕ, ∑ m ∈ Finset.Ico (P + n) (P + n + Δ), g m = ∑ m ∈ Finset.Ico P (P + Δ), g m := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    set a : ℤ := P + n
    have ha : P + ((n+1 : ℕ) : ℤ) = a + 1 := by push_cast; ring
    rw [ha]
    have h1 := OMA.cons_sum g (a := a) (b := a+1) (c := a + Δ + 1) (by omega) (by omega)
    have h2 := OMA.cons_sum g (a := a) (b := a + Δ) (c := a + Δ + 1) (by omega) (by omega)
    rw [OMA.single_sum] at h2
    rw [OMA.single_sum] at h1
    have h3 : a + 1 + Δ = a + Δ + 1 := by ring
    rw [h3]
    have := hg a (by omega)
    linear_combination h1 - h2 + ih + this

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hEv hp hL hper j hj
  intro w χ f
  have hw : ∀ m ≥ P, w (m + Δ) = w m := by
    intro m hm
    simp only [w]
    rw [zpow_add₀ (by norm_num), hEv.neg_one_zpow, hper m hm]; ring
  have key : ∑ m ∈ Finset.Ico (j + p + 1) (j + p + 1 + Δ), w m
      = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    have := OMA.window w P Δ hΔ hw (j + p + 1 - P).toNat
    rwa [Int.toNat_of_nonneg (by omega), show P + (j + p + 1 - P) = j + p + 1 by ring] at this
  have hsplit := OMA.cons_sum w (a := L) (b := j + p + 1) (c := j + p + 1 + Δ) (by omega) (by omega)
  have hχ : (Δ : ℚ) * χ = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    have hΔ0 : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ.ne'
    simp only [χ]; rw [mul_div_cancel₀ _ hΔ0]
  have e : f (j + Δ) - f j = (Δ : ℚ) * χ - ∑ m ∈ Finset.Ico (j + p + 1) (j + p + 1 + Δ), w m := by
    simp only [f]
    rw [show j + Δ + p + 1 = j + p + 1 + Δ by ring, ← hsplit]
    push_cast
    ring
  rw [key, hχ] at e
  linear_combination -e
