import OMAStatements.S_arxiv_2607_01219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_01219.main := by
  intro b L P Δ p hLP hΔ hEven hp _ hper j hj w χ f
  -- periodicity of the signed weights
  have hw : ∀ m : ℤ, P ≤ m → w (m + Δ) = w m := by
    intro m hm
    show (-1 : ℚ) ^ (m + Δ) * (b (m + Δ) : ℚ) = (-1 : ℚ) ^ m * (b m : ℚ)
    rw [hper m hm, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), hEven.neg_one_zpow, mul_one]
  -- splitting integer intervals
  have hsplit : ∀ a c d : ℤ, a ≤ c → c ≤ d →
      ∑ m ∈ Finset.Ico a d, w m
        = ∑ m ∈ Finset.Ico a c, w m + ∑ m ∈ Finset.Ico c d, w m := by
    intro a c d hac hcd
    rw [← Finset.Ico_union_Ico_eq_Ico hac hcd,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a c d)]
  have hsingle : ∀ a : ℤ, ∑ m ∈ Finset.Ico a (a + 1), w m = w a := by
    intro a
    have hs : Finset.Ico a (a + 1) = {a} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hs, Finset.sum_singleton]
  -- every window of length Δ starting at or after P has the same sum
  have hwin : ∀ n : ℕ, ∑ m ∈ Finset.Ico (P + (n : ℤ)) (P + (n : ℤ) + Δ), w m
      = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hsplit (P + (n : ℤ)) (P + (n : ℤ) + Δ) (P + (n : ℤ) + Δ + 1)
        (by omega) (by omega)
      have h2 := hsplit (P + (n : ℤ)) (P + (n : ℤ) + 1) (P + (n : ℤ) + Δ + 1)
        (by omega) (by omega)
      rw [hsingle (P + (n : ℤ) + Δ)] at h1
      rw [hsingle (P + (n : ℤ))] at h2
      have h3 := hw (P + (n : ℤ)) (by omega)
      have e : (P + ((n + 1 : ℕ) : ℤ)) = P + (n : ℤ) + 1 := by push_cast; ring
      have e2 : P + (n : ℤ) + 1 + Δ = P + (n : ℤ) + Δ + 1 := by ring
      rw [e, e2]
      linarith
  have hwin' : ∀ s : ℤ, P ≤ s →
      ∑ m ∈ Finset.Ico s (s + Δ), w m = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    intro s hs
    have h := hwin (s - P).toNat
    have h0 : ((s - P).toNat : ℤ) = s - P := Int.toNat_of_nonneg (by omega)
    have e : P + ((s - P).toNat : ℤ) = s := by rw [h0]; ring
    rw [e] at h
    exact h
  have hΔ' : (Δ : ℚ) ≠ 0 := by
    have hpos : (0 : ℚ) < (Δ : ℚ) := by exact_mod_cast hΔ
    exact ne_of_gt hpos
  have hχ : (Δ : ℚ) * χ = ∑ m ∈ Finset.Ico P (P + Δ), w m := by
    show (Δ : ℚ) * ((∑ m ∈ Finset.Ico P (P + Δ), w m) / (Δ : ℚ)) = _
    field_simp
  have h4 := hsplit L (j + p + 1) (j + p + 1 + Δ) (by omega) (by omega)
  have h5 := hwin' (j + p + 1) (by omega)
  have e : j + Δ + p + 1 = j + p + 1 + Δ := by ring
  show (j : ℚ) * χ - ∑ m ∈ Finset.Ico L (j + p + 1), w m
     = ((j + Δ : ℤ) : ℚ) * χ - ∑ m ∈ Finset.Ico L (j + Δ + p + 1), w m
  rw [e, h4, h5, Int.cast_add, ← hχ]
  ring
