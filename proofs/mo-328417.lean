import OMAStatements.S_mo_328417

namespace ZetaAux

open Finset OMA.S_mo_328417

/-- No element of `J` is followed by an element of `J`: every element of `J` is even. -/
lemma exJ_succ_notMem : ∀ x ∈ exJ, x + 1 ∉ exJ := by decide

lemma exI_card : exI.card = 9 := by decide

lemma window_count : ∀ i ∈ exI, 2 ≤ (Icc i (i + 3) ∩ exJ).card := by decide

theorem counterexample :
    (LemmaHyp 12 3 (1 / 2) exI exJ ∧ ¬ LemmaConcl 3 (1 / 2) exI exJ) ∧
      ∀ I' : Finset ℤ, CoverConcl 3 exI I' → ¬ ∀ ℓ : ℕ, ℓ ≤ 3 → LineHolds 3 exJ I' ℓ := by
  refine ⟨⟨⟨by decide, by decide, by norm_num, ?_⟩, ?_⟩, ?_⟩
  · -- every window `[i, i+3]` with `i ∈ I` meets `J` in at least `2 ≥ 3/2` points
    intro i hi
    have h := window_count i hi
    have h' : (2 : ℝ) ≤ ((Icc i (i + ((3 : ℕ) : ℤ)) ∩ exJ).card : ℝ) := by exact_mod_cast h
    calc (1 - 1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 2 := by norm_num
      _ ≤ 2 := by norm_num
      _ ≤ _ := h'
  · -- at `ℓ = 1` the left side is `0` and the bound is `3/2`
    rintro ⟨J', hJ', h⟩
    have h1 := h 1 (by norm_num)
    have hempty : J' ∩ J'.image (fun x => x - ((1 : ℕ) : ℤ)) = ∅ := by
      ext x
      simp only [mem_inter, mem_image, Finset.notMem_empty, iff_false, not_and, not_exists]
      intro hx y hy hyx
      have hx' := hJ' hx
      have hy' := hJ' hy
      have : y = x + 1 := by push_cast at hyx; omega
      subst this
      exact exJ_succ_notMem x hx' hy'
    rw [hempty, exI_card] at h1
    norm_num at h1
  · -- `0 ∈ I'`, so `0` is on the right side of the inclusion at `ℓ = 1`, but `1 ∉ J`
    rintro I' ⟨hsub, hcov, -⟩ hall
    obtain ⟨k, hk, hk0, hk0'⟩ := hcov 0 (by decide)
    have hk' := hsub hk
    have hkI : 0 ≤ k := by simp only [exI, mem_insert, mem_singleton] at hk'; omega
    have hk00 : k = 0 := by omega
    subst hk00
    have hl := hall 1 (by norm_num)
    have hmem : (0 : ℤ) ∈ exJ ∩ I'.biUnion
        (fun i => Icc i (i + ((3 : ℕ) : ℤ)) ∩
          Icc (i - ((1 : ℕ) : ℤ)) (i + ((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))) := by
      simp only [mem_inter, mem_biUnion, mem_Icc]
      exact ⟨by decide, 0, hk, by norm_num⟩
    have h2 := hl hmem
    simp only [mem_inter, mem_image] at h2
    obtain ⟨-, y, ⟨hyJ, -⟩, hy⟩ := h2
    have : y = 1 := by push_cast at hy; omega
    subst this
    exact absurd hyJ (by decide)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_328417.main := by
  exact ZetaAux.counterexample
