import OMAStatements.S_arxiv_2302_03433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03433.main := by
  intro X _ _ _ A hsep htr F hF x hx
  -- step 1: for each y in F a real nonnegative g in A vanishing at x, positive at y
  have hex : ∀ y : F, ∃ g ∈ A, (∀ z, (g z).im = 0) ∧ (∀ z, 0 ≤ (g z).re) ∧ g x = 0 ∧
      0 < (g y).re := by
    intro y
    have hxy : x ≠ (y : X) := fun h => hx (h ▸ y.2)
    obtain ⟨_, ⟨h, hA, rfl⟩, hne⟩ := hsep hxy
    let h' : C(X, ℂ) := h - algebraMap ℂ C(X, ℂ) (h x)
    have hA' : h' ∈ A := A.sub_mem hA (A.algebraMap_mem _)
    have hv : ∀ z, h' z = h z - h x := fun z => by simp [h']
    refine ⟨h' * star h', mul_mem hA' (star_mem hA'), ?_, ?_, ?_, ?_⟩
    · intro z
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply]
      rw [RCLike.star_def, Complex.mul_conj]
      simp
    · intro z
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply]
      rw [RCLike.star_def, Complex.mul_conj]
      simp [Complex.normSq_nonneg]
    · simp [hv]
    · simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply]
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
      apply Complex.normSq_pos.2
      rw [hv]
      exact sub_ne_zero.2 (Ne.symm hne)
  choose g hgA hgi hgn hgx hgy using hex
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · refine ⟨1, A.one_mem, by simp, ?_⟩
    intro y hy; rw [hFe] at hy; exact absurd hy (Set.notMem_empty y)
  have hFc : IsCompact F := hF.isCompact
  obtain ⟨t, ht⟩ := hFc.elim_finite_subcover (fun y : F => {z | 0 < (g y z).re})
    (fun y => isOpen_lt continuous_const (Complex.continuous_re.comp (g y).continuous))
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hgy ⟨y, hy⟩⟩)
  let G : C(X, ℂ) := ∑ i ∈ t, g i
  have hGA : G ∈ A := A.sum_mem (fun i _ => hgA i)
  have hGapp : ∀ z, G z = ∑ i ∈ t, g i z := fun z => by simp [G]
  have hGi : ∀ z, (G z).im = 0 := fun z => by
    rw [hGapp, Complex.im_sum]; exact Finset.sum_eq_zero (fun i _ => hgi i z)
  have hGx : G x = 0 := by rw [hGapp]; exact Finset.sum_eq_zero (fun i _ => hgx i)
  have hGpos : ∀ y ∈ F, 0 < (G y).re := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := Set.mem_iUnion₂.1 (ht hy)
    rw [hGapp, Complex.re_sum]
    exact Finset.sum_pos' (fun j _ => hgn j y) ⟨i, hi, hiy⟩
  obtain ⟨y0, hy0, hmin⟩ := hFc.exists_isMinOn hFne
    (Complex.continuous_re.comp G.continuous).continuousOn
  set c := (G y0).re with hc
  have hcpos : 0 < c := hGpos y0 hy0
  let H : C(X, ℂ) := ((c⁻¹ : ℝ) : ℂ) • G
  have hHA : H ∈ A := A.smul_mem hGA _
  have hHapp : ∀ z, H z = ((c⁻¹ : ℝ) : ℂ) * G z := fun z => by simp [H]
  have hHi : ∀ z, (H z).im = 0 := fun z => by
    rw [hHapp, Complex.mul_im]; simp [hGi z]
  have hHre : ∀ z, (H z).re = c⁻¹ * (G z).re := fun z => by
    rw [hHapp, Complex.mul_re]; simp
  have hT := htr H hHA hHi
  refine ⟨1 - OMA.S_arxiv_2302_03433.truncate H, A.sub_mem A.one_mem hT, ?_, ?_⟩
  · simp [OMA.S_arxiv_2302_03433.truncate, hHre, hGx]
  · intro y hy
    have h1 : 1 ≤ (H y).re := by
      rw [hHre]
      have := hmin hy
      simp only [Function.comp_apply, Set.mem_ofPred_eq] at this
      rw [← hc] at this
      rw [le_inv_mul_iff₀ hcpos]; linarith
    simp [OMA.S_arxiv_2302_03433.truncate, min_eq_right h1]
