import OMAStatements.S_mo_42806
import Mathlib

open Module

theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by
  intro n C
  classical
  set V := Submodule.span ℝ (C : Set (Fin n → ℝ)) with hV
  set d := Module.finrank ℝ V with hd
  let b : Basis (Fin d) ℝ V := Module.finBasis ℝ V
  let s : Set V := {v | (v : Fin n → ℝ) ∈ C}
  have hsfin : s.Finite :=
    Set.Finite.preimage (Set.injOn_of_injective Subtype.val_injective) C.finite_toSet
  have hspan : (⊤ : Submodule ℝ V) ≤ Submodule.span ℝ s :=
    (Submodule.span_span_coe_preimage (R := ℝ) (s := (C : Set (Fin n → ℝ)))).ge
  have hPfin : {t : Fin d → V | ∀ i, t i ∈ s}.Finite := Set.Finite.pi' (fun _ => hsfin)
  let B0 := Basis.ofSpan hspan
  let e := B0.indexEquiv b
  have ht0P : ⇑(B0.reindex e) ∈ {t : Fin d → V | ∀ i, t i ∈ s} := by
    intro i
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hspan ⟨_, rfl⟩
  have ht0det : b.det ⇑(B0.reindex e) ≠ 0 := (b.isUnit_det (B0.reindex e)).ne_zero
  obtain ⟨t, htP, hmax⟩ := Set.exists_max_image {t : Fin d → V | ∀ i, t i ∈ s}
    (fun t => |b.det t|) hPfin ⟨_, ht0P⟩
  have hdet : b.det t ≠ 0 := by
    intro h0
    have h1 := hmax _ ht0P
    simp only [h0, abs_zero] at h1
    exact ht0det (abs_nonpos_iff.mp h1)
  obtain ⟨hli, hsp⟩ := (b.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hcoef : ∀ y ∈ s, ∀ i, |(Basis.mk hli hsp.ge).repr y i| ≤ 1 := by
    intro y hy i
    have h1 := congrArg (fun f => f y) (b.det_smul_mk_coord_eq_det_update hli hsp.ge i)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply,
      Basis.coord_apply] at h1
    have h2 := hmax (Function.update t i y) (by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hy
      · simpa [Function.update_of_ne hj] using htP j)
    have h3 : |b.det t| * |(Basis.mk hli hsp.ge).repr y i| ≤ |b.det t| := by
      rw [← abs_mul, h1]; exact h2
    have hpos : 0 < |b.det t| := abs_pos.mpr hdet
    by_contra hc
    rw [not_le] at hc
    nlinarith
  refine ⟨Finset.univ.image (fun i => (t i : Fin n → ℝ)), ?_, ?_, ?_⟩
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := hy
    exact htP i
  · exact Finset.card_image_le.trans (by simp)
  · intro x x' α hα hI y0 hy0
    have hy : (⟨y0, Submodule.subset_span hy0⟩ : V) ∈ s := hy0
    have hsum : y0 = ∑ i, (Basis.mk hli hsp.ge).repr ⟨y0, Submodule.subset_span hy0⟩ i •
        (t i : Fin n → ℝ) := by
      have h3 := congrArg Subtype.val
        ((Basis.mk hli hsp.ge).sum_repr ⟨y0, Submodule.subset_span hy0⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Basis.mk_apply] at h3
      exact h3.symm
    have hexp : y0 ⬝ᵥ x - y0 ⬝ᵥ x' =
        ∑ i, (Basis.mk hli hsp.ge).repr ⟨y0, Submodule.subset_span hy0⟩ i *
          ((t i : Fin n → ℝ) ⬝ᵥ x - (t i : Fin n → ℝ) ⬝ᵥ x') := by
      rw [← dotProduct_sub]
      nth_rewrite 1 [hsum]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_dotProduct, smul_eq_mul, dotProduct_sub]
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        |(Basis.mk hli hsp.ge).repr ⟨y0, Submodule.subset_span hy0⟩ i *
          ((t i : Fin n → ℝ) ⬝ᵥ x - (t i : Fin n → ℝ) ⬝ᵥ x')| ≤ α := by
      intro i _
      rw [abs_mul]
      have h5 := hcoef _ hy i
      have h6 := hI (t i : Fin n → ℝ) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      calc _ ≤ 1 * α := mul_le_mul h5 h6 (abs_nonneg _) zero_le_one
        _ = α := one_mul α
    refine (Finset.sum_le_sum hle).trans ?_
    simp
