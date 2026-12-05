import OMAStatements.S_mo_295569
import Mathlib

open scoped Manifold ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295569.main) := by
  intro h
  let A : Set ℝ := Set.Icc (-1) 1
  let f : ℝ → ℝ × ℝ × ℝ := fun x => (x ^ 3, 0, 0)
  have hf : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ f := by
    rw [contMDiff_iff_contDiff]
    dsimp [f]
    fun_prop
  have hdim : 2 * Module.finrank ℝ ℝ < Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    simp [Module.finrank_prod]
  have he : Topology.IsEmbedding (fun x : A => f x) := by
    have hc : IsCompact A := isCompact_Icc
    letI : CompactSpace A := isCompact_iff_compactSpace.mp hc
    refine (Continuous.isClosedEmbedding (hf.continuous.comp continuous_subtype_val) ?_).isEmbedding
    intro x y hxy
    apply Subtype.ext
    have hp := congrArg Prod.fst hxy
    change (x : ℝ) ^ 3 = (y : ℝ) ^ 3 at hp
    exact ((show Odd (3 : ℕ) by decide).strictMono_pow).injective hp
  obtain ⟨g, hg, _, hi, heq, _⟩ := h ℝ (ℝ × ℝ × ℝ) ℝ (ℝ × ℝ × ℝ)
    hdim A isClosed_Icc f hf he
  have hnear : g =ᶠ[nhds (0 : ℝ)] f := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact heq hx
  have hd : HasFDerivAt f (0 : ℝ →L[ℝ] ℝ × ℝ × ℝ) (0 : ℝ) := by
    have h₁ : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
      simpa [id, Pi.pow_def] using (hasDerivAt_id (0 : ℝ)).pow 3
    have hh := (h₁.prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).hasFDerivAt
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 := by
      ext x <;> simp
    rw [hlin] at hh
    exact hh
  have hz : fderiv ℝ g 0 = 0 := (hnear.fderiv_eq).trans hd.fderiv
  have hzero := hi 0
  rw [mfderiv_eq_fderiv, hz] at hzero
  have heq01 : (0 : ℝ) = 1 := hzero (by rfl)
  norm_num at heq01
