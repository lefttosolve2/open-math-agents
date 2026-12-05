import OMAStatements.S_arxiv_2410_18776
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2410.18776`: Cones of a product of closed convex sets

At a point `(y, z) ∈ K × L` of a Cartesian product of convex sets:
1. For the radial cone, `radial (K ×ˢ L) (y, z) ⊆ radial K y ×ˢ radial L z` holds by taking
   projections. Conversely, given `v = r₁ • (y₁ - y)` and `w = r₂ • (z₂ - z)` with `r₁, r₂ ≥ 0`,
   setting `r = max r₁ r₂` and scaling `y' = y + (r₁ / r) • (y₁ - y) ∈ K`,
   `z' = z + (r₂ / r) • (z₂ - z) ∈ L` (using convexity when `r > 0`, and `(y, z)` when `r = 0`)
   realizes `(v, w) = r • ((y', z') - (y, z))`.
2. Taking closures gives `closure (radial (K ×ˢ L) (y, z)) = closure (radial K y) ×ˢ closure (radial L z)`
   immediately via `closure_prod_eq`.
3. For the normal cone, `μ ((y', z') - (y, z)) = μ (y' - y, 0) + μ (0, z' - z)`, so nonpositivity
   on `K ×ˢ L` is equivalent to nonpositivity of `μ ∘ inl` on `K` (taking `z' = z`) and of
   `μ ∘ inr` on `L` (taking `y' = y`).
-/

namespace OMA.S_arxiv_2410_18776.ProofAux

private lemma radial_prod {Y Z : Type*} [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ Y] [Module ℝ Z] (K : Set Y) (L : Set Z)
    (hK : Convex ℝ K) (hL : Convex ℝ L) {y : Y} (hy : y ∈ K) {z : Z} (hz : z ∈ L) :
    radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z := by
  ext ⟨v, w⟩
  constructor
  · rintro ⟨⟨y', z'⟩, ⟨hy', hz'⟩, r, hr, hvw⟩
    have hv : v = r • (y' - y) := congrArg Prod.fst hvw
    have hw : w = r • (z' - z) := congrArg Prod.snd hvw
    exact ⟨⟨y', hy', r, hr, hv⟩, ⟨z', hz', r, hr, hw⟩⟩
  · rintro ⟨⟨y₁, hy₁, r₁, hr₁, rfl⟩, ⟨z₂, hz₂, r₂, hr₂, rfl⟩⟩
    set r : ℝ := max r₁ r₂
    have hr : 0 ≤ r := le_max_of_le_left hr₁
    by_cases hr0 : r = 0
    · have hr₁0 : r₁ = 0 := le_antisymm (hr0 ▸ le_max_left r₁ r₂) hr₁
      have hr₂0 : r₂ = 0 := le_antisymm (hr0 ▸ le_max_right r₁ r₂) hr₂
      refine ⟨(y, z), ⟨hy, hz⟩, 0, le_rfl, ?_⟩
      rw [hr₁0, hr₂0, zero_smul, zero_smul, zero_smul]
      rfl
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have ht₁ : r₁ / r ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hr₁ hr, (div_le_one hrpos).2 (le_max_left r₁ r₂)⟩
      have ht₂ : r₂ / r ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hr₂ hr, (div_le_one hrpos).2 (le_max_right r₁ r₂)⟩
      have hy' : y + (r₁ / r) • (y₁ - y) ∈ K := hK.add_smul_sub_mem hy hy₁ ht₁
      have hz' : z + (r₂ / r) • (z₂ - z) ∈ L := hL.add_smul_sub_mem hz hz₂ ht₂
      refine ⟨(y + (r₁ / r) • (y₁ - y), z + (r₂ / r) • (z₂ - z)), ⟨hy', hz'⟩, r, hr, ?_⟩
      apply Prod.ext
      · change r₁ • (y₁ - y) = r • (y + (r₁ / r) • (y₁ - y) - y)
        rw [add_sub_cancel_left, smul_smul, mul_div_cancel₀ r₁ hr0]
      · change r₂ • (z₂ - z) = r • (z + (r₂ / r) • (z₂ - z) - z)
        rw [add_sub_cancel_left, smul_smul, mul_div_cancel₀ r₂ hr0]

private lemma normal_prod {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Y] [NormedSpace ℝ Z] (K : Set Y) (L : Set Z)
    {y : Y} (hy : y ∈ K) {z : Z} (hz : z ∈ L) (μ : (Y × Z) →L[ℝ] ℝ) :
    μ ∈ normal (K ×ˢ L) (y, z) ↔
      μ.comp (ContinuousLinearMap.inl ℝ Y Z) ∈ normal K y ∧
      μ.comp (ContinuousLinearMap.inr ℝ Y Z) ∈ normal L z := by
  constructor
  · intro hμ
    constructor
    · intro y' hy'
      have hpair : ((y', z) - (y, z) : Y × Z) = (y' - y, 0) :=
        Prod.ext rfl (sub_self z)
      have hle : μ ((y', z) - (y, z)) ≤ 0 := hμ (y', z) ⟨hy', hz⟩
      rw [hpair] at hle
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hle
    · intro z' hz'
      have hpair : ((y, z') - (y, z) : Y × Z) = (0, z' - z) :=
        Prod.ext (sub_self y) rfl
      have hle : μ ((y, z') - (y, z)) ≤ 0 := hμ (y, z') ⟨hy, hz'⟩
      rw [hpair] at hle
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hle
  · rintro ⟨h1, h2⟩ ⟨y', z'⟩ ⟨hy', hz'⟩
    have hsplit : ((y', z') - (y, z) : Y × Z) = (y' - y, 0) + (0, z' - z) :=
      Prod.ext (add_zero (y' - y)).symm (zero_add (z' - z)).symm
    have h1' : μ (y' - y, 0) ≤ 0 := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using h1 y' hy'
    have h2' : μ (0, z' - z) ≤ 0 := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using h2 z' hz'
    rw [hsplit, map_add]
    exact add_nonpos h1' h2'

private lemma main_proof {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    (K : Set Y) (L : Set Z) (hK : Convex ℝ K) (hL : Convex ℝ L)
    (y : Y) (hy : y ∈ K) (z : Z) (hz : z ∈ L) :
    radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z ∧
    closure (radial (K ×ˢ L) (y, z)) = closure (radial K y) ×ˢ closure (radial L z) ∧
    ∀ μ : (Y × Z) →L[ℝ] ℝ,
      μ ∈ normal (K ×ˢ L) (y, z) ↔
        μ.comp (ContinuousLinearMap.inl ℝ Y Z) ∈ normal K y ∧
        μ.comp (ContinuousLinearMap.inr ℝ Y Z) ∈ normal L z := by
  have hrad : radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z :=
    radial_prod K L hK hL hy hz
  refine ⟨hrad, ?_, normal_prod K L hy hz⟩
  rw [hrad, closure_prod_eq]

end OMA.S_arxiv_2410_18776.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ hK hL y hy z hz
  exact OMA.S_arxiv_2410_18776.ProofAux.main_proof K L hK hL y hy z hz
