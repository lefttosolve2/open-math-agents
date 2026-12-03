import OMAStatements.S_mo_338161
import Mathlib
open OMA.S_mo_338161
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_338161.main := by
  intro 𝕜 _ r c _ _ _ M _ b _ ε
  classical
  let t := matrixToEuclidean (1 : Matrix c c 𝕜)
  have hn (A : Matrix c c 𝕜) : ‖matrixToEuclidean A‖ = ‖A‖ := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    simp only [Real.rpow_two]
    rfl
  have he (X : Matrix c r 𝕜) : ‖t - matrixToEuclidean (X * M)‖ = ‖X * M - 1‖ := by
    dsimp only [t]
    rw [norm_sub_rev, ← map_sub, hn]
  have lower (X : Matrix c r 𝕜) (hX : (matrixSupport X).card ≤ b) : bestError M b ≤ ‖X * M - 1‖ := by
    let S := matrixSupport X
    have hS : S ∈ allowedPatterns b := by simpa [allowedPatterns, S] using hX
    have hx : X ∈ supportedMatrices S := by
      intro ij hij
      simpa [S, matrixSupport] using hij
    let U := attainableProducts M S
    have hy : matrixToEuclidean (X*M) ∈ U := ⟨X, hx, rfl⟩
    calc
      bestError M b ≤ patternError M S := Finset.inf'_le _ hS
      _ = ⨅ y : U, ‖t - (y : EuclideanSpace 𝕜 (c × c))‖ := Submodule.starProjection_minimal t
      _ ≤ ‖t - matrixToEuclidean (X*M)‖ := ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨_, hy⟩ : U)
      _ = _ := he X
  obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf' (s := allowedPatterns (c := c) (r := r) b) ⟨∅, by simp [allowedPatterns]⟩ (patternError M)
  change bestError M b = patternError M S at hmin
  let U := attainableProducts M S
  have hp : U.starProjection t ∈ U := by rw [Submodule.starProjection_apply]; exact Subtype.prop _
  obtain ⟨X, hx, hprod⟩ := hp
  change matrixToEuclidean (X*M) = U.starProjection t at hprod
  have hsub : matrixSupport X ⊆ S := by
    intro ij hij
    by_contra hnS
    have hzero := hx ij hnS
    simpa [matrixSupport, hzero] using hij
  have hcard : (matrixSupport X).card ≤ b := (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hS).2
  have herr : bestError M b = ‖X*M - 1‖ := by
    rw [hmin]; change ‖t - U.starProjection t‖ = _
    rw [← hprod, he]
  constructor
  · constructor
    · rintro ⟨Y, hY, h⟩; exact (lower Y hY).trans h
    · intro h; exact ⟨X, hcard, herr ▸ h⟩
  · constructor
    · rintro ⟨Y, hY, h⟩; exact lt_of_le_of_lt (lower Y hY) h
    · intro h; exact ⟨X, hcard, herr ▸ h⟩
