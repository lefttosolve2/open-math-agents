import OMAReductions.R_DeGiorgi_DeGiorgi_six_R1_H2_R1

-- Step DeGiorgi.DeGiorgi_six.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `DeGiorgi.DeGiorgi_six.R1.H2.R1.H1`

Proves the three analytic components of the origin-line translation reduction for 6D Allen–Cahn:
1. **Translation invariance of `DeGiorgi.IsBoundedSolution`**: for `v y = u (x + y)`, `C²`
   regularity and global boundedness transfer immediately, and the orthonormal-basis formula
   `laplacian_eq_iteratedFDeriv_orthonormalBasis` combined with `iteratedFDeriv_comp_add_left`
   yields `Δ v y = Δ u (x + y)`, preserving `Δ v + v - v ^ 3 = 0`.
2. **Translation invariance of `DeGiorgi.HasPositiveDeriv`**: `differentiableAt_comp_add_left`,
   `DifferentiableAt.lineDeriv_eq_fderiv`, and `fderiv_comp_add_left` show
   `lineDeriv ℝ v y e₀ = lineDeriv ℝ u (x + y) e₀ > 0`.
3. **`ciSup` threshold characterization**: global boundedness of `u` gives `BddAbove` for the
   origin line `t ↦ u (t • e₀)`, so approaching `1` within every `ε > 0` forces `1 ≤ ⨆ t, u (t • e₀)`.
-/

namespace OMA.DeGiorgiSixTranslationH1

open InnerProductSpace
open scoped Laplacian

private lemma translate_solution (u : EuclideanSpace ℝ (Fin 6) → ℝ)
    (hu : DeGiorgi.IsBoundedSolution u) (x : EuclideanSpace ℝ (Fin 6)) :
    DeGiorgi.IsBoundedSolution (fun y => u (x + y)) := by
  refine ⟨hu.regular.comp (contDiff_const.add contDiff_id), ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun y => hC (x + y)⟩
  · intro y
    have hlap : Δ (fun z => u (x + z)) y = Δ u (x + y) := by
      have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (fun z => u (x + z))
        (EuclideanSpace.basisFun (Fin 6) ℝ)
      have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
        (EuclideanSpace.basisFun (Fin 6) ℝ)
      rw [congrFun hL1 y, congrFun hL2 (x + y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedFDeriv_comp_add_left 2 x y]
    rw [hlap]
    exact hu.solution (x + y)

private lemma translate_pos (u : EuclideanSpace ℝ (Fin 6) → ℝ)
    (hu : DeGiorgi.IsBoundedSolution u) (hpos : DeGiorgi.HasPositiveDeriv u)
    (x : EuclideanSpace ℝ (Fin 6)) :
    DeGiorgi.HasPositiveDeriv (fun y => u (x + y)) := by
  intro y
  have hud : DifferentiableAt ℝ u (x + y) :=
    (hu.regular.differentiable (by norm_num)) (x + y)
  have hvd : DifferentiableAt ℝ (fun z => u (x + z)) y :=
    (differentiableAt_comp_add_left x).mpr hud
  rw [hvd.lineDeriv_eq_fderiv, fderiv_comp_add_left x]
  have h3 := hpos (x + y)
  rwa [hud.lineDeriv_eq_fderiv] at h3

private lemma one_le_ciSup_of_forall_lt (u : EuclideanSpace ℝ (Fin 6) → ℝ)
    (hu : DeGiorgi.IsBoundedSolution u)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 1 - ε < u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))) :
    1 ≤ ⨆ t : ℝ, u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) := by
  have hbdd : BddAbove (Set.range fun t : ℝ => u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))) := by
    obtain ⟨C, hC⟩ := hu.bounded
    refine ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (le_abs_self _).trans (hC _)
  by_contra hlt
  have hlt' : (⨆ t : ℝ, u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))) < 1 := lt_of_not_ge hlt
  set S : ℝ := ⨆ t : ℝ, u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))
  obtain ⟨t, ht⟩ := h (1 - S) (by linarith)
  have hle : u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) ≤ S := le_ciSup hbdd t
  linarith

end OMA.DeGiorgiSixTranslationH1

open OMA.DeGiorgiSixTranslationH1 in
theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_six_R1_H2_R1.H1 :=
  ⟨translate_solution, translate_pos, one_le_ciSup_of_forall_lt⟩
