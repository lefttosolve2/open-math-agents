import OMAStatements.S_arxiv_2608_09327
import Mathlib

/-!
# Proof of arXiv:2608.09327 Section 2.2: Convexity of the relativistic Euler admissible set

We prove directly that:
1. `margin U = U.2 - ‖U.1‖` is concave on `Set.univ` by the triangle inequality and positive homogeneity of `‖·‖`.
2. `admissible d = {U | 0 < U.1 0 ∧ 0 < margin U}` is open as the intersection of preimages of `Set.Ioi 0` under two continuous maps.
3. `admissible d` is convex since both `U ↦ U.1 0` (linear) and `margin` (concave) preserve strict positivity under nontrivial convex combinations.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  have hconc : ConcaveOn ℝ Set.univ (OMA.S_arxiv_2608_09327.margin (d := d)) := by
    refine ⟨convex_univ, ?_⟩
    intro U _ V _ a b ha hb _
    have hnorm : ‖a • U.1 + b • V.1‖ ≤ a * ‖U.1‖ + b * ‖V.1‖ := by
      calc
        ‖a • U.1 + b • V.1‖ ≤ ‖a • U.1‖ + ‖b • V.1‖ := norm_add_le _ _
        _ = a * ‖U.1‖ + b * ‖V.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    change a * (U.2 - ‖U.1‖) + b * (V.2 - ‖V.1‖) ≤
      (a * U.2 + b * V.2) - ‖a • U.1 + b • V.1‖
    linarith
  have hopen : IsOpen (OMA.S_arxiv_2608_09327.admissible d) := by
    have hcont1 : Continuous (fun U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => U.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) 0).comp continuous_fst
    have hcont2 : Continuous (OMA.S_arxiv_2608_09327.margin (d := d)) :=
      continuous_snd.sub (continuous_norm.comp continuous_fst)
    have hset : OMA.S_arxiv_2608_09327.admissible d =
        (fun U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => U.1 0) ⁻¹' Set.Ioi 0 ∩
          OMA.S_arxiv_2608_09327.margin ⁻¹' Set.Ioi 0 := rfl
    rw [hset]
    exact (isOpen_Ioi.preimage hcont1).inter (isOpen_Ioi.preimage hcont2)
  have hconv : Convex ℝ (OMA.S_arxiv_2608_09327.admissible d) := by
    intro U hU V hV a b ha hb hab
    rcases hU with ⟨hU1, hU2⟩
    rcases hV with ⟨hV1, hV2⟩
    have hpos_comb : ∀ x y : ℝ, 0 < x → 0 < y → 0 < a * x + b * y := by
      intro x y hx hy
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    refine ⟨?_, ?_⟩
    · change 0 < (a • U.1 + b • V.1) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact hpos_comb (U.1 0) (V.1 0) hU1 hV1
    · have hm := hconc.2 (Set.mem_univ U) (Set.mem_univ V) ha hb hab
      have hpos_m : 0 < a • OMA.S_arxiv_2608_09327.margin U +
          b • OMA.S_arxiv_2608_09327.margin V := by
        simpa [smul_eq_mul] using hpos_comb _ _ hU2 hV2
      exact lt_of_lt_of_le hpos_m hm
  exact ⟨hconc, hopen, hconv⟩
