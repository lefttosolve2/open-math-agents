import OMAReductions.R_mo_452089_R1

-- Credit: @icypeppers
-- The reduction already proves both eigenvalue formulas and nonvanishing.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/256888 (via LTS Wiki)
theorem OMA.solution : OMA.R_mo_452089_R1.H1 :=
  OMA.R_mo_452089_R1.explicit_families

namespace OMA.SphereFamilies
open OMA.S_mo_452089

/-- The two families have independent parameters even after restriction to the sphere.
Opposite points recover the constant term. H1 then detects any remaining difference. -/
theorem unique_parameters {c b : Fin 3 → ℝ} {l r : R4 →L[ℝ] ℝ}
    (h : ∀ x ∈ unitSphere3, ∀ i, c i + d0 l i x = b i + d0 r i x) :
    c = b ∧ l = r := by
  have hd (f : R4 →L[ℝ] ℝ) (i : Fin 3) (x : R4) :
      d0 f i x = f (frameVec i x) := by simp [d0, frameDeriv]
  have he (x : R4) (hx : x ∈ unitSphere3) (i : Fin 3) :
      c i + l (frameVec i x) = b i + r (frameVec i x) := by
    simpa only [hd] using h x hx i
  have hc : c = b := by
    funext i
    let e : R4 := Pi.single 0 1
    have hp : e ∈ unitSphere3 := by
      norm_num [e, unitSphere3, Set.mem_ofPred_eq, Pi.single_apply, Fin.ext_iff]
    have hn : -e ∈ unitSphere3 := by
      simpa [unitSphere3, Set.mem_ofPred_eq] using hp
    have hneg : frameVec i (-e) = -frameVec i e := by
      ext j
      fin_cases i <;> fin_cases j <;> simp [frameVec]
    have hm := he (-e) hn i
    rw [hneg, map_neg, map_neg] at hm
    linarith only [hm, he e hp i]
  refine ⟨hc, ?_⟩
  subst b
  apply sub_eq_zero.mp
  by_contra hne
  obtain ⟨x, hx, i, hi⟩ := (OMA.R_mo_452089_R1.explicit_families.2 (l - r) hne).2.1
  apply hi
  rw [hd, ContinuousLinearMap.sub_apply]
  exact sub_eq_zero.mpr (add_left_cancel (he x hx i))

end OMA.SphereFamilies
