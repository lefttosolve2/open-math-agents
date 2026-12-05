import OMAStatements.S_mo_352999
import Mathlib

/-!
(1) ℤ is discrete, so it is a Lie group over the zero model and every self map is a solution;
the solution space is all of ℤ → ℤ with the product topology, which is not locally compact
(a neighbourhood of 0 contains all functions free at some coordinate), so it has no charts.
(2) A constant map is a solution with no inverse.
(3) The affine maps x ↦ a x + b, parametrised by (a, b).
-/

theorem OMA.solution : type_of% @OMA.S_mo_352999.main := by
  have sol1 : ∀ f : ℤ → ℤ, OMA.S_mo_352999.IsSolution OMA.S_mo_352999.intExp f :=
    fun _ => ⟨contMDiff_of_discreteTopology, rfl⟩
  refine ⟨⟨?_, sol1, ?_⟩, ?_, ?_⟩
  · exact { toIsManifold := IsManifold.of_discreteTopology _
            contMDiff_add := contMDiff_of_discreteTopology
            contMDiff_neg := contMDiff_of_discreteTopology }
  · intro n ⟨c⟩
    have lc : LocallyCompactSpace (OMA.S_mo_352999.Solutions OMA.S_mo_352999.intExp) :=
      ChartedSpace.locallyCompactSpace (Fin n → ℝ) _
    let f0 : OMA.S_mo_352999.Solutions OMA.S_mo_352999.intExp := ⟨fun _ => 0, sol1 _⟩
    obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds f0
    obtain ⟨u, hu, huK⟩ := (mem_nhds_subtype _ f0 K).1 hK
    obtain ⟨u', hu'u, hu'o, hmem⟩ := mem_nhds_iff.1 hu
    obtain ⟨I, w, hw, hIw⟩ := isOpen_pi_iff.1 hu'o f0.val hmem
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
    have hin : ∀ m : ℤ, (⟨Function.update (fun _ => (0 : ℤ)) j m, sol1 _⟩ :
        OMA.S_mo_352999.Solutions OMA.S_mo_352999.intExp) ∈ K := by
      intro m
      apply huK
      apply hu'u
      apply hIw
      intro a ha
      show Function.update (fun _ => (0 : ℤ)) j m a ∈ w a
      rw [Function.update_of_ne (show a ≠ j by rintro rfl; exact hj ha)]
      exact (hw a ha).2
    have hev : Continuous fun f : OMA.S_mo_352999.Solutions OMA.S_mo_352999.intExp => f.val j :=
      (continuous_apply j).comp continuous_subtype_val
    have hfin := (hKc.image hev).finite_of_discrete
    exact Set.infinite_univ (hfin.subset (fun m _ => ⟨_, hin m, by simp⟩))
  · intro E M _ _ _ _ _ exponential hexp h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    have sol : OMA.S_mo_352999.IsSolution exponential (fun _ => x) := by
      refine ⟨contMDiff_const, funext fun v => ?_⟩
      show x = exponential ⟨x, mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E)
        (fun _ : M => x) v.1 v.2⟩
      rw [mfderiv_const]
      exact (hexp x).symm
    obtain ⟨g, hg, -⟩ := h ⟨fun _ => x, sol⟩
    exact hxy ((congrFun hg x).symm.trans (congrFun hg y))
  · have hd : ∀ (p : ℝ × ℝ) (x : ℝ), deriv (fun x => p.1 * x + p.2) x = p.1 := fun p x =>
      (((hasDerivAt_id' x).const_mul p.1).add_const p.2).deriv.trans (mul_one _)
    refine ⟨{ toFun := fun p => ⟨fun x => p.1 * x + p.2,
                (contDiff_const.mul contDiff_id).add contDiff_const, fun x v => by
                  show p.1 * (x + v) + p.2 =
                    p.1 * x + p.2 + deriv (fun x => p.1 * x + p.2) x * v
                  rw [hd p x]
                  ring⟩
              invFun := fun f => (f.val 1 - f.val 0, f.val 0)
              left_inv := fun p => Prod.ext (by simp) (by simp)
              right_inv := fun f => Subtype.ext (funext fun x => by
                have h1 := f.property.2 0 x
                have h2 := f.property.2 0 1
                rw [zero_add] at h1 h2
                show (f.val 1 - f.val 0) * x + f.val 0 = f.val x
                linear_combination x * h2 - h1)
              continuous_toFun := Continuous.subtype_mk (continuous_pi fun x => by fun_prop) _
              continuous_invFun := Continuous.prodMk
                (((continuous_apply 1).comp continuous_subtype_val).sub
                  ((continuous_apply 0).comp continuous_subtype_val))
                ((continuous_apply 0).comp continuous_subtype_val) }, fun _ _ => rfl⟩
