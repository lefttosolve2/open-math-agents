import OMAReductions.R_mo_37942_R1

-- Step mo-37942.R1.H1: hypothesis H1 of reduction mo-37942.R1
-- Credit: @para1lel
-- H1 := ∀ (k : Sphere 1 → Sphere 3) (F : Sphere 1 × Interval → Sphere 3)     (θ : Interval → ℝ),     ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ θ → θ 0 = 0 →     (∀ x t, let v := (k x).1       (F (x, t)).1 = WithLp.toLp 2 ![Real.cos (θ t) * v 0 - Real.sin (θ t) * v 2,         v 1, Real.sin (θ t) * v 0 + Real.cos (θ t) * v 2, v 3]) →     ∃ G : Sphere 3 × Interval → Sphere 3,       ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓡 3) ∞ G ∧       (∀ t : Interval, ∃ e : Sphere 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere 3,         ∀ y, e y = G (y, t)) ∧       (∀ y, G (y, 0) = y) ∧ (∀ x t, G (k x, t) = F (x, t))

open scoped Manifold ContDiff unitInterval
open OMA.S_mo_37942

namespace PlaneRotation

private abbrev E := EuclideanSpace ℝ (Fin 4)
private instance : Fact (Module.finrank ℝ E = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private noncomputable def coords (a : ℝ) (v : E) : Fin 4 → ℝ :=
  ![Real.cos a * v 0 - Real.sin a * v 2, v 1,
    Real.sin a * v 0 + Real.cos a * v 2, v 3]

private theorem rotate_mem (a : ℝ) (y : Sphere 3) : WithLp.toLp 2 (coords a y.val) ∈ Sphere 3 := by
  have hn : ‖(y.val : E)‖ = 1 := by simp
  rw [Metric.mem_sphere, dist_zero_right, ← hn, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_succ, coords, Real.norm_eq_abs, sq_abs]
  linear_combination (y.val 0 ^ 2 + y.val 2 ^ 2) * Real.sin_sq_add_cos_sq a

private noncomputable def rotate (a : ℝ) (y : Sphere 3) : Sphere 3 :=
  ⟨WithLp.toLp 2 (coords a y.val), rotate_mem a y⟩

private theorem undo (a : ℝ) (y : Sphere 3) : rotate (-a) (rotate a y) = y := by
  refine Subtype.ext (PiLp.ext ?_)
  intro i
  fin_cases i <;> simp [rotate, coords, Real.cos_neg, Real.sin_neg]
  · linear_combination y.val 0 * Real.sin_sq_add_cos_sq a
  · linear_combination y.val 2 * Real.sin_sq_add_cos_sq a

private theorem zero_angle (y : Sphere 3) : rotate 0 y = y := by
  refine Subtype.ext (PiLp.ext ?_)
  intro i
  fin_cases i <;> simp [rotate, coords]

-- Work with the angle itself as the second variable. Time-dependent and
-- fixed rotations are then both specializations of this smooth map.
private noncomputable abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)

private theorem smooth_coords : ContMDiff J 𝓘(ℝ, Fin 4 → ℝ) ∞
    (fun z : Sphere 3 × ℝ => coords z.2 z.1.val) := by
  have hcoe : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ (Subtype.val : Sphere 3 → E) :=
    contMDiff_coe_sphere
  have hv (i : Fin 4) : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun z : Sphere 3 × ℝ => z.1.val i) :=
    (EuclideanSpace.proj i).contMDiff.comp (hcoe.comp contMDiff_fst)
  have ha : ContMDiff J 𝓘(ℝ, ℝ) ∞ (Prod.snd : Sphere 3 × ℝ → ℝ) := contMDiff_snd
  have hc := Real.contDiff_cos.contMDiff.comp ha
  have hs := Real.contDiff_sin.contMDiff.comp ha
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact (hc.mul (hv 0)).sub (hs.mul (hv 2))
  · exact hv 1
  · exact (hs.mul (hv 0)).add (hc.mul (hv 2))
  · exact hv 3

private theorem smooth : ContMDiff J (𝓡 3) ∞ (fun z : Sphere 3 × ℝ => rotate z.2 z.1) := by
  have h : ContMDiff J 𝓘(ℝ, E) ∞
      (fun z : Sphere 3 × ℝ => WithLp.toLp 2 (coords z.2 z.1.val)) :=
    PiLp.contDiff_toLp.contMDiff.comp smooth_coords
  exact h.codRestrict_sphere (n := 3) (fun z => rotate_mem z.2 z.1)

private theorem smooth_fixed (a : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (rotate a) := by
  have hi : ContMDiff (𝓡 3) (𝓡 3) ∞ (id : Sphere 3 → Sphere 3) := contMDiff_id
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun _ : Sphere 3 => a) := contMDiff_const
  have h := smooth.comp (hi.prodMk ha)
  exact h

private noncomputable def diffeo (a : ℝ) : Sphere 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere 3 where
  toFun := rotate a
  invFun := rotate (-a)
  left_inv := undo a
  right_inv := fun y => by simpa only [neg_neg] using undo (-a) y
  contMDiff_toFun := smooth_fixed a
  contMDiff_invFun := smooth_fixed (-a)

end PlaneRotation

open PlaneRotation in
theorem OMA.solution : OMA.R_mo_37942_R1.H1 := by
  intro k F θ hθ hzero hF
  refine ⟨fun z => rotate (θ z.2) z.1, ?_, fun t => ⟨diffeo (θ t), fun _ => rfl⟩, ?_, ?_⟩
  · have hy : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓡 3) ∞
        (Prod.fst : Sphere 3 × Interval → Sphere 3) := contMDiff_fst
    have ht : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
        (Prod.snd : Sphere 3 × Interval → Interval) := contMDiff_snd
    have h := smooth.comp (hy.prodMk (hθ.comp ht))
    exact h
  · intro y
    change rotate (θ 0) y = y
    rw [hzero]
    exact zero_angle y
  · exact fun x t => Subtype.ext (hF x t).symm

