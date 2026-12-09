import OMAStatements.S_mo_302016
import Mathlib

-- Problem: mo-302016
-- Upstream: https://mathoverflow.net/questions/302016
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux302016

open scoped Manifold ContDiff
open OMA.S_mo_302016

noncomputable def F (v : Euclidean 3) : Euclidean 5 :=
  WithLp.toLp 2 ![√3 * (v 0 * v 1), √3 * (v 0 * v 2), √3 * (v 1 * v 2),
    √3 / 2 * (v 0 ^ 2 - v 1 ^ 2), 1 / 2 * (v 0 ^ 2 + v 1 ^ 2 - 2 * v 2 ^ 2)]

instance (n : ℕ) : Fact (Module.finrank ℝ (Euclidean (n + 1)) = n + 1) := ⟨by simp⟩
instance : Fact (Module.finrank ℝ (Euclidean 5) = 4 + 1) := ⟨by simp⟩

lemma sq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma norm_F (v : Euclidean 3) : ‖F v‖ = ‖v‖ ^ 2 := by
  have h : ‖F v‖ ^ 2 = (‖v‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, F, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination ((v 0 * v 1) ^ 2 + (v 0 * v 2) ^ 2 + (v 1 * v 2) ^ 2
      + (v 0 ^ 2 - v 1 ^ 2) ^ 2 / 4) * sq3
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

lemma contDiff_F : ContDiff ℝ ω F := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [F] <;> fun_prop

lemma F_neg (v : Euclidean 3) : F (-v) = F v := by
  simp [F]

lemma coordD (p w : Euclidean 3) :
    fderiv ℝ F p w = WithLp.toLp 2 ![√3 * (p 0 * w 1 + p 1 * w 0), √3 * (p 0 * w 2 + p 2 * w 0),
      √3 * (p 1 * w 2 + p 2 * w 1), √3 * (p 0 * w 0 - p 1 * w 1),
      p 0 * w 0 + p 1 * w 1 - 2 * (p 2 * w 2)] := by
  have hF : HasFDerivAt F (fderiv ℝ F p) p :=
    (contDiff_F.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc := fun i => hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.1 hF.hasFDerivWithinAt i)
  have hp : ∀ j : Fin 3, HasFDerivAt (fun x : Euclidean 3 => x j)
      (EuclideanSpace.proj j : Euclidean 3 →L[ℝ] ℝ) p := fun j =>
    (EuclideanSpace.proj j : Euclidean 3 →L[ℝ] ℝ).hasFDerivAt
  ext i
  fin_cases i
  · have h1 := ((hp 0).mul (hp 1)).const_mul √3
    have := (hc 0).unique (by simpa [F] using h1)
    have := congrArg (fun L => L w) this
    simp at this
    simp [this]; ring
  · have h1 := ((hp 0).mul (hp 2)).const_mul √3
    have := (hc 1).unique (by simpa [F] using h1)
    have := congrArg (fun L => L w) this
    simp at this
    simp [this]; ring
  · have h1 := ((hp 1).mul (hp 2)).const_mul √3
    have := (hc 2).unique (by simpa [F] using h1)
    have := congrArg (fun L => L w) this
    simp at this
    simp [this]; ring
  · have h1 := ((((hp 0).pow 2).sub ((hp 1).pow 2))).const_mul (√3 / 2)
    have := (hc 3).unique (by simpa [F] using h1)
    have := congrArg (fun L => L w) this
    simp at this
    simp [this]; ring
  · have h1 := ((((hp 0).pow 2).add ((hp 1).pow 2)).sub (((hp 2).pow 2).const_mul 2)).const_mul (1 / 2 : ℝ)
    have := (hc 4).unique (by simpa [F] using h1)
    have := congrArg (fun L => L w) this
    simp at this
    simp [this]; ring

lemma norm_D (p w : Euclidean 3) (hp : ‖p‖ = 1) (hpw : inner ℝ p w = 0) :
    ‖fderiv ℝ F p w‖ = √3 * ‖w‖ := by
  have h : ‖fderiv ℝ F p w‖ ^ 2 = (√3 * ‖w‖) ^ 2 := by
    have hp2 : ‖p‖ ^ 2 = 1 := by rw [hp]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hp2
    rw [coordD, mul_pow, sq3, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hpw
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hp2 ⊢
    simp at hpw ⊢
    linear_combination ((p 0 * w 1 + p 1 * w 0) ^ 2 + (p 0 * w 2 + p 2 * w 0) ^ 2
      + (p 1 * w 2 + p 2 * w 1) ^ 2 + (p 0 * w 0 - p 1 * w 1) ^ 2) * sq3
      + 3 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * hp2
      + (p 0 * w 0 + p 1 * w 1 + p 2 * w 2) * hpw
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

lemma F_mem (x : UnitSphere 2) : F (x : Euclidean 3) ∈ Metric.sphere (0 : Euclidean 5) 1 := by
  have := x.2
  simp only [mem_sphere_iff_norm, sub_zero] at this ⊢
  rw [norm_F, this]; norm_num

noncomputable def f : UnitSphere 2 → UnitSphere 4 :=
  Set.codRestrict (fun x : UnitSphere 2 => F (x : Euclidean 3)) _ F_mem

lemma mvD_eq (p : UnitSphere 2) (v : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) (fun x : UnitSphere 2 => F (x : Euclidean 3)) p v =
      fderiv ℝ F p (mvfderiv (𝓡 2) (fun x : UnitSphere 2 => (x : Euclidean 3)) p v) := by
  have hg : MDifferentiableAt 𝓘(ℝ, Euclidean 3) 𝓘(ℝ, Euclidean 5) F (p : Euclidean 3) :=
    (contDiff_F.differentiable (by simp)).differentiableAt.mdifferentiableAt
  have hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Euclidean 3) (fun x : UnitSphere 2 => (x : Euclidean 3)) p :=
    (contMDiff_coe_sphere (n := 2) p).mdifferentiableAt one_ne_zero
  have := mfderiv_comp_apply p hg hf v
  rw [mfderiv_eq_fderiv] at this
  exact this

end OMA.Aux302016

open scoped Manifold ContDiff in
open OMA.S_mo_302016 OMA.Aux302016 in
theorem OMA.solution : type_of% @OMA.S_mo_302016.main := by
  refine ⟨√3, ?_, f, ⟨?_, ?_⟩, ?_⟩
  · rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · refine ContMDiff.codRestrict_sphere ?_ F_mem
    exact (contDiff_F.of_le (by simp)).contMDiff.comp (contMDiff_coe_sphere (n := 2))
  · intro p v
    change ‖mvfderiv (𝓡 2) (fun x : UnitSphere 2 => F (x : Euclidean 3)) p v‖ = _
    rw [mvD_eq]
    refine norm_D _ _ (by simp) ?_
    have h : mvfderiv (𝓡 2) (fun x : UnitSphere 2 => (x : Euclidean 3)) p v ∈
        (mvfderiv (𝓡 2) (fun x : UnitSphere 2 => (x : Euclidean 3)) p).range := ⟨v, rfl⟩
    rw [range_mvfderiv_subtypeVal] at h
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
  · let e : UnitSphere 2 := ⟨EuclideanSpace.single 2 1, by simp⟩
    refine ⟨e, -e, ?_, ?_⟩
    · intro h
      have := congrArg (fun x : UnitSphere 2 => (x : Euclidean 3) 2) h
      simp [e] at this
      linarith
    · apply Subtype.ext
      change F _ = F _
      simp [F_neg]
