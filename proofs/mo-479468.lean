import OMAStatements.S_mo_479468

open scoped Bundle ContDiff Manifold
open Set

namespace Mo479468Flat

noncomputable section

@[simp] theorem coord_zero (x : ℝ) : coord (0 : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) = 0 := rfl

@[simp] theorem coord_smul {x : ℝ} (a : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) :
    coord (a • u) = a * coord u := rfl

/-- The tangent coordinates of the standard real chart are the bundle trivialization. -/
theorem mdiffAt_section_iff {Y : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x} {x : ℝ} :
    MDiffAt (T% Y) x ↔ MDiffAt (fun y : ℝ => coord (Y y)) x := by
  rw [mdifferentiableAt_section]
  simp only [trivializationAt_model_space_apply] ; rfl

/-- The standard Riemannian metric on the real model is constant in its tangent chart. -/
theorem inner_eq_mul (x : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) :
    inner ℝ u v = coord u * coord v := by
  change coord v * coord u = coord u * coord v
  exact mul_comm _ _

local instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ω ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ)) :=
  ⟨(riemannianMetricVectorSpace ℝ).inner, (riemannianMetricVectorSpace ℝ).contMDiff,
    fun _ _ _ => rfl⟩

noncomputable def flatConnection : CovariantDerivative 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ)) where
  toFun Y x := mvfderiv 𝓘(ℝ, ℝ) (fun y : ℝ => coord (Y y)) x
  isCovariantDerivativeOnUniv := by
    constructor
    · intro Y Z x hY hZ _
      exact mvfderiv_add (mdiffAt_section_iff.mp hY) (mdiffAt_section_iff.mp hZ)
    · intro Y f x hY hf _
      exact mvfderiv_smul hf (mdiffAt_section_iff.mp hY)

theorem flat_apply (Y : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) :
    coord (flatConnection Y x u) = coord u * deriv (fun y : ℝ => coord (Y y)) x := by
  change mvfderiv 𝓘(ℝ, ℝ) (fun y : ℝ => coord (Y y)) x u = _
  simp only [mvfderiv, mfderiv_eq_fderiv]
  change (fderiv ℝ (fun y : ℝ => coord (Y y)) x : ℝ → ℝ) (coord u) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul]

theorem flat_metricCompatible : flatConnection.IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X Y Z _ hY hZ
  simp only [inner_eq_mul]
  rw [mvfderiv_fun_mul (mdiffAt_section_iff.mp hY) (mdiffAt_section_iff.mp hZ)]
  change (coord (Y x) * coord (flatConnection Z x (X x)) +
    coord (Z x) * coord (flatConnection Y x (X x))) = _
  ring

theorem flat_torsionFree : flatConnection.torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x _ _
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change coord (flatConnection Y x (X x)) - coord (flatConnection X x (Y x)) =
    VectorField.lieBracketWithin ℝ (fun y => coord (X y)) (fun y => coord (Y y)) univ x
  rw [VectorField.lieBracketWithin_univ]
  simp only [flat_apply, VectorField.lieBracket, fderiv_eq_smul_deriv, smul_eq_mul]

@[simp] theorem unitSection_coordinate (x : ℝ) : coord (unitSection x) = 1 := rfl

/-- Uniqueness on differentiable sections. In rank one, metric compatibility
already determines the connection by testing against the unit tangent section. -/
theorem metricCompatible_eq_flat (cov : CovariantDerivative 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ)))
    (hcov : cov.IsMetricCompatible) {Y : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x} {x : ℝ}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) :
    cov Y x u = flatConnection Y x u := by
  let e := unitSection
  have he : MDiffAt (T% e) x := by
    apply mdiffAt_section_iff.mpr
    simpa [e] using (mdifferentiableAt_const (c := (1 : ℝ)) (x := x))
  have heFlat : coord (flatConnection e x u) = 0 := by simp [flat_apply, e]
  have samePair (A B : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) (hA : MDiffAt (T% A) x)
      (hB : MDiffAt (T% B) x) :
      inner ℝ (cov A x u) (B x) + inner ℝ (A x) (cov B x u) =
      inner ℝ (flatConnection A x u) (B x) + inner ℝ (A x) (flatConnection B x u) :=
    (hcov.mvfderiv_inner_eq (fun _ => u) hA hB).symm.trans
      (flat_metricCompatible.mvfderiv_inner_eq (fun _ => u) hA hB)
  have heCov : coord (cov e x u) = 0 := by
    have h := samePair e e he he
    simp only [inner_eq_mul, show coord (e x) = 1 by rfl, heFlat, mul_one, one_mul, add_zero] at h
    linarith
  have h := samePair Y e hY he
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  change coord (cov Y x u) = coord (flatConnection Y x u)
  simpa only [inner_eq_mul, show coord (e x) = 1 by rfl, heCov, heFlat, mul_one, mul_zero,
    add_zero] using h

/-- For every pulled-back ambient section, the frame formula agrees with the
ambient connection in the velocity direction. -/
theorem alongCurve_pullback (c : ℝ → ℝ) (Y : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) (s : ℝ)
    (hc : DifferentiableAt ℝ c s) (hY : MDiffAt (T% Y) (c s)) :
    alongCurve c (fun r => Y (c r)) s =
      flatConnection Y (c s) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c s)).symm (deriv c s)) := by
  have hY' : DifferentiableAt ℝ (fun y : ℝ => coord (Y y)) (c s) :=
    (mdiffAt_section_iff.mp hY).differentiableAt
  change deriv ((fun y : ℝ => coord (Y y)) ∘ c) s = coord (flatConnection Y (c s) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c s)).symm (deriv c s)))
  rw [deriv_comp s hY' hc, flat_apply]
  change deriv (fun y : ℝ => coord (Y y)) (c s) * deriv c s =
    deriv c s * deriv (fun y : ℝ => coord (Y y)) (c s)
  exact mul_comm _ _

/-- A section along any curve is its actual coefficient times the ambient unit
tangent section pulled back along the curve. This is the frame used above. -/
theorem alongCurve_in_unit_frame (c : ℝ → ℝ) (W : ∀ s : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c s)) (s : ℝ) :
    W s = coord (W s) • (unitSection (c s)) := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c s)).injective
  change coord (W s) = coord (W s) * 1
  exact (mul_one _).symm

theorem curveVelocity_coordinate (c : ℝ → ℝ) (s : ℝ) :
    coord (curveVelocity c s) = deriv c s := by
  unfold curveVelocity
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ c s : ℝ → ℝ) (coord (unitSection s)) = _
  rw [fderiv_eq_smul_deriv, unitSection_coordinate, one_smul]

/-- The connection's curve formula satisfies the Leibniz rule in the actual fibers. -/
theorem alongCurve_smul (c : ℝ → ℝ) (W : ∀ s : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c s))
    {f : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s)
    (hW : DifferentiableAt ℝ (fun r : ℝ => coord (W r)) s) :
    alongCurve c (fun r => f r • W r) s =
      deriv f s • W s + f s • alongCurve c W s := by
  change deriv (fun r => f r * coord (W r)) s =
    deriv f s * coord (W s) + f s * deriv (fun r : ℝ => coord (W r)) s
  have h := (hf.hasDerivAt.mul hW.hasDerivAt).deriv
  have hmul : (f * fun r : ℝ => coord (W r)) = (fun r => f r * coord (W r)) := rfl
  rw [hmul] at h
  exact h

@[simp] theorem alongCurve_unit (c : ℝ → ℝ) (s : ℝ) :
    alongCurve c (fun r => unitSection (c r)) s = 0 := by
  change deriv (fun _ : ℝ => (1 : ℝ)) s = 0
  simp

/-- The pulled-back connection is uniquely determined by its product rule
and the vanishing derivative of the pulled-back constant frame. -/
theorem alongCurve_eq_of_unit_and_leibniz
    (c : ℝ → ℝ) (D : (∀ s : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c s)) → ∀ s : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c s))
    (hunit : ∀ s, D (fun r => unitSection (c r)) s = 0)
    (hleibniz : ∀ (f : ℝ → ℝ) (W : ∀ s : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c s)) (s : ℝ),
      DifferentiableAt ℝ f s →
      DifferentiableAt ℝ (fun r : ℝ => coord (W r)) s →
      D (fun r => f r • W r) s = deriv f s • W s + f s • D W s)
    (W : ∀ s : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c s)) (s : ℝ)
    (hW : DifferentiableAt ℝ (fun r : ℝ => coord (W r)) s) :
    D W s = alongCurve c W s := by
  let f : ℝ → ℝ := fun r => coord (W r)
  let e : ∀ r : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c r) := fun r => unitSection (c r)
  have hW_eq : W = fun r => f r • e r := funext (alongCurve_in_unit_frame c W)
  have he : DifferentiableAt ℝ (fun r : ℝ => coord (e r)) s := by
    simp [e]
  conv_lhs => rw [hW_eq]
  rw [hleibniz f e s hW he, show D e s = 0 from hunit s, smul_zero, add_zero]
  change deriv f s * 1 = deriv f s
  exact mul_one _

end
end Mo479468Flat

namespace OMA.S_mo_479468
open scoped ContDiff
noncomputable section

def tVelocity (a : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ := deriv (a s) t

def sVelocity (a : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ := deriv (fun u => a u t) s

def lineEnergy (a : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, inner ℝ (tVelocity a s t) (tVelocity a s t) / 2

def lineConnectionAlong (w : ℝ → ℝ) (q : ℝ) : ℝ := deriv w q

def exampleVariation (s t : ℝ) : ℝ := s + (1 + s ^ 2) * t

private theorem real_inner_eq_mul (x y : ℝ) : inner ℝ x y = x * y := by
  change y * x = x * y
  exact mul_comm _ _

private theorem example_tVelocity (s t : ℝ) :
    tVelocity exampleVariation s t = 1 + s ^ 2 := by
  unfold tVelocity exampleVariation
  have h := ((hasDerivAt_id' t).const_mul (1 + s ^ 2)).const_add s
  simp [h.deriv]

private theorem example_sVelocity (s t : ℝ) :
    sVelocity exampleVariation s t = 1 + 2 * s * t := by
  unfold sVelocity exampleVariation
  have h := (hasDerivAt_id' s).add (((hasDerivAt_pow 2 s).const_add 1).mul_const t)
  convert h.deriv using 1
  · apply congrArg (fun f : ℝ → ℝ => deriv f s)
    funext z
    rfl
  · norm_num

private theorem example_energy_eq (s : ℝ) :
    lineEnergy exampleVariation s = (1 + s ^ 2) ^ 2 / 2 := by
  simp [lineEnergy, example_tVelocity, pow_two]

private theorem example_energy_deriv (s : ℝ) :
    deriv (lineEnergy exampleVariation) s = 2 * s * (1 + s ^ 2) := by
  have h := (((hasDerivAt_pow 2 s).const_add 1).pow 2).div_const 2
  rw [show lineEnergy exampleVariation = fun u => (1 + u ^ 2) ^ 2 / 2 from
    funext example_energy_eq]
  convert h.deriv using 1
  · apply congrArg (fun f : ℝ → ℝ => deriv f s)
    funext z
    rfl
  · norm_num
    ring

theorem example_energy_second : deriv (deriv (lineEnergy exampleVariation)) 0 = 2 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul
    ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
  rw [show deriv (lineEnergy exampleVariation) = fun u => 2 * u * (1 + u ^ 2) from
    funext example_energy_deriv]
  convert h.deriv using 1
  · apply congrArg (fun f : ℝ → ℝ => deriv f 0)
    funext z
    rfl
  · norm_num

theorem example_quote_boundary :
    -boundary (fun t => inner ℝ (sVelocity exampleVariation 0 t)
      (lineConnectionAlong (fun s => tVelocity exampleVariation s t) 0)) = 0 := by
  have hd (t : ℝ) :
      lineConnectionAlong (fun s => tVelocity exampleVariation s t) 0 = 0 := by
    rw [lineConnectionAlong, show (fun s => tVelocity exampleVariation s t) =
      (fun s => 1 + s ^ 2) from funext fun s => example_tVelocity s t]
    simp [((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).deriv]
  simp [hd, boundary]

theorem example_correct_boundary :
    boundary (fun t => deriv (fun s =>
      inner ℝ (sVelocity exampleVariation s t) (tVelocity exampleVariation s t)) 0) = 2 := by
  have hd (t : ℝ) :
      deriv (fun s => inner ℝ (sVelocity exampleVariation s t)
        (tVelocity exampleVariation s t)) 0 = 2 * t := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const t).const_add 1
    have hb := h.mul ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
    simp only [real_inner_eq_mul, example_tVelocity, example_sVelocity]
    convert hb.deriv using 1
    · apply congrArg (fun f : ℝ → ℝ => deriv f 0)
      funext z
      rfl
    · norm_num
  change deriv (fun s => inner ℝ (sVelocity exampleVariation s 1)
    (tVelocity exampleVariation s 1)) 0 -
    deriv (fun s => inner ℝ (sVelocity exampleVariation s 0)
      (tVelocity exampleVariation s 0)) 0 = 2
  rw [hd 1, hd 0]
  norm_num

theorem example_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => exampleVariation p.1 p.2) := by
  unfold exampleVariation
  fun_prop

theorem example_line_geodesics (s t : ℝ) :
    lineConnectionAlong (tVelocity exampleVariation s) t = 0 := by
  have ht : tVelocity exampleVariation s = (fun _ => 1 + s ^ 2) :=
    funext (example_tVelocity s)
  simp [lineConnectionAlong, ht]

theorem example_regular (s t : ℝ) : tVelocity exampleVariation s t ≠ 0 := by
  rw [example_tVelocity]
  exact ne_of_gt (by positivity)

end
end OMA.S_mo_479468

open scoped Bundle Manifold ContDiff
open Mo479468Flat

namespace OMA.S_mo_479468
noncomputable section

private theorem coord_tangentT (a : ℝ → ℝ → ℝ) (s t : ℝ) :
    coord (tangentT a s t) = tVelocity a s t :=
  curveVelocity_coordinate (a s) t

private theorem coord_tangentV (a : ℝ → ℝ → ℝ) (s t : ℝ) :
    coord (tangentV a s t) = sVelocity a s t :=
  curveVelocity_coordinate (fun r => a r t) s

private theorem coord_alongT (a : ℝ → ℝ → ℝ) (s t : ℝ) :
    coord (alongT a s t) = lineConnectionAlong (tVelocity a s) t := by
  change deriv (fun r => coord (tangentT a s r)) t = deriv (tVelocity a s) t
  simp only [coord_tangentT]

private theorem coord_alongVofT (a : ℝ → ℝ → ℝ) (s t : ℝ) :
    coord (alongVofT a s t) = lineConnectionAlong (fun r => tVelocity a r t) s := by
  change deriv (fun r => coord (tangentT a r t)) s = deriv (fun r => tVelocity a r t) s
  simp only [coord_tangentT]

private theorem example_acceleration (t : ℝ) :
    coord (alongCurve (fun r => exampleVariation r t)
      (fun r => tangentV exampleVariation r t) 0) = 2 * t := by
  change deriv (fun r => coord (tangentV exampleVariation r t)) 0 = 2 * t
  simp only [coord_tangentV, example_sVelocity]
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const t).const_add 1
  simp [h.deriv]

private theorem tangentEnergy_eq (a : ℝ → ℝ → ℝ) :
    tangentEnergy a = lineEnergy a := by
  funext s
  simp only [tangentEnergy, lineEnergy, inner_eq_mul, coord_tangentT, real_inner_eq_mul]

private theorem example_mixed_energy :
    deriv (fun u => deriv (mixedEnergy exampleVariation u) 0) 0 = 2 := by
  have hu (u : ℝ) :
      deriv (mixedEnergy exampleVariation u) 0 = deriv (lineEnergy exampleVariation) u := by
    have hf : DifferentiableAt ℝ (lineEnergy exampleVariation) (u + 0) := by
      rw [show lineEnergy exampleVariation = fun r => (1 + r ^ 2) ^ 2 / 2 from
        funext example_energy_eq]
      fun_prop
    have hg : DifferentiableAt ℝ (fun v : ℝ => u + v) (0 : ℝ) := by fun_prop
    rw [show mixedEnergy exampleVariation u =
      (fun v : ℝ => lineEnergy exampleVariation (u + v)) from by
        funext v
        unfold mixedEnergy
        rw [tangentEnergy_eq]]
    have h := deriv_comp (0 : ℝ) hf hg
    change deriv (fun v : ℝ => lineEnergy exampleVariation (u + v)) 0 =
      deriv (lineEnergy exampleVariation) (u + 0) * deriv (fun v : ℝ => u + v) 0 at h
    simpa using h
  rw [show (fun u => deriv (mixedEnergy exampleVariation u) 0) =
    deriv (lineEnergy exampleVariation) from funext hu, example_energy_second]

theorem completed : type_of% @OMA.S_mo_479468.main := by
  refine ⟨exampleVariation, example_smooth.contMDiff, ?_, ?_, ?_, ?_, example_mixed_energy, ?_, ?_, ?_⟩
  · intro s t
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (exampleVariation s t)).injective
    change coord (alongT exampleVariation s t) = coord 0
    rw [coord_alongT, coord_zero, example_line_geodesics]
  · intro s t h
    have hc := congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (exampleVariation s t) => coord v) h
    rw [coord_tangentT, coord_zero] at hc
    exact example_regular s t hc
  · rw [tangentEnergy_eq, example_energy_deriv]
    norm_num
  · rw [tangentEnergy_eq, example_energy_second]
  · have h := example_quote_boundary
    simpa only [quotedBoundary, inner_eq_mul, coord_tangentV, coord_alongVofT,
      real_inner_eq_mul] using h
  · norm_num [accelerationBoundary, boundary, inner_eq_mul, example_acceleration,
      coord_tangentT, example_tVelocity]
  · rw [tangentEnergy_eq, example_energy_second]
    have h := example_correct_boundary
    simpa only [correctedBoundary, inner_eq_mul, coord_tangentV, coord_tangentT,
      real_inner_eq_mul] using h

end
end OMA.S_mo_479468

theorem OMA.solution : type_of% @OMA.S_mo_479468.main := OMA.S_mo_479468.completed
