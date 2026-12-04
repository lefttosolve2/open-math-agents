import OMAStatements.S_mo_469886

/-!
Disproof for MathOverflow 469886. In `ℝ³`, the plane `P = {x₂ = 0}` is a strong deformation retract
(squash the last coordinate), but it is not simply connected at infinity: for `C = {0}` and any
compact `D`, a large circle in `P \ D` is not null-homotopic in `P \ {0}` (project to `ℂ \ {0}` and
lift through the covering `exp : ℂ → ℂ \ {0}`: the lift of the circle does not close up).
-/

open unitInterval

namespace OMA.P469886

open OMA.S_mo_469886

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane `x₂ = 0`. -/
def P : Set E3 := {x | x 2 = 0}

/-- Projection of `ℝ³` onto the first two coordinates, as a complex number. -/
noncomputable def proj (x : E3) : ℂ :=
  ((EuclideanSpace.proj (0 : Fin 3) x : ℝ) : ℂ) + ((EuclideanSpace.proj (1 : Fin 3) x : ℝ) : ℂ) * Complex.I

theorem continuous_proj : Continuous proj := by
  unfold proj; fun_prop

theorem proj_re (x : E3) : (proj x).re = x 0 := by simp [proj]
theorem proj_im (x : E3) : (proj x).im = x 1 := by simp [proj]

/-- The plane `ℂ ≅ P`. -/
noncomputable def incl (z : ℂ) : E3 :=
  z.re • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + z.im • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

theorem continuous_incl : Continuous incl := by
  unfold incl; fun_prop

theorem incl_apply (z : ℂ) : incl z 0 = z.re ∧ incl z 1 = z.im ∧ incl z 2 = 0 := by
  simp [incl, PiLp.single_apply]

theorem proj_incl (z : ℂ) : proj (incl z) = z := by
  apply Complex.ext <;> simp [proj_re, proj_im, (incl_apply z).1, (incl_apply z).2.1]

/-- The strong deformation retraction of `ℝ³` onto `P`. -/
theorem sdr : IsStrongDeformationRetract P := by
  refine ⟨⟨fun p => p.2 - ((p.1 : ℝ) * EuclideanSpace.proj (2 : Fin 3) p.2) •
      EuclideanSpace.single (2 : Fin 3) 1, by fun_prop⟩, ?_, ?_, ?_⟩
  · intro x; simp
  · intro x; simp [P, PiLp.single_apply]
  · intro t a ha
    simp only [P, Set.mem_setOf_eq] at ha
    simp [ha]

end OMA.P469886

open OMA.P469886 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469886.main) := by
  intro h
  obtain ⟨D, hD, -, -, hloop⟩ := h 3 P sdr {0} isCompact_singleton (by
    intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp [P])
  obtain ⟨M, hM⟩ := (hD.image continuous_proj).isBounded.exists_norm_le
  set R : ℝ := max M 0 + 1 with hRdef
  have hR : 0 < R := by positivity
  have hRM : M < R := by have := le_max_left M 0; linarith
  -- the big circle in `P`
  let c : I → ℂ := fun t => (R : ℂ) * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = R := by simp [c]
  have hc1 : c 1 = R := by
    simp only [c, Set.Icc.coe_one, mul_one]
    rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I,
      mul_one]
  have hcn : ∀ t, ‖c t‖ = R := by
    intro t; simp only [c, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
  let γ : Path (incl R) (incl R) :=
    { toFun := fun t => incl (c t)
      continuous_toFun := continuous_incl.comp hc
      source' := by simp [hc0]
      target' := by simp [hc1] }
  have hγ : ∀ t, γ t ∈ P \ D := by
    intro t
    refine ⟨(incl_apply _).2.2, fun hd => ?_⟩
    have := hM (proj (γ t)) ⟨_, hd, rfl⟩
    change ‖proj (incl (c t))‖ ≤ M at this
    rw [proj_incl, hcn] at this
    linarith
  obtain ⟨F, hF⟩ := hloop _ γ hγ
  have hne : ∀ p, proj (F p) ≠ 0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hF p
    apply h2
    simp only [Set.mem_singleton_iff]
    have h0 : F p 0 = 0 := by rw [← proj_re, hp]; simp
    have h1' : F p 1 = 0 := by rw [← proj_im, hp]; simp
    simp only [P, Set.mem_setOf_eq] at h1
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1'
    · simpa using h1
  let B := {z : ℂ // z ≠ 0}
  let G : C(I × I, B) := ⟨fun p => ⟨proj (F p), hne p⟩, (continuous_proj.comp F.continuous).subtype_mk _⟩
  let γ₀ : C(I, B) := ⟨fun t => G (0, t), by fun_prop⟩
  let γ₁ : C(I, B) := ⟨fun t => G (1, t), by fun_prop⟩
  have hG : γ₀.HomotopicRel γ₁ {0, 1} := by
    refine ⟨ContinuousMap.HomotopyWith.mk (ContinuousMap.Homotopy.mk G (fun _ => rfl) (fun _ => rfl))
      (fun s t ht => ?_)⟩
    apply Subtype.ext
    change proj (F (s, t)) = proj (F (0, t))
    rw [F.eq_fst s ht, F.eq_fst 0 ht]
  have hγ0 : ∀ t, (γ₀ t : ℂ) = c t := by
    intro t; change proj (F (0, t)) = c t
    rw [F.apply_zero]; exact proj_incl _
  have hγ1 : ∀ t, (γ₁ t : ℂ) = R := by
    intro t; change proj (F (1, t)) = R
    rw [F.apply_one]; simp [proj_incl]
  have cov := Complex.isCoveringMap_exp
  set e : ℂ := (Real.log R : ℂ)
  have hexp : Complex.exp e = R := by rw [← Complex.ofReal_exp, Real.exp_log hR]
  have h0 : γ₀ 0 = ⟨Complex.exp e, Complex.exp_ne_zero e⟩ := Subtype.ext (by rw [hγ0, hc0]; exact hexp.symm)
  have h1 : γ₁ 0 = ⟨Complex.exp e, Complex.exp_ne_zero e⟩ := Subtype.ext (by rw [hγ1]; exact hexp.symm)
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hG e h0 h1
  -- explicit lifts
  let Γ₀ : C(I, ℂ) := ⟨fun t => e + ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  let Γ₁ : C(I, ℂ) := ContinuousMap.const I e
  have hΓ₀ : Γ₀ = cov.liftPath γ₀ e h0 := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, by simp [Γ₀]⟩
    funext t
    apply Subtype.ext
    simp only [Function.comp_apply]
    rw [hγ0]
    simp only [Γ₀, ContinuousMap.coe_mk, c, Complex.exp_add, hexp]
  have hΓ₁ : Γ₁ = cov.liftPath γ₁ e h1 := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, rfl⟩
    funext t
    apply Subtype.ext
    simp only [Function.comp_apply]
    rw [hγ1]
    simp [Γ₁, hexp]
  rw [← hΓ₀, ← hΓ₁] at key
  have := congrArg Complex.im key
  simp [Γ₀, Γ₁, e] at this
