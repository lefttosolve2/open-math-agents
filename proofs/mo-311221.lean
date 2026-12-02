import OMAStatements.S_mo_311221
import Mathlib

namespace OMA.W234

open OMA.S_mo_311221

noncomputable def Rq (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2
noncomputable def Pd (x v : Fin 2 → ℝ) : ℝ := x 0 * v 0 + x 1 * v 1
noncomputable def fF (x : Fin 2 → ℝ) : ℝ := 9 / 16 * Rq x + 3 / 32 * Rq x ^ 2
noncomputable def g1 (j : Fin 2) (x : Fin 2 → ℝ) : ℝ := (9 / 8 + 3 / 8 * Rq x) * x j
noncomputable def Hexp (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  9 / 16 * Rq p.1 + 3 / 32 * Rq p.1 ^ 2 + (9 / 8 + 3 / 8 * Rq p.1) * Pd p.1 p.2 +
    (9 / 16 + 3 / 16 * Rq p.1) * Rq p.2 + 3 / 8 * Pd p.1 p.2 ^ 2
noncomputable def gG : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

theorem line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ} {p d : E} {L : ℝ}
    (hd : DifferentiableAt ℝ h p) (hL : HasDerivAt (fun t : ℝ => h (p + t • d)) L 0) :
    fderiv ℝ h p d = L := by
  have hl : HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt hl (by simp)
  exact h1.unique hL

theorem hd_of {f g : ℝ → ℝ} {a b : ℝ} (h : HasDerivAt g a 0) (hfg : ∀ t, f t = g t)
    (hab : b = a) : HasDerivAt f b 0 := by
  have : f = g := funext hfg
  subst this; subst hab; exact h

theorem lin (u w : ℝ) : HasDerivAt (fun t : ℝ => u + t * w) w 0 := by
  simpa using (hasDerivAt_mul_const w).const_add u

theorem hR (x d : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => Rq (x + t • d)) (2 * Pd x d) 0 := by
  have := ((lin (x 0) (d 0)).pow 2).add ((lin (x 1) (d 1)).pow 2)
  refine hd_of this (fun t => ?_) ?_
  · simp [Rq]
  · simp [Pd]; ring

theorem hP (x v d e : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => Pd (x + t • d) (v + t • e)) (Pd d v + Pd x e) 0 := by
  have := ((lin (x 0) (d 0)).mul (lin (v 0) (e 0))).add ((lin (x 1) (d 1)).mul (lin (v 1) (e 1)))
  refine hd_of this (fun t => ?_) ?_
  · simp [Pd]
  · simp [Pd]; ring

theorem pd_fF (i : Fin 2) : partialDeriv i fF = g1 i := by
  funext x
  unfold partialDeriv
  apply line
  · unfold fF Rq; fun_prop
  · have := ((hR x (Pi.single i 1)).const_mul (9 / 16 : ℝ)).add
      (((hR x (Pi.single i 1)).pow 2).const_mul (3 / 32 : ℝ))
    refine hd_of this (fun t => ?_) ?_
    · simp [fF]
    · simp only [g1, Pd]
      fin_cases i <;> simp [Rq] <;> ring

theorem pd_g1 (i j : Fin 2) (x : Fin 2 → ℝ) : partialDeriv i (g1 j) x =
    3 / 4 * x i * x j + (9 / 8 + 3 / 8 * Rq x) * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j := by
  unfold partialDeriv
  apply line
  · unfold g1 Rq; fun_prop
  · have := ((hR x (Pi.single i 1)).const_mul (3 / 8 : ℝ)).const_add (9 / 8 : ℝ) |>.mul
      (lin (x j) ((Pi.single i (1 : ℝ) : Fin 2 → ℝ) j))
    refine hd_of this (fun t => ?_) ?_
    · simp [g1]
    · have : Pd x (Pi.single i 1) = x i := by fin_cases i <;> simp [Pd]
      simp [this]; left; ring

theorem pd_const (i : Fin 2) (c : ℝ) (x : Fin 2 → ℝ) :
    partialDeriv i (fun _ : Fin 2 → ℝ => c) x = 0 := by
  simp [partialDeriv]

theorem christ (x : Fin 2 → ℝ) (k i j : Fin 2) : christoffel gG x k i j = 0 := by
  simp [christoffel, gG, pd_const]

theorem ham_eq : taylorHam2 gG fF = Hexp := by
  funext p
  simp only [taylorHam2, riemHessian, christ, zero_mul, Finset.sum_const_zero, sub_zero, pd_fF,
    pd_g1, Fin.sum_univ_two, Hexp, g1, fF, Pd]
  simp [Rq]
  ring

theorem dHexp (p d : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : fderiv ℝ Hexp p d =
    9 / 16 * (2 * Pd p.1 d.1) + 3 / 32 * (2 * Rq p.1 * (2 * Pd p.1 d.1)) +
    ((3 / 8 * (2 * Pd p.1 d.1)) * Pd p.1 p.2 + (9 / 8 + 3 / 8 * Rq p.1) * (Pd d.1 p.2 + Pd p.1 d.2)) +
    ((3 / 16 * (2 * Pd p.1 d.1)) * Rq p.2 + (9 / 16 + 3 / 16 * Rq p.1) * (2 * Pd p.2 d.2)) +
    3 / 8 * (2 * Pd p.1 p.2 * (Pd d.1 p.2 + Pd p.1 d.2)) := by
  apply line
  · unfold Hexp Rq Pd; fun_prop
  · have a1 := hR p.1 d.1
    have a2 := hR p.2 d.2
    have a3 := hP p.1 p.2 d.1 d.2
    have := ((((a1.const_mul (9 / 16 : ℝ)).add ((a1.pow 2).const_mul (3 / 32 : ℝ))).add
      (((a1.const_mul (3 / 8 : ℝ)).const_add (9 / 8 : ℝ)).mul a3)).add
      (((a1.const_mul (3 / 16 : ℝ)).const_add (9 / 16 : ℝ)).mul a2)).add
      ((a3.pow 2).const_mul (3 / 8 : ℝ))
    refine hd_of this (fun t => ?_) ?_
    · simp [Hexp]
    · simp

end OMA.W234

namespace OMA.W234

noncomputable def xo (s : ℝ) : Fin 2 → ℝ := ![Real.cos s, Real.sin s]
noncomputable def vo (s : ℝ) : Fin 2 → ℝ :=
  ![2 / 3 * (-Real.cos s - Real.sin s), 2 / 3 * (Real.cos s - Real.sin s)]
noncomputable def dxo (s : ℝ) : Fin 2 → ℝ := ![-Real.sin s, Real.cos s]
noncomputable def dvo (s : ℝ) : Fin 2 → ℝ :=
  ![2 / 3 * (Real.sin s - Real.cos s), 2 / 3 * (-Real.sin s - Real.cos s)]

theorem metric : OMA.S_mo_311221.IsSmoothRiemannianMetric Set.univ gG := by
  refine ⟨isOpen_univ, fun i j => contDiffOn_const, fun x _ => ⟨by simp [gG], ?_⟩⟩
  intro v hv
  have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  simp [gG, Fin.sum_univ_two, Matrix.one_apply]
  rcases this with h | h
  · have := pow_pos (abs_pos.mpr h) 2
    nlinarith [sq_nonneg (v 1), sq_abs (v 0)]
  · have := pow_pos (abs_pos.mpr h) 2
    nlinarith [sq_nonneg (v 0), sq_abs (v 1)]

theorem derivs (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s => xo s i) (dxo t i) t ∧ HasDerivAt (fun s => vo s i) (dvo t i) t := by
  fin_cases i
  · refine ⟨?_, ?_⟩
    · simpa [xo, dxo] using Real.hasDerivAt_cos t
    · have := (((Real.hasDerivAt_cos t).neg.sub (Real.hasDerivAt_sin t)).const_mul (2 / 3 : ℝ))
      simp only [vo, dvo]
      refine this.congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall
        (fun s => by simp))
      simp
  · refine ⟨?_, ?_⟩
    · simpa [xo, dxo] using Real.hasDerivAt_sin t
    · have := (((Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)).const_mul (2 / 3 : ℝ))
      simp only [vo, dvo]
      refine this.congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall
        (fun s => by simp))
      simp

end OMA.W234

open OMA.W234 in
theorem OMA.solution : type_of% @OMA.S_mo_311221.main := by
  refine ⟨2, Set.univ, gG, fF, xo, vo, dxo, dvo, 2 * Real.pi, by norm_num, metric, ?_,
    by positivity, fun _ => trivial, fun t i => derivs t i, ?_, ?_, ⟨0, Real.pi, ?_⟩⟩
  · unfold fF Rq; fun_prop
  · intro t δx δv
    rw [ham_eq, dHexp]
    simp [OMA.S_mo_311221.omegaG, gG, pd_const, Fin.sum_univ_two, Matrix.one_apply, Rq, Pd,
      xo, vo, dxo, dvo]
    linear_combination (Real.cos t * (δv 0 / 2 - δx 0 / 6 + δx 1 / 3) +
      Real.sin t * (δv 1 / 2 - δx 0 / 3 - δx 1 / 6)) *
      Real.sin_sq_add_cos_sq t
  · intro t
    simp [xo, vo]
  · intro h
    have := congrFun (congrArg Prod.fst h) 0
    simp [xo] at this
    norm_num at this
