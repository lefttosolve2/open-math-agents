import OMAStatements.S_mo_228833
import Mathlib

/-!
All integrals are of polynomials and are computed with one antiderivative formula.
The boundary term equals the energy (Green's formula on each face). For the heat
flow take poles 0 and rim values e^(-6t) (1,-1,1,-1): on each face the field is
-σ x, its mass against w is -(σ dx w)/3 and its energy is -σ (w_(i+1) - w_i), so
stiffness = 6 · mass along this vector. The boundary sum is 16 e^(-12t) > 0 and the
paired north conormal fluxes add up to -4 e^(-6t) ρ_i ≠ 0.
-/

open OMA.S_mo_228833 in
theorem OMA.solution : type_of% @OMA.S_mo_228833.main := by
  have hpoly : ∀ p q c0 c1 c2 c3 : ℝ,
      ∫ s in p..q, (c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3) =
        (c0 * q + c1 * (q * q) / 2 + c2 * (q * q * q) / 3 + c3 * (q * q * q * q) / 4) -
        (c0 * p + c1 * (p * p) / 2 + c2 * (p * p * p) / 3 + c3 * (p * p * p * p) / 4) := by
    intro p q c0 c1 c2 c3
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => c0 * s + c1 * (s * s) / 2 + c2 * (s * s * s) / 3 + c3 * (s * s * s * s) / 4)
    · intro s _
      have h1 := hasDerivAt_id' s
      have h2 := h1.mul h1
      have h3 := h2.mul h1
      have h4 := h3.mul h1
      show HasDerivAt _ (c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3) s
      exact ((((h1.const_mul c0).add ((h2.const_mul c1).div_const 2)).add
        ((h3.const_mul c2).div_const 3)).add ((h4.const_mul c3).div_const 4)).congr_deriv
          (by simp only [Pi.mul_apply]; ring)
    · exact (by fun_prop : Continuous fun s : ℝ => c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3).intervalIntegrable p q
  have hM : ∀ (σ : ℝ) (h : OMA.S_mo_228833.Face),
      mass ⟨0, σ, -σ⟩ h = -(σ * dx h) / 3 := by
    intro σ h
    have inner : ∀ y : ℝ, ∫ x in (y / 2 - 1)..(1 - y / 2), val ⟨0, σ, -σ⟩ x y * val h x y =
        (-(2 / 3) * σ * dx h) + (-3 / 2 * (-(2 / 3) * σ * dx h)) * y +
          (3 / 4 * (-(2 / 3) * σ * dx h)) * y ^ 2 + (-1 / 8 * (-(2 / 3) * σ * dx h)) * y ^ 3 := by
      intro y
      have e : (fun x => val ⟨0, σ, -σ⟩ x y * val h x y) = fun x =>
          0 + (-σ * ((h.left + h.right) / 2 + dy h * y)) * x + (-σ * dx h) * x ^ 2 + 0 * x ^ 3 := by
        funext x
        simp only [val, dx, dy]
        ring
      rw [e, hpoly]
      ring
    show ∫ y in (0 : ℝ)..2, ∫ x in (y / 2 - 1)..(1 - y / 2), val ⟨0, σ, -σ⟩ x y * val h x y = _
    simp only [inner]
    rw [hpoly]
    ring
  have hE : ∀ u w : OMA.S_mo_228833.Face, energy u w = 2 * (dx u * dx w + dy u * dy w) := by
    intro u w
    have inner : ∀ y : ℝ, ∫ _x in (y / 2 - 1)..(1 - y / 2), (dx u * dx w + dy u * dy w) =
        2 * (dx u * dx w + dy u * dy w) + (-(dx u * dx w + dy u * dy w)) * y + 0 * y ^ 2 +
          0 * y ^ 3 := by
      intro y
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    show ∫ y in (0 : ℝ)..2, ∫ _x in (y / 2 - 1)..(1 - y / 2), (dx u * dx w + dy u * dy w) = _
    simp only [inner]
    rw [hpoly]
    ring
  have hB : ∀ u w : OMA.S_mo_228833.Face, boundaryTerm u w = energy u w := by
    intro u w
    have h1 : ∫ s in (0 : ℝ)..1, val w (2 * s - 1) 0 * baseFlux u =
        ((w.left + w.right) / 2) * baseFlux u := by
      have e : (fun s => val w (2 * s - 1) 0 * baseFlux u) = fun s =>
          ((w.left + w.right) / 2 - dx w) * baseFlux u + (2 * dx w * baseFlux u) * s +
            0 * s ^ 2 + 0 * s ^ 3 := by
        funext s
        simp only [val]
        ring
      rw [e, hpoly]
      ring
    have h2 : ∫ s in (0 : ℝ)..1, val w (s - 1) (2 * s) * leftFlux u =
        ((w.left + w.right) / 2 - dx w / 2 + dy w) * leftFlux u := by
      have e : (fun s => val w (s - 1) (2 * s) * leftFlux u) = fun s =>
          ((w.left + w.right) / 2 - dx w) * leftFlux u + ((dx w + 2 * dy w) * leftFlux u) * s +
            0 * s ^ 2 + 0 * s ^ 3 := by
        funext s
        simp only [val]
        ring
      rw [e, hpoly]
      ring
    have h3 : ∫ s in (0 : ℝ)..1, val w (1 - s) (2 * s) * rightFlux u =
        ((w.left + w.right) / 2 + dx w / 2 + dy w) * rightFlux u := by
      have e : (fun s => val w (1 - s) (2 * s) * rightFlux u) = fun s =>
          ((w.left + w.right) / 2 + dx w) * rightFlux u + ((2 * dy w - dx w) * rightFlux u) * s +
            0 * s ^ 2 + 0 * s ^ 3 := by
        funext s
        simp only [val]
        ring
      rw [e, hpoly]
      ring
    rw [boundaryTerm, h1, h2, h3, hE]
    simp only [baseFlux, leftFlux, rightFlux]
    ring
  refine ⟨?_, ?_, hB, ?_⟩
  · intro f
    refine ⟨?_, ?_, ?_, fun x y => ⟨?_, ?_⟩⟩
    · simp only [val, dx, dy]
      ring
    · simp only [val, dx, dy]
      ring
    · simp only [val, dx, dy]
      ring
    · exact ((((hasDerivAt_id' x).const_mul (dx f)).const_add ((f.left + f.right) / 2)).add_const
        (dy f * y)).congr_deriv (mul_one _)
    · exact (((hasDerivAt_id' y).const_mul (dy f)).const_add
        ((f.left + f.right) / 2 + dx f * x)).congr_deriv (mul_one _)
  · intro w p s i
    constructor <;> simp only [cap, val, dx, dy] <;> ring
  · obtain ⟨ρ, hρ, hρsq⟩ : ∃ ρ : Fin 4 → ℝ, (∀ i, ρ (i + 1) = -ρ i) ∧ ∀ i, ρ i * ρ i = 1 :=
      ⟨![1, -1, 1, -1], by intro i; fin_cases i <;> simp, by intro i; fin_cases i <;> simp⟩
    have hcapu : ∀ (r q : ℝ) (i : Fin 4),
        cap q (⟨0, 0, fun i => Real.exp (-6 * r) * ρ i⟩ : OMA.S_mo_228833.Field) i =
          ⟨q, Real.exp (-6 * r) * ρ i, -(Real.exp (-6 * r) * ρ i)⟩ := by
      intro r q i
      show (⟨q, Real.exp (-6 * r) * ρ i, Real.exp (-6 * r) * ρ (i + 1)⟩ :
        OMA.S_mo_228833.Face) = _
      rw [hρ, mul_neg]
    have hM' : ∀ (σ q : ℝ) (w : OMA.S_mo_228833.Field) (i : Fin 4),
        mass ⟨0, σ, -σ⟩ (cap q w i) = -(σ * ((w.rim (i + 1) - w.rim i) / 2)) / 3 :=
      fun σ q w i => hM σ (cap q w i)
    have hE' : ∀ (σ q : ℝ) (w : OMA.S_mo_228833.Field) (i : Fin 4),
        energy ⟨0, σ, -σ⟩ (cap q w i) = -(σ * (w.rim (i + 1) - w.rim i)) := by
      intro σ q w i
      rw [hE]
      simp only [dx, dy, cap]
      ring
    have hmassu : ∀ (r : ℝ) (w : OMA.S_mo_228833.Field),
        assemble mass (⟨0, 0, fun i => Real.exp (-6 * r) * ρ i⟩ : OMA.S_mo_228833.Field) w =
          Real.exp (-6 * r) * (-(1 / 3) * ∑ i, ρ i * (w.rim (i + 1) - w.rim i)) := by
      intro r w
      simp only [assemble, hcapu, hM']
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hEu : ∀ (r : ℝ) (w : OMA.S_mo_228833.Field),
        assemble energy (⟨0, 0, fun i => Real.exp (-6 * r) * ρ i⟩ : OMA.S_mo_228833.Field) w =
          Real.exp (-6 * r) * (-2 * ∑ i, ρ i * (w.rim (i + 1) - w.rim i)) := by
      intro r w
      simp only [assemble, hcapu, hE']
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hBE : ∀ u w : OMA.S_mo_228833.Field, assemble boundaryTerm u w = assemble energy u w := by
      intro u w
      simp only [assemble, hB]
    refine ⟨fun r => ⟨0, 0, fun i => Real.exp (-6 * r) * ρ i⟩, ?_, ?_⟩
    · intro w t
      simp only [hEu]
      exact ((((hasDerivAt_id' t).const_mul (-6)).exp).mul_const
        (-(1 / 3) * ∑ i, ρ i * (w.rim (i + 1) - w.rim i))).congr_deriv (by ring)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => hmassu r w)
    · intro t
      have hsq : ∀ i, ρ i * (Real.exp (-6 * t) * ρ (i + 1) - Real.exp (-6 * t) * ρ i) =
          -2 * Real.exp (-6 * t) := by
        intro i
        rw [hρ]
        linear_combination (-2 * Real.exp (-6 * t)) * hρsq i
      refine ⟨?_, fun i => ?_⟩
      · simp only [hBE, hEu, hsq, Fin.sum_univ_four]
        nlinarith [mul_pos (Real.exp_pos (-6 * t)) (Real.exp_pos (-6 * t))]
      · intro h
        simp only [rightFlux, leftFlux, dx, dy, cap, hρ] at h
        have h2 : -4 * Real.exp (-6 * t) = 0 := by
          linear_combination ρ i * h + 4 * Real.exp (-6 * t) * hρsq i
        linarith [Real.exp_pos (-6 * t)]
