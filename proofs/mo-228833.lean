import OMAStatements.S_mo_228833
import Mathlib

-- Problem: mo-228833
-- Upstream: https://mathoverflow.net/questions/228833
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_228833

open OMA.S_mo_228833

private theorem integral_cubic (c₀ c₁ c₂ c₃ a b : ℝ) :
    (∫ x in a..b, c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 + c₃ * (b ^ 4 - a ^ 4) / 4 := by
  let F (x : ℝ) := c₀ * x + (c₁ / 2) * x ^ 2 + (c₂ / 3) * x ^ 3 + (c₃ / 4) * x ^ 4
  have h (x : ℝ) : HasDerivAt F (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) x := by
    have H := (((hasDerivAt_id' x).const_mul c₀).add
      (((hasDerivAt_id' x).pow 2).const_mul (c₁ / 2))).add
      (((hasDerivAt_id' x).pow 3).const_mul (c₂ / 3))
    convert H.add (((hasDerivAt_id' x).pow 4).const_mul (c₃ / 4)) using 1 <;> first | rfl | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (show IntervalIntegrable (fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) _ a b from
      (show Continuous (fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) by
        fun_prop).intervalIntegrable a b)]
  dsimp [F]
  ring

private theorem integral_affine (c d a b : ℝ) :
    (∫ x in a..b, c + d * x) = c * (b - a) + d * (b ^ 2 - a ^ 2) / 2 := by
  simpa using integral_cubic c d 0 0 a b

private theorem energy_formula (u w : Face) :
    energy u w = 2 * (dx u * dx w + dy u * dy w) := by
  unfold energy areaInt
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  let c := dx u * dx w + dy u * dy w
  have h : (fun y : ℝ => (1 - y / 2 - (y / 2 - 1)) * c) = fun y => 2 * c + (-c) * y := by
    funext y
    ring
  change (∫ y in (0 : ℝ)..2, (1 - y / 2 - (y / 2 - 1)) * c) = 2 * c
  rw [h, integral_affine]
  ring

private theorem boundary_formula (u w : Face) :
    boundaryTerm u w = energy u w := by
  rw [energy_formula]
  have integrate (g : ℝ → ℝ) (c d : ℝ) (h : ∀ s, g s = c + d * s) :
      (∫ s in (0 : ℝ)..1, g s) = c + d / 2 := by
    rw [show g = (fun s => c + d * s) from funext h, integral_affine]
    ring
  unfold boundaryTerm
  rw [integrate _ (w.left * baseFlux u) ((w.right - w.left) * baseFlux u),
    integrate _ (w.left * leftFlux u) ((w.top - w.left) * leftFlux u),
    integrate _ (w.right * rightFlux u) ((w.top - w.right) * rightFlux u)]
  all_goals
    try intro s
    simp only [val, baseFlux, leftFlux, rightFlux, dx, dy]
    ring

private theorem mass_pole (a : ℝ) (w : Face) :
    mass ⟨a, 0, 0⟩ w = a * (2 * w.top + w.left + w.right) / 6 := by
  let c := (w.left + w.right) / 2
  let d := dy w
  unfold mass areaInt
  have inner (y : ℝ) :
      (∫ x in (y / 2 - 1)..(1 - y / 2), val ⟨a, 0, 0⟩ x y * val w x y) =
        (a * c) * y + (a * d - a * c / 2) * y ^ 2 + (-a * d / 2) * y ^ 3 := by
    have h : (fun x => val ⟨a, 0, 0⟩ x y * val w x y) =
        fun x => (a * y / 2) * (c + d * y) + ((a * y / 2) * dx w) * x := by
      funext x
      dsimp [val, dx, dy, c, d]
      ring
    rw [h, integral_affine]
    ring
  simp only [inner]
  have h : (fun y : ℝ => (a * c) * y + (a * d - a * c / 2) * y ^ 2 + (-a * d / 2) * y ^ 3) =
      fun y => 0 + (a * c) * y + (a * d - a * c / 2) * y ^ 2 + (-a * d / 2) * y ^ 3 := by
    funext y
    rw [zero_add]
  rw [h, integral_cubic]
  dsimp [c, d, dy]
  ring

noncomputable def poles (a : ℝ) : Field := ⟨a, -a, fun _ => 0⟩

private theorem mass_poles (a : ℝ) (w : Field) :
    assemble mass (poles a) w = (4 / 3) * a * (w.north - w.south) := by
  have h (i : Fin 4) :
      mass (cap (poles a).north (poles a) i) (cap w.north w i) +
        mass (cap (poles a).south (poles a) i) (cap w.south w i) =
      a * (w.north - w.south) / 3 := by
    change mass ⟨a, 0, 0⟩ (cap w.north w i) +
      mass ⟨-a, 0, 0⟩ (cap w.south w i) = _
    rw [mass_pole, mass_pole]
    dsimp [cap]
    ring
  simp only [assemble, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem energy_poles (a : ℝ) (w : Field) :
    assemble energy (poles a) w = 2 * a * (w.north - w.south) := by
  have h (i : Fin 4) :
      energy (cap (poles a).north (poles a) i) (cap w.north w i) +
        energy (cap (poles a).south (poles a) i) (cap w.south w i) =
      a * (w.north - w.south) / 2 := by
    rw [energy_formula, energy_formula]
    dsimp [poles, cap, dx, dy]
    ring
  simp only [assemble, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

noncomputable def amplitude (t : ℝ) : ℝ := Real.exp (-(3 / 2) * t)

private theorem amplitude_deriv (t : ℝ) :
    HasDerivAt amplitude (-(3 / 2) * amplitude t) t := by
  unfold amplitude
  simpa only [mul_one, one_mul, mul_comm] using ((hasDerivAt_id' t).const_mul (-(3 / 2) : ℝ)).exp

theorem pole_heat : heat (fun t => poles (amplitude t)) := by
  intro w t
  simp only [mass_poles, energy_poles]
  convert (((amplitude_deriv t).const_mul (4 / 3)).mul_const (w.north - w.south)) using 1 <;> first | rfl | ring

theorem pole_flux (t : ℝ) :
    assemble boundaryTerm (poles (amplitude t)) (poles (amplitude t)) > 0 ∧
    ∀ i : Fin 4, rightFlux (cap (poles (amplitude t)).north (poles (amplitude t)) i) +
      leftFlux (cap (poles (amplitude t)).north (poles (amplitude t)) (i + 1)) ≠ 0 := by
  have ha : 0 < amplitude t := Real.exp_pos _
  constructor
  · have h : boundaryTerm = energy := funext fun u => funext (boundary_formula u)
    rw [h, energy_poles]
    dsimp [poles]
    exact mul_pos (mul_pos (by norm_num) ha) (sub_pos.mpr (by linarith))
  · intro i
    dsimp [rightFlux, leftFlux, cap, poles, dx, dy]
    intro h
    linarith

theorem face_data (f : Face) :
    val f 0 2 = f.top ∧ val f (-1) 0 = f.left ∧ val f 1 0 = f.right ∧
      ∀ x y : ℝ, HasDerivAt (fun z => val f z y) (dx f) x ∧
        HasDerivAt (val f x) (dy f) y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold val dx dy
    ring
  · unfold val dx dy
    ring
  · unfold val dx dy
    ring
  · intro x y
    constructor
    · simpa only [val, mul_one] using (((hasDerivAt_id' x).const_mul (dx f)).const_add
        ((f.left + f.right) / 2)).add_const (dy f * y)
    · change HasDerivAt (fun z => (f.left + f.right) / 2 + dx f * x + dy f * z) (dy f) y
      simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (dy f)).const_add
        ((f.left + f.right) / 2 + dx f * x)

theorem edge_data (w : Field) (p s : ℝ) (i : Fin 4) :
    val (cap p w i) (1 - s) (2 * s) = val (cap p w (i + 1)) (s - 1) (2 * s) ∧
    val (cap w.north w i) (2 * s - 1) 0 = val (cap w.south w i) (2 * s - 1) 0 := by
  constructor <;> simp only [val, cap, dx, dy] <;> ring

end OMA.Aux_mo_228833

theorem OMA.solution : type_of% @OMA.S_mo_228833.main := by
  open OMA.Aux_mo_228833 in
  exact ⟨face_data, edge_data, boundary_formula, ⟨fun t => poles (amplitude t), pole_heat, pole_flux⟩⟩
