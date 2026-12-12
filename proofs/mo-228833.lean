-- Upstream: statements/mo-228833.lean (declaration OMA.S_mo_228833.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_228833
import Mathlib

namespace OMA.S_mo_228833

lemma sb_lin (a b c d : ℝ) : (∫ s in c..d, a + b * s) = a * (d - c) + b * ((d ^ 2 - c ^ 2) / 2) := by
  have h : IntervalIntegrable (fun s : ℝ => b * s) MeasureTheory.volume c d :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const h, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

lemma sb_cub (a b c : ℝ) : (∫ y in (0 : ℝ)..2, a * y + b * y ^ 2 + c * y ^ 3) = 2 * a + 8 / 3 * b + 4 * c := by
  have h1 : IntervalIntegrable (fun y : ℝ => a * y) MeasureTheory.volume 0 2 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun y : ℝ => b * y ^ 2) MeasureTheory.volume 0 2 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun y : ℝ => c * y ^ 3) MeasureTheory.volume 0 2 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
  norm_num
  ring

lemma sb_area (P Q : ℝ → ℝ) :
    areaInt (fun x y => P y + Q y * x) = ∫ y in (0 : ℝ)..2, (2 - y) * P y := by
  unfold areaInt
  congr 1
  funext y
  rw [sb_lin]
  ring

lemma sb_energy (u w : Face) : energy u w = 2 * (dx u * dx w + dy u * dy w) := by
  have h := sb_area (fun _ => dx u * dx w + dy u * dy w) (fun _ => 0)
  simp only [zero_mul, add_zero] at h
  unfold energy
  rw [h, show (fun y : ℝ => (2 - y) * (dx u * dx w + dy u * dy w)) =
    fun y => 2 * (dx u * dx w + dy u * dy w) + (-(dx u * dx w + dy u * dy w)) * y from by
      funext y; ring, sb_lin]
  ring

lemma sb_mass (c : ℝ) (g : Face) : mass ⟨c, 0, 0⟩ g = c * (g.top / 3 + (g.left + g.right) / 6) := by
  unfold mass
  rw [show (fun x y => val ⟨c, 0, 0⟩ x y * val g x y) = fun x y =>
    c / 2 * y * ((g.left + g.right) / 2 + dy g * y) + (c / 2 * y * dx g) * x from by
      funext x y; simp only [val, dx, dy]; ring, sb_area,
    show (fun y : ℝ => (2 - y) * (c / 2 * y * ((g.left + g.right) / 2 + dy g * y))) = fun y =>
      (c * ((g.left + g.right) / 2)) * y + (c / 2 * (2 * dy g - (g.left + g.right) / 2)) * y ^ 2 +
        (-(c * dy g / 2)) * y ^ 3 from by funext y; ring, sb_cub]
  simp only [dy]
  ring

lemma sb_bdry (u w : Face) : boundaryTerm u w = energy u w := by
  rw [sb_energy]
  unfold boundaryTerm
  rw [show (fun s : ℝ => val w (2 * s - 1) 0 * baseFlux u) = fun s =>
      ((w.left + w.right) / 2 - dx w) * baseFlux u + (2 * dx w * baseFlux u) * s from by
        funext s; simp only [val]; ring,
    show (fun s : ℝ => val w (s - 1) (2 * s) * leftFlux u) = fun s =>
      ((w.left + w.right) / 2 - dx w) * leftFlux u + ((dx w + 2 * dy w) * leftFlux u) * s from by
        funext s; simp only [val]; ring,
    show (fun s : ℝ => val w (1 - s) (2 * s) * rightFlux u) = fun s =>
      ((w.left + w.right) / 2 + dx w) * rightFlux u + ((2 * dy w - dx w) * rightFlux u) * s from by
        funext s; simp only [val]; ring, sb_lin, sb_lin, sb_lin]
  simp only [baseFlux, leftFlux, rightFlux, dx, dy]
  ring

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    refine ⟨?_, ?_, ?_, fun x y => ⟨?_, ?_⟩⟩
    · simp only [val, dy]; ring
    · simp only [val, dx]; ring
    · simp only [val, dx]; ring
    · have h := (((hasDerivAt_id x).const_mul (dx f)).const_add ((f.left + f.right) / 2)).add_const (dy f * y)
      simp only [id, mul_one] at h
      exact h
    · have h := ((hasDerivAt_id y).const_mul (dy f)).const_add ((f.left + f.right) / 2 + dx f * x)
      simp only [id, mul_one] at h
      exact h
  · intro w p s i
    refine ⟨?_, ?_⟩
    · simp only [val, cap, dx, dy]; ring
    · simp only [val, cap, dx, dy]; ring
  · exact sb_bdry
  · let E : ℝ → ℝ := fun t => Real.exp (-3 / 2 * t)
    have hE : ∀ t, 0 < E t := fun t => Real.exp_pos _
    refine ⟨fun t => ⟨E t, -E t, fun _ => 0⟩, ?_, fun t => ⟨?_, fun i => ?_⟩⟩
    · intro w t
      have hm : ∀ r, assemble mass (⟨E r, -E r, fun _ => 0⟩ : Field) w =
          E r * (4 * (w.north - w.south) / 3) := by
        intro r
        simp only [assemble, cap, sb_mass, Fin.sum_univ_four]
        ring
      have he : assemble energy (⟨E t, -E t, fun _ => 0⟩ : Field) w = 2 * E t * (w.north - w.south) := by
        simp only [assemble, cap, sb_energy, Fin.sum_univ_four, dx, dy]
        ring
      show HasDerivAt (fun r => assemble mass (⟨E r, -E r, fun _ => 0⟩ : Field) w)
        (-assemble energy (⟨E t, -E t, fun _ => 0⟩ : Field) w) t
      rw [show (fun r => assemble mass (⟨E r, -E r, fun _ => 0⟩ : Field) w) =
        fun r => E r * (4 * (w.north - w.south) / 3) from funext hm, he]
      have hd : HasDerivAt E (Real.exp (-3 / 2 * t) * (-3 / 2 * 1)) t :=
        (Real.hasDerivAt_exp (-3 / 2 * t)).comp t ((hasDerivAt_id t).const_mul (-3 / 2))
      refine (hd.mul_const (4 * (w.north - w.south) / 3)).congr_deriv ?_
      show Real.exp (-3 / 2 * t) * (-3 / 2 * 1) * (4 * (w.north - w.south) / 3) =
        -(2 * Real.exp (-3 / 2 * t) * (w.north - w.south))
      ring
    · have : assemble boundaryTerm (⟨E t, -E t, fun _ => 0⟩ : Field) ⟨E t, -E t, fun _ => 0⟩ =
          4 * E t * E t := by
        simp only [assemble, cap, sb_bdry, sb_energy, Fin.sum_univ_four, dx, dy]
        ring
      rw [this]
      have := hE t
      positivity
    · simp only [cap, rightFlux, leftFlux, dx, dy]
      have := hE t
      intro h
      linarith

end OMA.S_mo_228833

theorem OMA.solution : type_of% @OMA.S_mo_228833.main := OMA.S_mo_228833.sb_main
