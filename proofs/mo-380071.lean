import OMAStatements.S_mo_380071
import Mathlib

namespace W293SD

theorem normsq (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]

noncomputable def phi (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -2 * x 0 - x 0 ^ 2 + x 1 ^ 2 - x 1 ^ 4

noncomputable def psi (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1 ^ 2 / (1 + x 1 ^ 2)

theorem phi_cd : ContDiff ℝ 1 phi := by unfold phi; fun_prop

theorem psi_cd : ContDiff ℝ 1 psi := by
  unfold psi; apply ContDiff.div (by fun_prop) (by fun_prop); intro x; positivity

theorem psi_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ psi x := by unfold psi; positivity

theorem psi_le (x : EuclideanSpace ℝ (Fin 2)) : psi x ≤ x 1 ^ 2 := by
  unfold psi
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 1 ^ 2)]

theorem psi_lt (x : EuclideanSpace ℝ (Fin 2)) : psi x < 1 := by
  unfold psi
  rw [div_lt_one (by positivity)]
  linarith

/-- zeros of a function of the given shape with first coordinate not -1 are frontier points -/
theorem front_of_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ) (G : ℝ → ℝ)
    (hf : ∀ x, f x = -2 * x 0 - x 0 ^ 2 + G (x 1))
    (z : EuclideanSpace ℝ (Fin 2)) (hz : f z = 0) (hz0 : z 0 ≠ -1) :
    z ∈ frontier {x | 0 < f x} := by
  refine ⟨?_, fun h => ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set a := -(2 + 2 * z 0) with ha
    have ha0 : a ≠ 0 := by
      intro h; apply hz0; linarith
    have hapos : 0 < |a| := abs_pos.mpr ha0
    set δ := min (1 / 2) (ε / (2 * |a|)) with hδ
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ ≤ ε / (2 * |a|) := min_le_right _ _
    refine ⟨!₂[z 0 + a * δ, z 1], ?_, ?_⟩
    · show 0 < f _
      rw [hf]
      have h0 := hf z
      rw [hz] at h0
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : 0 < a ^ 2 * δ * (1 - δ) := by
        have : 0 < a ^ 2 := by positivity
        have : 0 < 1 - δ := by linarith
        positivity
      nlinarith
    · rw [dist_eq_norm]
      have hn := normsq (z - !₂[z 0 + a * δ, z 1])
      simp only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hn
      have hlt : (a * δ) ^ 2 < ε ^ 2 := by
        have h1 : |a| * δ ≤ ε / 2 := by
          rw [le_div_iff₀ (by norm_num)]
          have := mul_le_mul_of_nonneg_left hδ2 hapos.le
          rw [mul_div_assoc'] at this
          rw [le_div_iff₀ (by positivity)] at this
          nlinarith
        have h2 : (a * δ) ^ 2 = (|a| * δ) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
        rw [h2]
        have : 0 ≤ |a| * δ := by positivity
        nlinarith
      have : ‖z - !₂[z 0 + a * δ, z 1]‖ ^ 2 < ε ^ 2 := by
        rw [hn]; nlinarith
      nlinarith [norm_nonneg (z - !₂[z 0 + a * δ, z 1])]
  · have : z ∈ {x | 0 < f x} := interior_subset h
    simp only [Set.mem_setOf_eq] at this
    linarith

theorem front_sub (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hc : Continuous f)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ frontier {x | 0 < f x}) : f z = 0 := by
  have hopen : IsOpen {x | 0 < f x} := isOpen_lt continuous_const hc
  have h1 : z ∈ closure {x | 0 < f x} := hz.1
  have h2 : z ∉ {x | 0 < f x} := by
    intro h; exact hz.2 (by rw [hopen.interior_eq]; exact h)
  have hcl : closure {x | 0 < f x} ⊆ {x | 0 ≤ f x} :=
    closure_minimal (Set.setOf_subset_setOf.mpr (fun x hx => le_of_lt hx)) (isClosed_le continuous_const hc)
  have := hcl h1
  simp only [Set.mem_setOf_eq] at this h2
  linarith

theorem not_cl (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hc : Continuous f)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : f z < 0) : z ∉ closure {x | 0 < f x} := by
  have hcl : closure {x | 0 < f x} ⊆ {x | 0 ≤ f x} :=
    closure_minimal (Set.setOf_subset_setOf.mpr (fun x hx => le_of_lt hx)) (isClosed_le continuous_const hc)
  intro h
  have := hcl h
  simp only [Set.mem_setOf_eq] at this
  linarith

theorem phi_zero_front (z : EuclideanSpace ℝ (Fin 2)) (hz : phi z = 0) :
    z ∈ frontier {x | 0 < phi x} := by
  by_cases hz0 : z 0 = -1
  · refine ⟨?_, fun h => ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      have hu : 1 + z 1 ^ 2 - (z 1 ^ 2) ^ 2 = 0 := by
        unfold phi at hz; rw [hz0] at hz; nlinarith
      have hu1 : 1 < z 1 ^ 2 := by nlinarith [sq_nonneg (z 1)]
      have hv : 0 < |z 1| := by
        apply abs_pos.mpr; intro h; rw [h] at hu1; norm_num at hu1
      set δ := min (1 / 2) (ε / (2 * |z 1|)) with hδ
      have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ2 : δ ≤ ε / (2 * |z 1|) := min_le_right _ _
      refine ⟨!₂[z 0, z 1 * (1 - δ)], ?_, ?_⟩
      · show 0 < phi _
        unfold phi
        simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hz0]
        set u := z 1 ^ 2
        have hu' : (z 1 * (1 - δ)) ^ 2 = u * (1 - δ) ^ 2 := by rw [mul_pow]
        have e4 : (z 1 * (1 - δ)) ^ 4 = ((z 1 * (1 - δ)) ^ 2) ^ 2 := by ring
        rw [e4, hu']
        set u' := u * (1 - δ) ^ 2
        have h1 : u' < u := by
          have : (1 - δ) ^ 2 < 1 := by nlinarith
          have : 0 < u := by linarith
          nlinarith
        have h2 : 1 / 4 ≤ u' := by
          have : 1 / 4 ≤ (1 - δ) ^ 2 := by nlinarith
          nlinarith
        have : 0 < (u - u') * (u + u' - 1) := by
          apply mul_pos <;> linarith
        nlinarith
      · rw [dist_eq_norm]
        have hn := normsq (z - !₂[z 0, z 1 * (1 - δ)])
        simp only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hn
        have h1 : |z 1| * δ ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_left hδ2 hv.le
          rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
          rw [le_div_iff₀ (by norm_num)]
          nlinarith
        have h2 : (z 1 - z 1 * (1 - δ)) ^ 2 = (|z 1| * δ) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
        have : ‖z - !₂[z 0, z 1 * (1 - δ)]‖ ^ 2 < ε ^ 2 := by
          rw [hn, h2]
          have : 0 ≤ |z 1| * δ := by positivity
          nlinarith
        nlinarith [norm_nonneg (z - !₂[z 0, z 1 * (1 - δ)])]
    · have : z ∈ {x | 0 < phi x} := interior_subset h
      simp only [Set.mem_setOf_eq] at this
      linarith
  · exact front_of_zero phi (fun v => v ^ 2 - v ^ 4) (fun x => by unfold phi; ring) z hz hz0

/-- directional derivative trick -/
theorem dir_ne (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x e : EuclideanSpace ℝ (Fin 2))
    (hd : DifferentiableAt ℝ f x) (g : ℝ → ℝ) (c : ℝ)
    (hg : ∀ t, f (x + t • e) = g t) (hgd : HasDerivAt g c 0) (hc : c ≠ 0) :
    fderiv ℝ f x ≠ 0 := by
  intro h0
  have hf : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := h0 ▸ hd.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • e) ((1 : ℝ) • e) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hx : x + (0 : ℝ) • e = x := by simp
  rw [← hx] at hf
  have hcomp := hf.comp_hasDerivAt (0 : ℝ) hl
  have heq : (f ∘ fun t : ℝ => x + t • e) = g := funext hg
  rw [heq] at hcomp
  have := hgd.unique hcomp
  simp at this
  exact hc this

theorem phi_grad (z : EuclideanSpace ℝ (Fin 2)) (hz : phi z = 0) : fderiv ℝ phi z ≠ 0 := by
  have hd : DifferentiableAt ℝ phi z := (phi_cd.differentiable one_ne_zero) z
  by_cases hz0 : z 0 = -1
  · have hu : 1 + z 1 ^ 2 - (z 1 ^ 2) ^ 2 = 0 := by
      unfold phi at hz; rw [hz0] at hz; nlinarith
    have hu1 : 1 < z 1 ^ 2 := by nlinarith [sq_nonneg (z 1)]
    apply dir_ne phi z !₂[0, 1] hd
      (fun t => -2 * z 0 - z 0 ^ 2 + (z 1 + t) ^ 2 - (z 1 + t) ^ 4)
      (2 * z 1 - 4 * z 1 ^ 3)
    · intro t
      unfold phi
      simp [PiLp.add_apply, PiLp.smul_apply]
    · have h1 : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      have h2 := (h1.pow 2)
      have h3 := (h1.pow 4)
      have := ((h2.const_add (-2 * z 0 - z 0 ^ 2)).sub h3)
      exact this.congr_deriv (by norm_num)
    · intro h
      have h' : z 1 * (1 - 2 * z 1 ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h'' | h''
      · rw [h''] at hu1; norm_num at hu1
      · nlinarith
  · apply dir_ne phi z !₂[1, 0] hd
      (fun t => -2 * (z 0 + t) - (z 0 + t) ^ 2 + z 1 ^ 2 - z 1 ^ 4) (-2 - 2 * z 0)
    · intro t
      unfold phi
      simp [PiLp.add_apply, PiLp.smul_apply]
    · have h1 : HasDerivAt (fun t : ℝ => z 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      have h2 := (h1.pow 2)
      have := (((h1.const_mul (-2)).sub h2).add_const (z 1 ^ 2 - z 1 ^ 4))
      have e : (fun t : ℝ => -2 * (z 0 + t) - (z 0 + t) ^ 2 + z 1 ^ 2 - z 1 ^ 4) =
          (fun t : ℝ => (-2 * (z 0 + t) - (z 0 + t) ^ 2) + (z 1 ^ 2 - z 1 ^ 4)) := by
        funext t; ring
      rw [e]
      exact this.congr_deriv (by norm_num)
    · intro h; apply hz0; linarith

theorem x0_dist (y : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (hy : phi y + θ * psi y = 0) :
    ‖!₂[(1 : ℝ), 0] - y‖ ^ 2 = 1 + 2 * y 0 ^ 2 + y 1 ^ 4 - θ * psi y := by
  rw [normsq]
  simp only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold phi at hy
  linear_combination hy

theorem key (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 10) (y : EuclideanSpace ℝ (Fin 2))
    (hy0 : phi y + θ * psi y = 0)
    (hy1 : OMA.S_mo_380071.signedDist (fun z => phi z + θ * psi z) !₂[(1 : ℝ), 0] =
      ‖!₂[(1 : ℝ), 0] - y‖) :
    1 + 2 * y 0 ^ 2 + y 1 ^ 4 - θ * psi y ≤
      1 + θ ^ 2 * (1 + θ) ^ 2 / 18 + θ ^ 2 / 9 - θ ^ 2 / 3 + θ ^ 3 / 9 := by
  set f := fun z => phi z + θ * psi z with hfdef
  have hc : Continuous f := (phi_cd.continuous).add (continuous_const.mul psi_cd.continuous)
  have hshape : ∀ x : EuclideanSpace ℝ (Fin 2), f x = -2 * x 0 - x 0 ^ 2 +
      (fun v => v ^ 2 - v ^ 4 + θ * (v ^ 2 / (1 + v ^ 2))) (x 1) := by
    intro x; simp only [hfdef, phi, psi]; ring
  have hfx0 : f !₂[(1 : ℝ), 0] = -3 := by
    simp [hfdef, phi, psi]; norm_num
  have hnotin : !₂[(1 : ℝ), 0] ∉ OMA.S_mo_380071.omega f := by
    show ¬ (0 < f _); rw [hfx0]; norm_num
  have hnotfr : !₂[(1 : ℝ), 0] ∉ frontier (OMA.S_mo_380071.omega f) := by
    intro h
    have := front_sub f hc _ h
    rw [hfx0] at this; norm_num at this
  have hsd : OMA.S_mo_380071.signedDist f !₂[(1 : ℝ), 0] =
      Metric.infDist !₂[(1 : ℝ), 0] (frontier (OMA.S_mo_380071.omega f)) := by
    unfold OMA.S_mo_380071.signedDist
    rw [if_neg hnotin, if_neg hnotfr]
  -- the competitor point
  set s := θ / 3 with hs
  set w := θ * (s / (1 + s)) with hw
  set g := s - s ^ 2 + w with hg
  have hs0 : 0 ≤ s := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hwid : w * (1 + s) = θ * s := by
    rw [hw]; field_simp
  have hwle : w ≤ θ * s := by nlinarith [mul_nonneg hw0 hs0]
  have hwge : θ * s - θ * s * s ≤ w := by nlinarith [mul_nonneg hθ0 hs0]
  have hg0 : 0 ≤ g := by rw [hg]; nlinarith
  set r := Real.sqrt (1 + g) with hr
  have hr2 : r ^ 2 = 1 + g := Real.sq_sqrt (by linarith)
  have hr1 : 1 ≤ r := by
    have : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith
  set z : EuclideanSpace ℝ (Fin 2) := !₂[r - 1, Real.sqrt s] with hz
  have hz0 : z 0 = r - 1 := by simp [hz]
  have hz1 : z 1 = Real.sqrt s := by simp [hz]
  have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hfz : f z = 0 := by
    rw [hshape, hz0, hz1]
    simp only
    have e4 : Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 := by ring
    rw [e4, hss]
    rw [show θ * (s / (1 + s)) = w from rfl]
    nlinarith
  have hzfr : z ∈ frontier (OMA.S_mo_380071.omega f) :=
    front_of_zero f (fun v => v ^ 2 - v ^ 4 + θ * (v ^ 2 / (1 + v ^ 2))) hshape z hfz (by rw [hz0]; linarith)
  have hle : ‖!₂[(1 : ℝ), 0] - y‖ ≤ ‖!₂[(1 : ℝ), 0] - z‖ := by
    rw [← hy1, hsd, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hzfr
  have hle2 : ‖!₂[(1 : ℝ), 0] - y‖ ^ 2 ≤ ‖!₂[(1 : ℝ), 0] - z‖ ^ 2 := by
    have := norm_nonneg (!₂[(1 : ℝ), 0] - y)
    nlinarith
  rw [x0_dist y θ hy0] at hle2
  have hzn : ‖!₂[(1 : ℝ), 0] - z‖ ^ 2 = (r - 2) ^ 2 + s := by
    rw [normsq]
    simp only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hz0, hz1]
    linear_combination hss
  rw [hzn] at hle2
  have hx1g : (r - 1) ^ 2 + 2 * (r - 1) = g := by linear_combination hr2
  have hx10 : 0 ≤ r - 1 := by linarith
  have hx1le : r - 1 ≤ g / 2 := by nlinarith [sq_nonneg (r - 1)]
  have hgle : g ≤ s + θ * s := by rw [hg]; linarith [sq_nonneg s]
  have hDz : (r - 2) ^ 2 + s = 1 + 2 * (r - 1) ^ 2 + s ^ 2 - w := by
    linear_combination (-1 : ℝ) * hr2 - hg
  have hx1sq : 2 * (r - 1) ^ 2 ≤ (s + θ * s) ^ 2 / 2 := by
    have h1 : (r - 1) ^ 2 ≤ (g / 2) ^ 2 := pow_le_pow_left₀ hx10 hx1le 2
    have h2 : (g / 2) ^ 2 ≤ ((s + θ * s) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : ((s + θ * s) / 2) ^ 2 = (s + θ * s) ^ 2 / 4 := by ring
    linarith
  have : (r - 2) ^ 2 + s ≤ 1 + (s + θ * s) ^ 2 / 2 + s ^ 2 - (θ * s - θ * s * s) := by
    rw [hDz]; linarith
  have hfin : 1 + (s + θ * s) ^ 2 / 2 + s ^ 2 - (θ * s - θ * s * s) =
      1 + θ ^ 2 * (1 + θ) ^ 2 / 18 + θ ^ 2 / 9 - θ ^ 2 / 3 + θ ^ 3 / 9 := by
    rw [hs]; ring
  linarith

end W293SD

open W293SD in
theorem OMA.solution : type_of% @OMA.S_mo_380071.main := by
  intro h
  have hfr0 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      frontier (OMA.S_mo_380071.omega phi) :=
    phi_zero_front _ (by simp [phi])
  have hlow : ∀ y ∈ frontier (OMA.S_mo_380071.omega phi),
      1 + 2 * y 0 ^ 2 + y 1 ^ 4 = ‖!₂[(1 : ℝ), 0] - y‖ ^ 2 := by
    intro y hy
    have h0 := front_sub phi phi_cd.continuous y hy
    have := x0_dist y 0 (by simpa using h0)
    rw [this]; ring
  have hinf : Metric.infDist !₂[(1 : ℝ), 0] (frontier (OMA.S_mo_380071.omega phi)) = 1 := by
    apply le_antisymm
    · have := Metric.infDist_le_dist_of_mem (x := !₂[(1 : ℝ), 0]) hfr0
      rw [dist_eq_norm] at this
      have hn := normsq (!₂[(1 : ℝ), 0] - !₂[(0 : ℝ), 0])
      simp at hn
      have : ‖!₂[(1 : ℝ), 0] - !₂[(0 : ℝ), 0]‖ = 1 :=
        hn.resolve_right (by have := norm_nonneg (!₂[(1 : ℝ), 0] - !₂[(0 : ℝ), 0]); linarith)
      linarith
    · rw [Metric.le_infDist ⟨_, hfr0⟩]
      intro y hy
      rw [dist_eq_norm]
      have := hlow y hy
      have h0 := norm_nonneg (!₂[(1 : ℝ), 0] - y)
      nlinarith [sq_nonneg (y 0), pow_two_nonneg (y 1 ^ 2)]
  obtain ⟨θ₀, hθ₀, y, hy, -, hdiff⟩ := h 2 two_pos phi psi !₂[1, 0] phi_cd
    (by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨4, fun x hx => ?_⟩
      have hx' : 0 < phi x := hx
      unfold phi at hx'
      have hn := normsq x
      have h1 : x 0 ^ 2 < 9 := by nlinarith [sq_nonneg (x 1 ^ 2 - 1 / 2), sq_nonneg (x 0 + 1)]
      have h2 : x 1 ^ 2 < 4 := by nlinarith [sq_nonneg (x 1 ^ 2 - 1 / 2), sq_nonneg (x 0 + 1)]
      nlinarith [norm_nonneg x])
    ⟨_, hfr0⟩
    (by
      ext z
      constructor
      · intro hz; exact phi_zero_front z hz
      · intro hz; exact front_sub phi phi_cd.continuous z hz)
    (fun x hx => phi_grad x (front_sub phi phi_cd.continuous x hx))
    (not_cl phi phi_cd.continuous _ (by simp [phi]; norm_num))
    (by
      refine ⟨!₂[0, 0], ⟨hfr0, ?_⟩, ?_⟩
      · rw [hinf]
        have hn := normsq (!₂[(1 : ℝ), 0] - !₂[(0 : ℝ), 0])
        simp at hn
        exact hn.resolve_right
          (by have := norm_nonneg (!₂[(1 : ℝ), 0] - !₂[(0 : ℝ), 0]); linarith)
      · rintro y ⟨hy, hyd⟩
        rw [hinf] at hyd
        have := hlow y hy
        rw [hyd] at this
        have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), pow_two_nonneg (y 1 ^ 2)]
        have h1 : y 1 = 0 := by
          have : y 1 ^ 4 = 0 := by nlinarith [sq_nonneg (y 0), pow_two_nonneg (y 1 ^ 2)]
          exact pow_eq_zero_iff (by norm_num) |>.mp this
        ext i; fin_cases i
        · simp [h0]
        · simp [h1])
    psi_cd ⟨2, fun x => by
      rw [abs_lt]; constructor <;> linarith [psi_nonneg x, psi_lt x]⟩
  -- y 0 has second coordinate zero
  have hy00 : y 0 1 = 0 := by
    obtain ⟨h1, h2⟩ := hy 0 ⟨le_refl 0, hθ₀⟩
    have := key 0 (le_refl 0) (by norm_num) (y 0) h1 h2
    have : y 0 1 ^ 4 = 0 := by nlinarith [sq_nonneg (y 0 0), pow_two_nonneg (y 0 1 ^ 2)]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hbig : ∀ θ, 0 < θ → θ < θ₀ → θ ≤ 1 / 10 → θ / 10 < y θ 1 ^ 2 := by
    intro θ hθ hθ₀' hθ1
    obtain ⟨h1, h2⟩ := hy θ ⟨hθ.le, hθ₀'⟩
    have hk := key θ hθ.le hθ1 (y θ) h1 h2
    have hp := psi_le (y θ)
    by_contra hc
    push_neg at hc
    have : θ * psi (y θ) ≤ θ * (θ / 10) := by
      apply mul_le_mul_of_nonneg_left (hp.trans hc) hθ.le
    nlinarith [sq_nonneg (y θ 0), pow_two_nonneg (y θ 1 ^ 2), mul_pos hθ hθ,
      mul_pos (mul_pos hθ hθ) hθ]
  have hd0 := hdiff 0 ⟨le_refl 0, hθ₀⟩
  obtain ⟨C, hC⟩ := hd0.isBigO_sub.bound
  obtain ⟨ε, hε, hεP⟩ := Metric.mem_nhdsWithin_iff.mp hC
  set θ := min (min (ε / 2) (θ₀ / 2)) (min (1 / 20) (1 / (20 * (C ^ 2 + 1)))) with hθdef
  have hθpos : 0 < θ := by
    apply lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) (by positivity))
  have hθa : θ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hθb : θ ≤ θ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hθc : θ ≤ 1 / 20 := (min_le_right _ _).trans (min_le_left _ _)
  have hθd : θ ≤ 1 / (20 * (C ^ 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hmem : θ ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ico 0 θ₀ := by
    refine ⟨?_, hθpos.le, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθpos]; linarith
  have hb := hεP hmem
  simp only [Set.mem_setOf_eq, sub_zero, Real.norm_eq_abs, abs_of_pos hθpos] at hb
  have hcoord : |y θ 1 - y 0 1| ≤ ‖y θ - y 0‖ := by
    have hn := normsq (y θ - y 0)
    simp only [PiLp.sub_apply] at hn
    have : (y θ 1 - y 0 1) ^ 2 ≤ ‖y θ - y 0‖ ^ 2 := by rw [hn]; nlinarith [sq_nonneg (y θ 0 - y 0 0)]
    exact abs_le_of_sq_le_sq' this (norm_nonneg _) |>.2 |> fun h => by
      rw [abs_le]; exact ⟨(abs_le_of_sq_le_sq' this (norm_nonneg _)).1, h⟩
  rw [hy00, sub_zero] at hcoord
  have hab : |y θ 1| ≤ C * θ := hcoord.trans hb
  have hsq : y θ 1 ^ 2 ≤ (C * θ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hbg := hbig θ hθpos (by linarith) (by linarith)
  have h20 : θ * (20 * (C ^ 2 + 1)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hθd; linarith
  nlinarith [sq_nonneg C, mul_pos hθpos hθpos]
