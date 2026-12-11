import OMAStatements.S_mo_231062
import Mathlib

namespace LabS
open OMA.S_mo_231062

/-- the point with coordinates a and b -/
noncomputable def pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]

/-- the lens: two closed discs of radius 2 centred at (0, 1) and (0, -1) -/
noncomputable def K : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (pt 0 1) 2 ∩ Metric.closedBall (pt 0 (-1)) 2

/-- the lower arc of the upper circle, for u in [-pi/3, pi/3] -/
noncomputable def arc (u : ℝ) : EuclideanSpace ℝ (Fin 2) := pt (2 * Real.sin u) (1 - 2 * Real.cos u)

/-- the affine angle parameter -/
noncomputable def par (x : ℝ) : ℝ := -(Real.pi / 3) + 4 * Real.pi / 3 * x

/-- one loop around the lens on [0, 1] -/
noncomputable def loop (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if x ≤ 1 / 2 then arc (par x) else -arc (par (x - 1 / 2))

/-- the periodic parametrization, period 1 -/
noncomputable def gam (t : ℝ) : EuclideanSpace ℝ (Fin 2) := loop (Int.fract t)
end LabS

namespace LabC
open OMA.S_mo_231062

theorem pt0 :
    ∀ a b : ℝ, (LabS.pt a b) 0 = a := by
  intro a b
  simp [LabS.pt]

theorem pt1 :
    ∀ a b : ℝ, (LabS.pt a b) 1 = b := by
  intro a b
  simp [LabS.pt]

theorem dist_pt :
    ∀ a b c d : ℝ, dist (LabS.pt a b) (LabS.pt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  intro a b c d
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt0, pt0, pt1, pt1, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem inner_pt :
    ∀ a b c d : ℝ, @inner ℝ _ _ (LabS.pt a b) (LabS.pt c d) = a * c + b * d := by
  intro a b c d
  rw [PiLp.inner_apply, Fin.sum_univ_two, pt0, pt0, pt1, pt1]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem neg_pt :
    ∀ a b : ℝ, -LabS.pt a b = LabS.pt (-a) (-b) := by
  intro a b
  ext i
  fin_cases i <;> simp [LabS.pt]

theorem eta :
    ∀ p : EuclideanSpace ℝ (Fin 2), p = LabS.pt (p 0) (p 1) := by
  intro p
  ext i
  fin_cases i <;> simp [LabS.pt]

theorem pt_inj :
    ∀ a b c d : ℝ, LabS.pt a b = LabS.pt c d ↔ a = c ∧ b = d := by
  intro a b c d
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
      simpa only [pt0] using this
    · have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
      simpa only [pt1] using this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem norm_pt :
    ∀ a b : ℝ, ‖LabS.pt a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  intro a b
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, pt0, pt1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
end LabC

namespace LabR
open OMA.S_mo_231062

/-- distance from a point to a centre on the vertical axis, in coordinates -/
theorem dist_c (p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    dist p (LabS.pt 0 c) = Real.sqrt (p 0 ^ 2 + (p 1 - c) ^ 2) := by
  have h1 : dist p (LabS.pt 0 c) = dist (LabS.pt (p 0) (p 1)) (LabS.pt 0 c) :=
    congrArg (fun q => dist q (LabS.pt 0 c)) (LabC.eta p)
  rw [h1, LabC.dist_pt, sub_zero]

theorem dle (p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    dist p (LabS.pt 0 c) ≤ 2 ↔ p 0 ^ 2 + (p 1 - c) ^ 2 ≤ 4 := by
  rw [dist_c, Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem dlt (p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    dist p (LabS.pt 0 c) < 2 ↔ p 0 ^ 2 + (p 1 - c) ^ 2 < 4 := by
  rw [dist_c, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem mem :
    ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ LabS.K ↔ (p 0 ^ 2 + (p 1 - 1) ^ 2 ≤ 4 ∧ p 0 ^ 2 + (p 1 + 1) ^ 2 ≤ 4) := by
  intro p
  unfold LabS.K
  rw [Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall, dle, dle, sub_neg_eq_add]

theorem cpt :
    IsCompact LabS.K := by
  unfold LabS.K
  exact (isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall

theorem cvx :
    Convex ℝ LabS.K := by
  unfold LabS.K
  exact (convex_closedBall _ _).inter (convex_closedBall _ _)

theorem int_eq :
    interior LabS.K = Metric.ball (LabS.pt 0 1) 2 ∩ Metric.ball (LabS.pt 0 (-1)) 2 := by
  unfold LabS.K
  rw [interior_inter, interior_closedBall _ (by norm_num), interior_closedBall _ (by norm_num)]

theorem mem_int (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ interior LabS.K ↔ (p 0 ^ 2 + (p 1 - 1) ^ 2 < 4 ∧ p 0 ^ 2 + (p 1 + 1) ^ 2 < 4) := by
  rw [int_eq, Set.mem_inter_iff, Metric.mem_ball, Metric.mem_ball, dlt, dlt, sub_neg_eq_add]

theorem intne :
    (interior LabS.K).Nonempty := by
  refine ⟨LabS.pt 0 0, ?_⟩
  rw [mem_int, LabC.pt0, LabC.pt1]
  norm_num

theorem fr :
    ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ frontier LabS.K ↔ (p 0 ^ 2 + (p 1 - 1) ^ 2 ≤ 4 ∧ p 0 ^ 2 + (p 1 + 1) ^ 2 ≤ 4 ∧
      (p 0 ^ 2 + (p 1 - 1) ^ 2 = 4 ∨ p 0 ^ 2 + (p 1 + 1) ^ 2 = 4)) := by
  intro p
  have hcl : IsClosed LabS.K := cpt.isClosed
  rw [hcl.frontier_eq, Set.mem_sdiff, mem, mem_int]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    by_contra h
    rw [not_or] at h
    exact h3 ⟨lt_of_le_of_ne h1 h.1, lt_of_le_of_ne h2 h.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro ⟨h4, h5⟩
    rcases h3 with h3 | h3
    · exact absurd h3 (ne_of_lt h4)
    · exact absurd h3 (ne_of_lt h5)
end LabR

namespace LabU
open OMA.S_mo_231062

theorem chord_mono :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi → Real.sqrt (8 - 8 * Real.cos a) ≤ Real.sqrt (8 - 8 * Real.cos b) := by
  intro a b ha hab hb
  have h : Real.cos b ≤ Real.cos a := Real.cos_le_cos_of_nonneg_of_le_pi ha hb hab
  exact Real.sqrt_le_sqrt (by linarith)

theorem same :
    ∀ u v : ℝ, dist (LabS.arc u) (LabS.arc v) = Real.sqrt (8 - 8 * Real.cos (u - v)) := by
  intro u v
  unfold LabS.arc
  rw [LabC.dist_pt, Real.cos_sub]
  congr 1
  linear_combination 4 * Real.sin_sq_add_cos_sq u + 4 * Real.sin_sq_add_cos_sq v

theorem cross :
    ∀ u v : ℝ, dist (LabS.arc u) (-LabS.arc v) = Real.sqrt (12 + 8 * Real.cos (u - v) - 8 * Real.cos u - 8 * Real.cos v) := by
  intro u v
  unfold LabS.arc
  rw [LabC.neg_pt, LabC.dist_pt, Real.cos_sub]
  congr 1
  linear_combination 4 * Real.sin_sq_add_cos_sq u + 4 * Real.sin_sq_add_cos_sq v

theorem cross_fact (u v : ℝ) :
    8 * Real.cos (u - v) - 8 * Real.cos v = -16 * Real.sin (u / 2) * Real.sin (u / 2 - v) := by
  have e1 : Real.cos (u - v)
      = Real.cos (u / 2) * Real.cos (u / 2 - v) - Real.sin (u / 2) * Real.sin (u / 2 - v) := by
    rw [← Real.cos_add]
    congr 1
    ring
  have e2 : Real.cos v
      = Real.cos (u / 2) * Real.cos (u / 2 - v) + Real.sin (u / 2) * Real.sin (u / 2 - v) := by
    rw [← Real.cos_sub]
    congr 1
    ring
  linear_combination 8 * e1 - 8 * e2

theorem cross_mono :
    ∀ u v w : ℝ, -(Real.pi / 3) ≤ u → u ≤ Real.pi / 3 → -(Real.pi / 3) ≤ v → v ≤ w → w ≤ Real.pi / 3 →
      (0 ≤ u → 8 * Real.cos (u - v) - 8 * Real.cos v ≤ 8 * Real.cos (u - w) - 8 * Real.cos w) ∧
      (u ≤ 0 → 8 * Real.cos (u - w) - 8 * Real.cos w ≤ 8 * Real.cos (u - v) - 8 * Real.cos v) := by
  intro u v w hu1 hu2 hv hvw hw
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS : Real.sin (u / 2 - w) ≤ Real.sin (u / 2 - v) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [cross_fact u v, cross_fact u w]
  constructor
  · intro h0
    have hs : 0 ≤ Real.sin (u / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith [mul_nonneg hs (sub_nonneg.2 hS)]
  · intro h0
    have hs : Real.sin (u / 2) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    nlinarith [mul_nonneg (neg_nonneg.2 hs) (sub_nonneg.2 hS)]
end LabU

namespace LabP
open OMA.S_mo_231062

theorem par_zero : LabS.par 0 = -(Real.pi / 3) := by
  unfold LabS.par
  ring

theorem par_half : LabS.par (1 / 2) = Real.pi / 3 := by
  unfold LabS.par
  ring

/-- the tip identity -/
theorem tip : LabS.arc (Real.pi / 3) = -LabS.arc (-(Real.pi / 3)) := by
  unfold LabS.arc
  rw [LabC.neg_pt, Real.sin_neg, Real.cos_neg, LabC.pt_inj]
  constructor
  · ring
  · rw [Real.cos_pi_div_three]
    ring

theorem per :
    Function.Periodic LabS.gam 1 := by
  intro t
  unfold LabS.gam
  rw [Int.fract_add_one]

theorem p1 :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → LabS.gam y = LabS.arc (LabS.par y) := by
  intro y h0 h1
  have hf : Int.fract y = y := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
  unfold LabS.gam LabS.loop
  rw [hf, if_pos h1]

theorem p2 :
    ∀ y : ℝ, 1 / 2 ≤ y → y ≤ 1 → LabS.gam y = -LabS.arc (LabS.par (y - 1 / 2)) := by
  intro y h0 h1
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    have g1 : LabS.gam 1 = LabS.gam 0 := by
      have h := per 0
      rw [zero_add] at h
      exact h
    have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [g1, p1 0 le_rfl (by norm_num), e, par_zero, par_half, tip, neg_neg]
  · rcases eq_or_lt_of_le h0 with h' | h'
    · subst h'
      have e : (1 : ℝ) / 2 - 1 / 2 = 0 := by norm_num
      rw [p1 (1 / 2) (by norm_num) le_rfl, e, par_zero, par_half]
      exact tip
    · have hf : Int.fract y = y := Int.fract_eq_self.mpr ⟨by linarith, h⟩
      unfold LabS.gam LabS.loop
      rw [hf, if_neg (not_le.mpr h')]

theorem p3 :
    ∀ y : ℝ, 1 ≤ y → y ≤ 3 / 2 → LabS.gam y = LabS.arc (LabS.par (y - 1)) := by
  intro y h0 h1
  have h := per (y - 1)
  rw [sub_add_cancel] at h
  rw [h]
  exact p1 (y - 1) (by linarith) (by linarith)

theorem anti_aux : ∀ y : ℝ, 0 ≤ y → y < 1 → LabS.gam (y + 1 / 2) = -LabS.gam y := by
  intro y h0 h1
  rcases le_or_gt y (1 / 2) with h | h
  · rw [p1 y h0 h, p2 (y + 1 / 2) (by linarith) (by linarith), add_sub_cancel_right]
  · have e : y + 1 / 2 - 1 = y - 1 / 2 := by ring
    rw [p2 y h.le h1.le, p3 (y + 1 / 2) (by linarith) (by linarith), neg_neg, e]

theorem anti :
    ∀ t : ℝ, LabS.gam (t + 1 / 2) = -LabS.gam t := by
  intro t
  have h1 : LabS.gam (Int.fract t) = LabS.gam t := by
    unfold LabS.gam
    rw [Int.fract_fract]
  have h2 : LabS.gam (Int.fract t + 1 / 2) = LabS.gam (t + 1 / 2) := by
    have e : Int.fract t + 1 / 2 = t + 1 / 2 - ((⌊t⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor t]
      ring
    unfold LabS.gam
    rw [e, Int.fract_sub_intCast]
  rw [← h1, ← h2]
  exact anti_aux (Int.fract t) (Int.fract_nonneg t) (Int.fract_lt_one t)

theorem pt_decomp (a b : ℝ) : LabS.pt a b = a • LabS.pt 1 0 + b • LabS.pt 0 1 := by
  refine ((LabC.eta _).trans ?_).symm
  rw [LabC.pt_inj]
  constructor
  · simp only [PiLp.add_apply, PiLp.smul_apply, LabC.pt0, smul_eq_mul, mul_one, mul_zero, add_zero]
  · simp only [PiLp.add_apply, PiLp.smul_apply, LabC.pt1, smul_eq_mul, mul_one, mul_zero, zero_add]

theorem cont_arc : Continuous LabS.arc := by
  have h : LabS.arc = fun u : ℝ =>
      (2 * Real.sin u) • LabS.pt 1 0 + (1 - 2 * Real.cos u) • LabS.pt 0 1 := by
    funext u
    unfold LabS.arc
    exact pt_decomp _ _
  rw [h]
  exact ((continuous_const.mul Real.continuous_sin).smul continuous_const).add
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).smul continuous_const)

theorem cont_par : Continuous LabS.par := by
  show Continuous (fun x : ℝ => -(Real.pi / 3) + 4 * Real.pi / 3 * x)
  exact continuous_const.add (continuous_const.mul continuous_id)

theorem cont_loop : Continuous LabS.loop := by
  have h1 : Continuous (fun x : ℝ => LabS.arc (LabS.par x)) := cont_arc.comp cont_par
  have h2 : Continuous (fun x : ℝ => -LabS.arc (LabS.par (x - 1 / 2))) :=
    (cont_arc.comp (cont_par.comp (continuous_id.sub continuous_const))).neg
  show Continuous (fun x : ℝ =>
    if x ≤ 1 / 2 then LabS.arc (LabS.par x) else -LabS.arc (LabS.par (x - 1 / 2)))
  refine Continuous.if_le h1 h2 continuous_id continuous_const ?_
  intro x hx
  have hx' : x = 1 / 2 := hx
  subst hx'
  show LabS.arc (LabS.par (1 / 2)) = -LabS.arc (LabS.par (1 / 2 - 1 / 2))
  have e : (1 : ℝ) / 2 - 1 / 2 = 0 := by norm_num
  rw [e, par_zero, par_half]
  exact tip

theorem loop_zero_one : LabS.loop 0 = LabS.loop 1 := by
  unfold LabS.loop
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
    e, par_zero, par_half, tip, neg_neg]

theorem cont :
    Continuous LabS.gam := by
  have h : Continuous (LabS.loop ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (cont_loop.continuousOn (s := Set.Icc (0 : ℝ) 1)) loop_zero_one
  exact h

theorem par_lo : ∀ x : ℝ, 0 ≤ x → -(Real.pi / 3) ≤ LabS.par x := by
  intro x hx
  unfold LabS.par
  have h : 0 ≤ 4 * Real.pi / 3 * x := mul_nonneg (by positivity) hx
  linarith

theorem par_hi : ∀ x : ℝ, x ≤ 1 / 2 → LabS.par x ≤ Real.pi / 3 := by
  intro x hx
  unfold LabS.par
  have h : 4 * Real.pi / 3 * x ≤ 4 * Real.pi / 3 * (1 / 2) :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  linarith

theorem par_lo_lt : ∀ x : ℝ, 0 < x → -(Real.pi / 3) < LabS.par x := by
  intro x hx
  unfold LabS.par
  have h : 0 < 4 * Real.pi / 3 * x := mul_pos (by positivity) hx
  linarith

theorem par_hi_lt : ∀ x : ℝ, x < 1 / 2 → LabS.par x < Real.pi / 3 := by
  intro x hx
  unfold LabS.par
  have h : 4 * Real.pi / 3 * x < 4 * Real.pi / 3 * (1 / 2) :=
    mul_lt_mul_of_pos_left hx (by positivity)
  linarith

theorem par_inj : ∀ x y : ℝ, LabS.par x = LabS.par y → x = y := by
  intro x y h
  unfold LabS.par at h
  have hp : (4 * Real.pi / 3) ≠ 0 := by positivity
  have h2 : 4 * Real.pi / 3 * x = 4 * Real.pi / 3 * y := by linarith
  exact mul_left_cancel₀ hp h2

theorem cos_ge : ∀ u : ℝ, -(Real.pi / 3) ≤ u → u ≤ Real.pi / 3 → 1 / 2 ≤ Real.cos u := by
  intro u h1 h2
  rcases le_total 0 u with h | h
  · have k := Real.cos_le_cos_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]) h2
    rw [Real.cos_pi_div_three] at k
    exact k
  · have k := Real.cos_le_cos_of_nonneg_of_le_pi (x := -u) (y := Real.pi / 3)
      (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.cos_pi_div_three, Real.cos_neg] at k
    exact k

theorem cos_gt : ∀ u : ℝ, -(Real.pi / 3) < u → u < Real.pi / 3 → 1 / 2 < Real.cos u := by
  intro u h1 h2
  rcases le_total 0 u with h | h
  · have k := Real.cos_lt_cos_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]) h2
    rw [Real.cos_pi_div_three] at k
    exact k
  · have k := Real.cos_lt_cos_of_nonneg_of_le_pi (x := -u) (y := Real.pi / 3)
      (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.cos_pi_div_three, Real.cos_neg] at k
    exact k

theorem arc_inj : ∀ u v : ℝ, -(Real.pi / 3) ≤ u → u ≤ Real.pi / 3 → -(Real.pi / 3) ≤ v →
    v ≤ Real.pi / 3 → LabS.arc u = LabS.arc v → u = v := by
  intro u v hu1 hu2 hv1 hv2 h
  unfold LabS.arc at h
  rw [LabC.pt_inj] at h
  have hs : Real.sin u = Real.sin v := by linarith [h.1]
  exact Real.injOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hs

theorem arc_ne_neg : ∀ u v : ℝ, -(Real.pi / 3) ≤ u → u ≤ Real.pi / 3 → -(Real.pi / 3) < v →
    v < Real.pi / 3 → LabS.arc u ≠ -LabS.arc v := by
  intro u v hu1 hu2 hv1 hv2 h
  unfold LabS.arc at h
  rw [LabC.neg_pt, LabC.pt_inj] at h
  have c1 := cos_ge u hu1 hu2
  have c2 := cos_gt v hv1 hv2
  linarith [h.2]

theorem inj :
    Set.InjOn LabS.gam (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x < 1 := hx.2
  have hy0 : 0 ≤ y := hy.1
  have hy1 : y < 1 := hy.2
  rcases le_or_gt x (1 / 2) with h1 | h1 <;> rcases le_or_gt y (1 / 2) with h2 | h2
  · rw [p1 x hx0 h1, p1 y hy0 h2] at hxy
    exact par_inj x y (arc_inj _ _ (par_lo x hx0) (par_hi x h1) (par_lo y hy0) (par_hi y h2) hxy)
  · exfalso
    rw [p1 x hx0 h1, p2 y h2.le hy1.le] at hxy
    exact arc_ne_neg _ _ (par_lo x hx0) (par_hi x h1) (par_lo_lt _ (by linarith))
      (par_hi_lt _ (by linarith)) hxy
  · exfalso
    rw [p2 x h1.le hx1.le, p1 y hy0 h2] at hxy
    exact arc_ne_neg _ _ (par_lo y hy0) (par_hi y h2) (par_lo_lt _ (by linarith))
      (par_hi_lt _ (by linarith)) hxy.symm
  · rw [p2 x h1.le hx1.le, p2 y h2.le hy1.le] at hxy
    have k := par_inj _ _ (arc_inj _ _ (par_lo _ (by linarith)) (par_hi _ (by linarith))
      (par_lo _ (by linarith)) (par_hi _ (by linarith)) (neg_injective hxy))
    linarith
end LabP

namespace LabQ
open OMA.S_mo_231062

/-- cos is at least one half on the closed interval from -pi/3 to pi/3 -/
theorem half_le_cos (u : ℝ) (h1 : -(Real.pi / 3) ≤ u) (h2 : u ≤ Real.pi / 3) :
    1 / 2 ≤ Real.cos u := by
  have hpi := Real.pi_pos
  rw [← Real.cos_pi_div_three, ← Real.cos_abs u]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith) (abs_le.mpr ⟨h1, h2⟩)

/-- the points of the lower arc lie on the frontier -/
theorem arc_fr (u : ℝ) (h1 : -(Real.pi / 3) ≤ u) (h2 : u ≤ Real.pi / 3) :
    LabS.arc u ∈ frontier LabS.K := by
  rw [LabR.fr]
  have hc := half_le_cos u h1 h2
  have hs := Real.sin_sq_add_cos_sq u
  simp only [LabS.arc, LabC.pt0, LabC.pt1]
  refine ⟨by nlinarith, by nlinarith, Or.inl (by nlinarith)⟩

/-- the points of the mirrored arc lie on the frontier -/
theorem neg_arc_fr (u : ℝ) (h1 : -(Real.pi / 3) ≤ u) (h2 : u ≤ Real.pi / 3) :
    -LabS.arc u ∈ frontier LabS.K := by
  rw [LabR.fr]
  have hc := half_le_cos u h1 h2
  have hs := Real.sin_sq_add_cos_sq u
  simp only [LabS.arc, LabC.neg_pt, LabC.pt0, LabC.pt1]
  refine ⟨by nlinarith, by nlinarith, Or.inr (by nlinarith)⟩

/-- a point on the upper circle and inside the lower disc is an arc point -/
theorem key (a b : ℝ) (hA : a ^ 2 + (b - 1) ^ 2 = 4) (hB : a ^ 2 + (b + 1) ^ 2 ≤ 4) :
    ∃ u : ℝ, -(Real.pi / 3) ≤ u ∧ u ≤ Real.pi / 3 ∧ a = 2 * Real.sin u ∧
      b = 1 - 2 * Real.cos u := by
  have hpi := Real.pi_pos
  have hb : b ≤ 0 := by nlinarith
  have ha3 : a ^ 2 ≤ 3 := by nlinarith
  have habs : |a| ≤ Real.sqrt 3 := Real.abs_le_sqrt ha3
  have ha_le : a ≤ Real.sqrt 3 := (abs_le.mp habs).2
  have ha_ge : -Real.sqrt 3 ≤ a := (abs_le.mp habs).1
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h3lt : Real.sqrt 3 ≤ 2 := by nlinarith
  have hx1 : -1 ≤ a / 2 := by linarith
  have hx2 : a / 2 ≤ 1 := by linarith
  refine ⟨Real.arcsin (a / 2), ?_, ?_, ?_, ?_⟩
  · rw [Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨hx1, hx2⟩, Real.sin_neg,
      Real.sin_pi_div_three]
    linarith
  · rw [Real.arcsin_le_iff_le_sin ⟨hx1, hx2⟩ ⟨by linarith, by linarith⟩, Real.sin_pi_div_three]
    linarith
  · rw [Real.sin_arcsin hx1 hx2]
    ring
  · have e : 1 - (a / 2) ^ 2 = ((1 - b) / 2) ^ 2 := by linear_combination (-1 / 4 : ℝ) * hA
    rw [Real.cos_arcsin, e, Real.sqrt_sq (by linarith)]
    ring

/-- the affine parameter is inverted by an explicit formula -/
theorem par_inv (u : ℝ) : LabS.par (3 * (u + Real.pi / 3) / (4 * Real.pi)) = u := by
  have hpne : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold LabS.par
  field_simp
  ring

theorem img :
    LabS.gam '' Set.Ico 0 1 = frontier LabS.K := by
  have hpi := Real.pi_pos
  apply Set.Subset.antisymm
  · rintro p ⟨x, ⟨hx0, hx1⟩, rfl⟩
    rcases le_total x (1 / 2) with h | h
    · rw [LabP.p1 x hx0 h]
      apply arc_fr
      · unfold LabS.par
        nlinarith [mul_nonneg hpi.le hx0]
      · unfold LabS.par
        nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr h)]
    · rw [LabP.p2 x h hx1.le]
      apply neg_arc_fr
      · unfold LabS.par
        nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr h)]
      · unfold LabS.par
        nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr hx1.le)]
  · intro p hp
    rw [LabR.fr] at hp
    obtain ⟨hA, hB, hAB⟩ := hp
    by_cases hA4 : p 0 ^ 2 + (p 1 - 1) ^ 2 = 4
    · obtain ⟨u, hu1, hu2, ha, hb⟩ := key (p 0) (p 1) hA4 hB
      have hx0 : 0 ≤ 3 * (u + Real.pi / 3) / (4 * Real.pi) :=
        div_nonneg (by linarith) (by linarith)
      have hxh : 3 * (u + Real.pi / 3) / (4 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      refine ⟨3 * (u + Real.pi / 3) / (4 * Real.pi), ⟨hx0, by linarith⟩, ?_⟩
      rw [LabP.p1 _ hx0 hxh, par_inv u]
      unfold LabS.arc
      rw [← ha, ← hb]
      exact (LabC.eta p).symm
    · have hB4 : p 0 ^ 2 + (p 1 + 1) ^ 2 = 4 := hAB.resolve_left hA4
      have hAlt : p 0 ^ 2 + (p 1 - 1) ^ 2 < 4 := lt_of_le_of_ne hA hA4
      obtain ⟨u, hu1, hu2, ha, hb⟩ :=
        key (-(p 0)) (-(p 1)) (by nlinarith) (by nlinarith)
      have hc : 1 / 2 < Real.cos u := by
        have hs := Real.sin_sq_add_cos_sq u
        have e0 : p 0 = -(2 * Real.sin u) := by linarith
        have e1 : p 1 = -(1 - 2 * Real.cos u) := by linarith
        rw [e0, e1] at hAlt
        nlinarith
      have hu3 : u < Real.pi / 3 := by
        rcases lt_or_eq_of_le hu2 with h | h
        · exact h
        · rw [h, Real.cos_pi_div_three] at hc
          exact absurd hc (lt_irrefl _)
      have hx0 : 0 ≤ 3 * (u + Real.pi / 3) / (4 * Real.pi) :=
        div_nonneg (by linarith) (by linarith)
      have hxh : 3 * (u + Real.pi / 3) / (4 * Real.pi) < 1 / 2 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
      refine ⟨3 * (u + Real.pi / 3) / (4 * Real.pi) + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [LabP.p2 _ (by linarith) (by linarith), add_sub_cancel_right, par_inv u]
      unfold LabS.arc
      rw [← ha, ← hb, LabC.neg_pt, neg_neg, neg_neg]
      exact (LabC.eta p).symm
end LabQ

namespace LabW
open OMA.S_mo_231062

theorem Kne : LabS.K.Nonempty := LabR.intne.mono interior_subset

theorem coord_bd (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ LabS.K) :
    -1 ≤ p 1 ∧ p 1 ≤ 1 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 3 := by
  obtain ⟨h1, h2⟩ := (LabR.mem p).1 hp
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + 1)]
  · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 1)]
  · nlinarith

theorem norm_le (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ LabS.K) : ‖p‖ ≤ 2 := by
  have h := LabC.norm_pt (p 0) (p 1)
  rw [← LabC.eta p] at h
  rw [h]
  have h3 := (coord_bd p hp).2.2
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

theorem inner_bd (p u : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ LabS.K) (hu : ‖u‖ = 1) :
    |@inner ℝ _ _ p u| ≤ 2 := by
  have h1 := abs_real_inner_le_norm p u
  rw [hu, mul_one] at h1
  exact h1.trans (norm_le p hp)

theorem bddA (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    BddAbove ((fun x => @inner ℝ _ _ x u) '' LabS.K) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_le.1 (inner_bd x u hx hu)).2

theorem bddB (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    BddBelow ((fun x => @inner ℝ _ _ x u) '' LabS.K) := by
  refine ⟨-2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_le.1 (inner_bd x u hx hu)).1

theorem width_nonneg (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) : 0 ≤ width LabS.K u := by
  unfold width
  exact sub_nonneg.2 (Real.sInf_le_sSup _ (bddB u hu) (bddA u hu))

theorem width_le (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) : width LabS.K u ≤ 4 := by
  unfold width
  have h1 : sSup ((fun x => @inner ℝ _ _ x u) '' LabS.K) ≤ 2 :=
    csSup_le (Kne.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (abs_le.1 (inner_bd x u hx hu)).2)
  have h2 : -2 ≤ sInf ((fun x => @inner ℝ _ _ x u) '' LabS.K) :=
    le_csInf (Kne.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (abs_le.1 (inner_bd x u hx hu)).1)
  linarith

theorem sph (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 u.2

theorem bddBelow_range :
    BddBelow (Set.range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      width LabS.K u) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact width_nonneg u (sph u)

theorem bddAbove_range :
    BddAbove (Set.range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      width LabS.K u) := by
  refine ⟨4, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact width_le u (sph u)

theorem e2_norm : ‖LabS.pt 0 1‖ = 1 := by
  rw [LabC.norm_pt]
  norm_num

theorem e1_norm : ‖LabS.pt 1 0‖ = 1 := by
  rw [LabC.norm_pt]
  norm_num

theorem inner_e2 (x : EuclideanSpace ℝ (Fin 2)) : @inner ℝ _ _ x (LabS.pt 0 1) = x 1 := by
  have h := LabC.inner_pt (x 0) (x 1) 0 1
  rw [← LabC.eta x] at h
  rw [h]
  ring

theorem width_e2 : width LabS.K (LabS.pt 0 1) ≤ 2 := by
  unfold width
  have h1 : sSup ((fun x => @inner ℝ _ _ x (LabS.pt 0 1)) '' LabS.K) ≤ 1 :=
    csSup_le (Kne.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      show @inner ℝ _ _ x (LabS.pt 0 1) ≤ 1
      rw [inner_e2]
      exact (coord_bd x hx).2.1)
  have h2 : -1 ≤ sInf ((fun x => @inner ℝ _ _ x (LabS.pt 0 1)) '' LabS.K) :=
    le_csInf (Kne.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      show -1 ≤ @inner ℝ _ _ x (LabS.pt 0 1)
      rw [inner_e2]
      exact (coord_bd x hx).1)
  linarith

theorem minw :
    minWidth LabS.K ≤ 2 := by
  unfold minWidth
  exact (ciInf_le bddBelow_range ⟨LabS.pt 0 1, mem_sphere_zero_iff_norm.2 e2_norm⟩).trans width_e2

theorem sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem tipR : LabS.pt (Real.sqrt 3) 0 ∈ LabS.K := by
  rw [LabR.mem, LabC.pt0, LabC.pt1, sq3]
  norm_num

theorem tipL : LabS.pt (-Real.sqrt 3) 0 ∈ LabS.K := by
  rw [LabR.mem, LabC.pt0, LabC.pt1, neg_sq, sq3]
  norm_num

theorem width_e1 : 2 * Real.sqrt 3 ≤ width LabS.K (LabS.pt 1 0) := by
  unfold width
  have h1 : Real.sqrt 3 ≤ sSup ((fun x => @inner ℝ _ _ x (LabS.pt 1 0)) '' LabS.K) :=
    le_csSup (bddA _ e1_norm) ⟨LabS.pt (Real.sqrt 3) 0, tipR, by
      show @inner ℝ _ _ (LabS.pt (Real.sqrt 3) 0) (LabS.pt 1 0) = Real.sqrt 3
      rw [LabC.inner_pt]
      ring⟩
  have h2 : sInf ((fun x => @inner ℝ _ _ x (LabS.pt 1 0)) '' LabS.K) ≤ -Real.sqrt 3 :=
    csInf_le (bddB _ e1_norm) ⟨LabS.pt (-Real.sqrt 3) 0, tipL, by
      show @inner ℝ _ _ (LabS.pt (-Real.sqrt 3) 0) (LabS.pt 1 0) = -Real.sqrt 3
      rw [LabC.inner_pt]
      ring⟩
  linarith

theorem maxw :
    2 * Real.sqrt 3 ≤ maxWidth LabS.K := by
  unfold maxWidth
  exact width_e1.trans (le_ciSup bddAbove_range ⟨LabS.pt 1 0, mem_sphere_zero_iff_norm.2 e1_norm⟩)
end LabW

namespace LabH
open OMA.S_mo_231062

/-- gluing two monotone pieces of one function at a common end point -/
theorem mono_glue (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : MonotoneOn f (Set.Icc a b)) (h2 : MonotoneOn f (Set.Icc b c)) :
    MonotoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hyb
  · exact h1 ⟨hx.1, le_trans hxy hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_total x b with hxb | hxb
    · exact le_trans (h1 ⟨hx.1, hxb⟩ ⟨hab, le_refl b⟩ hxb) (h2 ⟨le_refl b, hbc⟩ ⟨hyb, hy.2⟩ hyb)
    · exact h2 ⟨hxb, hx.2⟩ ⟨hyb, hy.2⟩ hxy

/-- gluing two antitone pieces of one function at a common end point -/
theorem anti_glue (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : AntitoneOn f (Set.Icc a b)) (h2 : AntitoneOn f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hyb
  · exact h1 ⟨hx.1, le_trans hxy hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_total x b with hxb | hxb
    · exact le_trans (h2 ⟨le_refl b, hbc⟩ ⟨hyb, hy.2⟩ hyb) (h1 ⟨hx.1, hxb⟩ ⟨hab, le_refl b⟩ hxb)
    · exact h2 ⟨hxb, hx.2⟩ ⟨hyb, hy.2⟩ hxy

theorem c43 : (0 : ℝ) ≤ 4 * Real.pi / 3 := by
  have h := Real.pi_pos
  linarith

theorem par_lo (x : ℝ) (h : 0 ≤ x) : -(Real.pi / 3) ≤ LabS.par x := by
  unfold LabS.par
  have h2 := mul_nonneg c43 h
  linarith

theorem par_hi (x : ℝ) (h : x ≤ 1 / 2) : LabS.par x ≤ Real.pi / 3 := by
  unfold LabS.par
  have h2 := mul_le_mul_of_nonneg_left h c43
  linarith

theorem par_mono (x y : ℝ) (h : x ≤ y) : LabS.par x ≤ LabS.par y := by
  unfold LabS.par
  have h2 := mul_le_mul_of_nonneg_left h c43
  linarith

/-- first piece: the moving point is on the same arc, ahead of the start -/
theorem piece1 (x0 : ℝ) (h0 : 0 ≤ x0) (h1 : x0 ≤ 1 / 2) :
    MonotoneOn (fun s => dist (LabS.gam x0) (LabS.gam (x0 + s))) (Set.Icc 0 (1 / 2 - x0)) := by
  have e : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 - x0 →
      dist (LabS.gam x0) (LabS.gam (x0 + r)) = Real.sqrt (8 - 8 * Real.cos (4 * Real.pi / 3 * r)) := by
    intro r hr0 hr1
    rw [LabP.p1 x0 h0 h1, LabP.p1 (x0 + r) (by linarith) (by linarith), LabU.same]
    have h3 : LabS.par x0 - LabS.par (x0 + r) = -(4 * Real.pi / 3 * r) := by
      unfold LabS.par
      ring
    rw [h3, Real.cos_neg]
  intro s hs t ht hst
  show dist (LabS.gam x0) (LabS.gam (x0 + s)) ≤ dist (LabS.gam x0) (LabS.gam (x0 + t))
  rw [e s hs.1 hs.2, e t ht.1 ht.2]
  have hp := Real.pi_pos
  apply LabU.chord_mono
  · exact mul_nonneg c43 hs.1
  · exact mul_le_mul_of_nonneg_left hst c43
  · have h4 : 4 * Real.pi / 3 * t ≤ 4 * Real.pi / 3 * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) c43
    linarith

/-- third piece: the moving point is back on the arc of the start, behind it -/
theorem piece3 (x0 : ℝ) (h0 : 0 ≤ x0) (h1 : x0 ≤ 1 / 2) :
    AntitoneOn (fun s => dist (LabS.gam x0) (LabS.gam (x0 + s))) (Set.Icc (1 - x0) 1) := by
  have e : ∀ r : ℝ, 1 - x0 ≤ r → r ≤ 1 →
      dist (LabS.gam x0) (LabS.gam (x0 + r)) = Real.sqrt (8 - 8 * Real.cos (4 * Real.pi / 3 * (1 - r))) := by
    intro r hr0 hr1
    rw [LabP.p1 x0 h0 h1, LabP.p3 (x0 + r) (by linarith) (by linarith), LabU.same]
    have h3 : LabS.par x0 - LabS.par (x0 + r - 1) = 4 * Real.pi / 3 * (1 - r) := by
      unfold LabS.par
      ring
    rw [h3]
  intro s hs t ht hst
  show dist (LabS.gam x0) (LabS.gam (x0 + t)) ≤ dist (LabS.gam x0) (LabS.gam (x0 + s))
  rw [e s hs.1 hs.2, e t ht.1 ht.2]
  have hp := Real.pi_pos
  apply LabU.chord_mono
  · exact mul_nonneg c43 (by linarith [ht.2])
  · exact mul_le_mul_of_nonneg_left (by linarith) c43
  · have h4 : 4 * Real.pi / 3 * (1 - s) ≤ 4 * Real.pi / 3 * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.1]) c43
    linarith

/-- second piece: the moving point is on the opposite arc -/
theorem piece2 (x0 : ℝ) (h0 : 0 ≤ x0) (h1 : x0 ≤ 1 / 2) :
    (0 ≤ LabS.par x0 →
      MonotoneOn (fun s => dist (LabS.gam x0) (LabS.gam (x0 + s))) (Set.Icc (1 / 2 - x0) (1 - x0))) ∧
    (LabS.par x0 ≤ 0 →
      AntitoneOn (fun s => dist (LabS.gam x0) (LabS.gam (x0 + s))) (Set.Icc (1 / 2 - x0) (1 - x0))) := by
  have e : ∀ r : ℝ, 1 / 2 - x0 ≤ r → r ≤ 1 - x0 →
      dist (LabS.gam x0) (LabS.gam (x0 + r)) =
        Real.sqrt (12 + 8 * Real.cos (LabS.par x0 - LabS.par (x0 + r - 1 / 2)) - 8 * Real.cos (LabS.par x0)
          - 8 * Real.cos (LabS.par (x0 + r - 1 / 2))) := by
    intro r hr0 hr1
    rw [LabP.p1 x0 h0 h1, LabP.p2 (x0 + r) (by linarith) (by linarith), LabU.cross]
  have hu0 : -(Real.pi / 3) ≤ LabS.par x0 := par_lo x0 h0
  have hu1 : LabS.par x0 ≤ Real.pi / 3 := par_hi x0 h1
  constructor
  · intro hu s hs t ht hst
    show dist (LabS.gam x0) (LabS.gam (x0 + s)) ≤ dist (LabS.gam x0) (LabS.gam (x0 + t))
    rw [e s hs.1 hs.2, e t ht.1 ht.2]
    apply Real.sqrt_le_sqrt
    have h5 := (LabU.cross_mono (LabS.par x0) (LabS.par (x0 + s - 1 / 2)) (LabS.par (x0 + t - 1 / 2)) hu0 hu1
      (par_lo _ (by linarith [hs.1])) (par_mono _ _ (by linarith)) (par_hi _ (by linarith [ht.2]))).1 hu
    linarith
  · intro hu s hs t ht hst
    show dist (LabS.gam x0) (LabS.gam (x0 + t)) ≤ dist (LabS.gam x0) (LabS.gam (x0 + s))
    rw [e s hs.1 hs.2, e t ht.1 ht.2]
    apply Real.sqrt_le_sqrt
    have h5 := (LabU.cross_mono (LabS.par x0) (LabS.par (x0 + s - 1 / 2)) (LabS.par (x0 + t - 1 / 2)) hu0 hu1
      (par_lo _ (by linarith [hs.1])) (par_mono _ _ (by linarith)) (par_hi _ (by linarith [ht.2]))).2 hu
    linarith

/-- the core case: the start point is on the lower arc -/
theorem core (x0 : ℝ) (h0 : 0 ≤ x0) (h1 : x0 ≤ 1 / 2) :
    UnimodalOn (fun s => dist (LabS.gam x0) (LabS.gam (x0 + s))) 0 1 := by
  rcases le_total 0 (LabS.par x0) with hu | hu
  · refine ⟨1 - x0, ⟨by linarith, by linarith⟩, ?_, piece3 x0 h0 h1⟩
    exact mono_glue _ 0 (1 / 2 - x0) (1 - x0) (by linarith) (by linarith) (piece1 x0 h0 h1)
      ((piece2 x0 h0 h1).1 hu)
  · refine ⟨1 / 2 - x0, ⟨by linarith, by linarith⟩, piece1 x0 h0 h1, ?_⟩
    exact anti_glue _ (1 / 2 - x0) (1 - x0) 1 (by linarith) (by linarith) ((piece2 x0 h0 h1).2 hu)
      (piece3 x0 h0 h1)

/-- shifting the parameter by an integer does not move the point -/
theorem shift_int (t : ℝ) (n : ℤ) : LabS.gam (t + (n : ℝ)) = LabS.gam t := by
  unfold LabS.gam
  rw [Int.fract_add_intCast]

theorem uni :
    ∀ t₀ : ℝ, UnimodalOn (fun s => dist (LabS.gam t₀) (LabS.gam (t₀ + s))) 0 1 := by
  intro t₀
  have hfl : Int.fract t₀ + ((⌊t₀⌋ : ℤ) : ℝ) = t₀ := Int.fract_add_floor t₀
  have hf : (fun s : ℝ => dist (LabS.gam t₀) (LabS.gam (t₀ + s))) =
      (fun s : ℝ => dist (LabS.gam (Int.fract t₀)) (LabS.gam (Int.fract t₀ + s))) := by
    funext s
    have a : LabS.gam t₀ = LabS.gam (Int.fract t₀) := by
      have h6 := shift_int (Int.fract t₀) ⌊t₀⌋
      rw [hfl] at h6
      exact h6
    have b : LabS.gam (t₀ + s) = LabS.gam (Int.fract t₀ + s) := by
      have h6 := shift_int (Int.fract t₀ + s) ⌊t₀⌋
      have h7 : Int.fract t₀ + s + ((⌊t₀⌋ : ℤ) : ℝ) = t₀ + s := by linarith
      rw [h7] at h6
      exact h6
    rw [a, b]
  rw [hf]
  have hy0 := Int.fract_nonneg t₀
  have hy1 := Int.fract_lt_one t₀
  rcases le_total (Int.fract t₀) (1 / 2) with h | h
  · exact core _ hy0 h
  · have hg : (fun s : ℝ => dist (LabS.gam (Int.fract t₀)) (LabS.gam (Int.fract t₀ + s))) =
        (fun s : ℝ => dist (LabS.gam (Int.fract t₀ - 1 / 2)) (LabS.gam (Int.fract t₀ - 1 / 2 + s))) := by
      funext s
      have a := LabP.anti (Int.fract t₀ - 1 / 2)
      have b := LabP.anti (Int.fract t₀ - 1 / 2 + s)
      have ea : Int.fract t₀ - 1 / 2 + 1 / 2 = Int.fract t₀ := by ring
      have eb : Int.fract t₀ - 1 / 2 + s + 1 / 2 = Int.fract t₀ + s := by ring
      rw [ea] at a
      rw [eb] at b
      rw [a, b, dist_neg_neg]
    rw [hg]
    exact core _ (by linarith) (by linarith)
end LabH

namespace LabA
open OMA.S_mo_231062
theorem not_main :
    ¬ (type_of% @OMA.S_mo_231062.main) := by
  intro h
  have hU : IsUnimodalCurve LabS.K :=
    ⟨LabS.gam, 1, ⟨one_pos, LabP.cont, LabP.per, LabP.inj, LabQ.img⟩, LabH.uni⟩
  have h1 := h LabS.K LabR.cpt LabR.cvx LabR.intne hU
  have h2 := LabW.minw
  have h3 := LabW.maxw
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : maxWidth LabS.K ≤ 2 * Real.sqrt 2 := by
    have := (div_le_iff₀ hs2).mp (h1.trans h2)
    linarith
  linarith
end LabA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231062.main) := LabA.not_main
