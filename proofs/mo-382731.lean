import OMAStatements.S_mo_382731
import Mathlib

namespace OMA.P382731

open EuclideanGeometry

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem ip (a b c d e f : ℝ) :
    inner ℝ (!₂[a, b, c] : E3) !₂[d, e, f] = a * d + b * e + c * f := by
  simp [EuclideanSpace.inner_toLp_toLp, Fin.sum_univ_three, dotProduct]
  ring

theorem sb (a b c d e f : ℝ) :
    (!₂[a, b, c] : E3) - !₂[d, e, f] = !₂[a - d, b - e, c - f] := by
  ext i; fin_cases i <;> simp

theorem ang (u v u' v' : E3) (h1 : inner ℝ u v = inner ℝ u' v')
    (h2 : inner ℝ u u = inner ℝ u' u') (h3 : inner ℝ v v = inner ℝ v' v') :
    InnerProductGeometry.angle u v = InnerProductGeometry.angle u' v' := by
  unfold InnerProductGeometry.angle
  rw [norm_eq_sqrt_real_inner u, norm_eq_sqrt_real_inner v, norm_eq_sqrt_real_inner u',
    norm_eq_sqrt_real_inner v', h1, h2, h3]

theorem vertex (P Q R S : E3) (h : P ≠ Q) (e1 : ∠ R P S = ∠ P R Q) (e2 : ∠ S P Q = ∠ R Q P) :
    ∠ Q P R + ∠ R P S + ∠ S P Q = Real.pi := by
  rw [e1, e2]
  exact angle_add_angle_add_angle_eq_pi R h

theorem ne_of_ip (u v : E3) (h : inner ℝ u !₂[1, 10, 100] ≠ inner ℝ v !₂[1, 10, 100]) : u ≠ v := by
  intro e; exact h (by rw [e])

noncomputable def pA : E3 := !₂[1, 2, 3]
noncomputable def pB : E3 := !₂[1, -2, -3]
noncomputable def pC : E3 := !₂[-1, 2, -3]
noncomputable def pD : E3 := !₂[-1, -2, 3]

theorem eqa (P Q R S : E3) (h1 : inner ℝ (R - P) (S - P) = inner ℝ (P - R) (Q - R))
    (h2 : inner ℝ (R - P) (R - P) = inner ℝ (P - R) (P - R))
    (h3 : inner ℝ (S - P) (S - P) = inner ℝ (Q - R) (Q - R)) : ∠ R P S = ∠ P R Q :=
  ang _ _ _ _ h1 h2 h3

theorem eqb (P Q R S : E3) (h1 : inner ℝ (S - P) (Q - P) = inner ℝ (R - Q) (P - Q))
    (h2 : inner ℝ (S - P) (S - P) = inner ℝ (R - Q) (R - Q))
    (h3 : inner ℝ (Q - P) (Q - P) = inner ℝ (P - Q) (P - Q)) : ∠ S P Q = ∠ R Q P :=
  ang _ _ _ _ h1 h2 h3

theorem vx (P Q R S : E3) (h : inner ℝ P !₂[1, 10, 100] ≠ inner ℝ Q !₂[1, 10, 100])
    (h1 : inner ℝ (R - P) (S - P) = inner ℝ (P - R) (Q - R))
    (h2 : inner ℝ (R - P) (R - P) = inner ℝ (P - R) (P - R))
    (h3 : inner ℝ (S - P) (S - P) = inner ℝ (Q - R) (Q - R))
    (k1 : inner ℝ (S - P) (Q - P) = inner ℝ (R - Q) (P - Q))
    (k2 : inner ℝ (S - P) (S - P) = inner ℝ (R - Q) (R - Q))
    (k3 : inner ℝ (Q - P) (Q - P) = inner ℝ (P - Q) (P - Q)) :
    ∠ Q P R + ∠ R P S + ∠ S P Q = Real.pi :=
  vertex P Q R S (ne_of_ip _ _ h) (eqa P Q R S h1 h2 h3) (eqb P Q R S k1 k2 k3)

theorem sums : ∠ pB pA pC + ∠ pC pA pD + ∠ pD pA pB = Real.pi ∧
    ∠ pA pB pC + ∠ pC pB pD + ∠ pD pB pA = Real.pi ∧
    ∠ pA pC pB + ∠ pB pC pD + ∠ pD pC pA = Real.pi ∧
    ∠ pA pD pB + ∠ pB pD pC + ∠ pC pD pA = Real.pi := by
  refine ⟨vx _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_, vx _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    vx _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_, vx _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp only [pA, pB, pC, pD, sb, ip] <;> norm_num

theorem indep : AffineIndependent ℝ ![pA, pB, pC, pD] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0] at hv
  simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_four, vsub_eq_sub, sub_zero] at hv
  have e0 : (![pA, pB, pC, pD] : Fin 4 → E3) 0 = pA := rfl
  have e1 : (![pA, pB, pC, pD] : Fin 4 → E3) 1 = pB := rfl
  have e2 : (![pA, pB, pC, pD] : Fin 4 → E3) 2 = pC := rfl
  have e3 : (![pA, pB, pC, pD] : Fin 4 → E3) 3 = pD := rfl
  rw [e0, e1, e2, e3] at hv
  have h0 := congrArg (fun v : E3 => inner ℝ v !₂[1, 0, 0]) hv
  have h1 := congrArg (fun v : E3 => inner ℝ v !₂[0, 1, 0]) hv
  have h2 := congrArg (fun v : E3 => inner ℝ v !₂[0, 0, 1]) hv
  simp only [inner_add_left, inner_smul_left, inner_zero_left, pA, pB, pC, pD, ip] at h0 h1 h2
  rw [Fin.sum_univ_four] at hw
  norm_num at h0 h1 h2
  intro i; fin_cases i <;> simp <;> linarith

theorem neq : dist pA pB ≠ dist pA pC := by
  intro h
  have := congrArg (fun t => t ^ 2) h
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, pA, pB, pC, sb, ip] at this
  norm_num at this

end OMA.P382731

open OMA.P382731 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382731.main) := by
  intro H
  obtain ⟨s1, s2, s3, s4⟩ := sums
  exact neq (H pA pB pC pD indep s1 s2 s3 s4).1
