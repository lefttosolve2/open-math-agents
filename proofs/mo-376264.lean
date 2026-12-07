import OMAStatements.S_mo_376264
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace MO376264

open Filter Set OMA.S_mo_376264
open scoped Topology

private noncomputable def psi (α ε t : ℝ) : ℝ :=
  if α = 1 then ε * Real.log ((t + ε) / ε)
  else ε ^ α / (1 - α) * ((t + ε) ^ (1 - α) - ε ^ (1 - α))

private noncomputable def dpsi (α ε t : ℝ) : ℝ :=
  (ε / (t + ε)) ^ α

private theorem psi_zero (α : ℝ) {ε : ℝ} (hε : 0 < ε) : psi α ε 0 = 0 := by
  unfold psi
  split_ifs with h
  · simp [hε.ne']
  · simp

private theorem hasDerivAt_psi {α ε t : ℝ} (hε : 0 < ε) (ht : -ε < t) :
    HasDerivAt (psi α ε) (dpsi α ε t) t := by
  have hte : 0 < t + ε := by linarith
  unfold psi dpsi
  split_ifs with h
  · subst h
    rw [Real.rpow_one]
    have h1 : HasDerivAt (fun s : ℝ => (s + ε) / ε) (1 / ε) t :=
      ((hasDerivAt_id t).add_const ε).div_const ε
    have h2 : HasDerivAt (fun s : ℝ => ε * Real.log ((s + ε) / ε))
        (ε * ((1 / ε) / ((t + ε) / ε))) t :=
      (h1.log (div_pos hte hε).ne').const_mul ε
    convert h2 using 1
    field_simp [hε.ne', hte.ne']
  · have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have h1 : HasDerivAt (fun s : ℝ => (s + ε) ^ (1 - α) - ε ^ (1 - α))
        (1 * (1 - α) * (t + ε) ^ (1 - α - 1)) t :=
      (((hasDerivAt_id t).add_const ε).rpow_const (Or.inl hte.ne')).sub_const _
    exact (h1.const_mul (ε ^ α / (1 - α))).congr_deriv (by
      rw [show (1 : ℝ) - α - 1 = -α by ring, Real.div_rpow hε.le hte.le, Real.rpow_neg hte.le]
      field_simp [hne])

private theorem hasDerivAt_dpsi {α ε t : ℝ} (hε : 0 < ε) (ht : -ε < t) :
    HasDerivAt (dpsi α ε) (-α * dpsi α ε t / (t + ε)) t := by
  have hte : 0 < t + ε := by linarith
  have hq : 0 < ε / (t + ε) := div_pos hε hte
  have h1 : HasDerivAt (fun s : ℝ => ε / (s + ε)) (-ε / (t + ε) ^ 2) t :=
    (HasDerivAt.div (hasDerivAt_const t ε) ((hasDerivAt_id t).add_const ε) hte.ne').congr_deriv
      (by dsimp; ring)
  exact (h1.rpow_const (Or.inl hq.ne')).congr_deriv (by
    unfold dpsi; rw [Real.rpow_sub hq, Real.rpow_one]; field_simp [hε.ne', hte.ne'])

private theorem dpsi_bounds {α ε t : ℝ} (hα : 0 < α) (hε : 0 < ε) (ht : 0 ≤ t) :
    0 < dpsi α ε t ∧ dpsi α ε t ≤ 1 := by
  have hte : 0 < t + ε := by linarith
  refine ⟨Real.rpow_pos_of_pos (div_pos hε hte) α, ?_⟩
  exact Real.rpow_le_one (div_nonneg hε.le hte.le) ((div_le_one hte).mpr (by linarith)) hα.le

private theorem psi_bounds {α ε t : ℝ} (hα : 0 < α) (hε : 0 < ε) (ht : 0 ≤ t) :
    0 ≤ psi α ε t ∧ psi α ε t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | htp
  · simp [psi_zero α hε]
  · have hcd : ContinuousOn (psi α ε) (Icc 0 t) := fun s hs =>
      (hasDerivAt_psi hε (by linarith [hs.1])).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (psi α ε) (dpsi α ε) htp hcd
      (fun s hs => hasDerivAt_psi hε (by linarith [hs.1]))
    rw [psi_zero α hε, sub_zero, sub_zero, eq_div_iff htp.ne'] at hmv
    have hb := dpsi_bounds hα hε hξ.1.le
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩

private theorem contDiffOn_psi {α ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 2 (psi α ε) (Ioi (-ε)) := by
  unfold psi
  split_ifs with h
  · have hadd : ContDiffOn ℝ 2 (fun t : ℝ => (t + ε) / ε) (Ioi (-ε)) :=
      (contDiffOn_id.add contDiffOn_const).div_const ε
    exact contDiffOn_const.mul (hadd.log fun t ht =>
      (div_pos (by linarith [mem_Ioi.mp ht]) hε).ne')
  · have hadd : ContDiffOn ℝ 2 (fun t : ℝ => t + ε) (Ioi (-ε)) :=
      contDiffOn_id.add contDiffOn_const
    exact contDiffOn_const.mul
      ((hadd.rpow_const_of_ne fun t ht => (by linarith [mem_Ioi.mp ht] : 0 < t + ε).ne').sub
        contDiffOn_const)

private noncomputable def scaleConst (n : ℕ) (α C : ℝ) : ℝ :=
  min 1 (3 * C / ((n : ℝ) + 3 + α))

private noncomputable def uWitness (n : ℕ) (α C ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  scaleConst n α C / 12 * (4 - ‖x‖ ^ 2) * psi α ε (x (Fin.last n))

private noncomputable def fWitness (n : ℕ) (α C ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  let t := x (Fin.last n)
  scaleConst n α C / 12 *
    (2 * ((n : ℝ) + 1) * psi α ε t + 4 * t * dpsi α ε t + 2 * α * t / (t + ε) * psi α ε t)

private theorem hasFDerivAt_uWitness {n : ℕ} {α C ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : -ε < x (Fin.last n)) :
    HasFDerivAt (uWitness n α C ε)
      ((scaleConst n α C / 12) •
        ((4 - ‖x‖ ^ 2) • (dpsi α ε (x (Fin.last n)) •
            (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) +
          psi α ε (x (Fin.last n)) • (-(2 : ℝ) • innerSL ℝ x))) x := by
  let pL : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)
  have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext v; simp [two_smul])
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => 4 - ‖y‖ ^ 2)
      (-(2 : ℝ) • innerSL ℝ x) x :=
    (HasFDerivAt.sub (hasFDerivAt_const (4 : ℝ) x) hnsq).congr_fderiv (by ext v; simp)
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => psi α ε (y (Fin.last n)))
      (dpsi α ε (x (Fin.last n)) • pL) x :=
    HasDerivAt.comp_hasFDerivAt x (hasDerivAt_psi hε hx) pL.hasFDerivAt
  have hmul : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) => (4 - ‖y‖ ^ 2) * psi α ε (y (Fin.last n)))
      ((4 - ‖x‖ ^ 2) • (dpsi α ε (x (Fin.last n)) • pL) +
        psi α ε (x (Fin.last n)) • (-(2 : ℝ) • innerSL ℝ x)) x :=
    HasFDerivAt.mul hq hp
  have hcm : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
        scaleConst n α C / 12 * ((4 - ‖y‖ ^ 2) * psi α ε (y (Fin.last n))))
      ((scaleConst n α C / 12) •
        ((4 - ‖x‖ ^ 2) • (dpsi α ε (x (Fin.last n)) • pL) +
          psi α ε (x (Fin.last n)) • (-(2 : ℝ) • innerSL ℝ x))) x :=
    hmul.const_mul (scaleConst n α C / 12)
  exact hcm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
    simp [uWitness, mul_assoc])

private theorem norm_add_single_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) (t : ℝ) :
    ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * t + t ^ 2 := by
  rw [norm_add_sq_real, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, sq_abs, inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
    RCLike.conj_to_real]
  ring

private theorem uWitness_pde {n : ℕ} {α C ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ openHalfBall n 2) :
    -laplacian (uWitness n α C ε) x -
      α * partialDeriv (Fin.last n) (uWitness n α C ε) x / (x (Fin.last n) + ε) =
      fWitness n α C ε x := by
  set a := scaleConst n α C / 12
  set L := Fin.last n
  set t₀ := x L
  have ht₀ : 0 < t₀ := hx.2
  have hte : 0 < t₀ + ε := by linarith
  have hpart : partialDeriv L (uWitness n α C ε) x =
      a * ((4 - ‖x‖ ^ 2) * dpsi α ε t₀ - 2 * t₀ * psi α ε t₀) := by
    unfold partialDeriv
    have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single L (1 : ℝ))
        (EuclideanSpace.single L (1 : ℝ)) 0 := by
      exact (HasDerivAt.add (hasDerivAt_const (0 : ℝ) x)
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single L (1 : ℝ)))).congr_deriv
        (by simp)
    have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using hasFDerivAt_uWitness (n := n) (α := α) (C := C) hε (show -ε < t₀ by linarith)) hline
    rw [Function.comp_def] at hd
    rw [hd.deriv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    have he1 : (EuclideanSpace.proj (Fin.last n) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (EuclideanSpace.single L 1) = 1 := by simp [L]
    rw [he1]; simp only [a, L, t₀]; ring
  have hcoord : ∀ i : Fin (n + 1),
      deriv (fun s : ℝ => deriv (fun t : ℝ =>
        uWitness n α C ε (x + t • EuclideanSpace.single i 1)) s) 0 =
      if i = L then
        a * (-2 * psi α ε t₀ - 4 * t₀ * dpsi α ε t₀ +
          (4 - ‖x‖ ^ 2) * (-α * dpsi α ε t₀ / (t₀ + ε)))
      else a * (-2 * psi α ε t₀) := by
    intro i
    split_ifs with hi
    · subst hi
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
          deriv (fun t : ℝ => uWitness n α C ε (x + t • EuclideanSpace.single L 1)) s =
          a * ((-2 * t₀ - 2 * s) * psi α ε (t₀ + s) +
            (4 - ‖x‖ ^ 2 - 2 * t₀ * s - s ^ 2) * dpsi α ε (t₀ + s)) := by
        filter_upwards [lt_mem_nhds (show -t₀ < (0 : ℝ) by linarith)] with s hs
        have hfun : (fun t : ℝ => uWitness n α C ε (x + t • EuclideanSpace.single L 1)) =
            fun t : ℝ => a * (4 - ‖x‖ ^ 2 - 2 * t₀ * t - t ^ 2) * psi α ε (t₀ + t) := by
          ext t
          have htc : (x + t • EuclideanSpace.single L (1 : ℝ)) L = t₀ + t := by
            simp [t₀]
          dsimp only [uWitness]; rw [norm_add_single_sq, htc]
          ring
        rw [hfun]
        have hq : HasDerivAt (fun t : ℝ => 4 - ‖x‖ ^ 2 - 2 * t₀ * t - t ^ 2)
            (-2 * t₀ - 2 * s) s := by
          have h1 : HasDerivAt (fun t : ℝ => 4 - ‖x‖ ^ 2 - 2 * t₀ * t - t ^ 2)
              (0 - 2 * t₀ * 1 - ↑(2 : ℕ) * s ^ (2 - 1)) s :=
            HasDerivAt.sub (HasDerivAt.sub (hasDerivAt_const s (4 - ‖x‖ ^ 2)) ((hasDerivAt_id s).const_mul (2 * t₀))) (hasDerivAt_pow 2 s)
          exact h1.congr_deriv (by push_cast; ring)
        have hp : HasDerivAt (fun t : ℝ => psi α ε (t₀ + t)) (dpsi α ε (t₀ + s)) s :=
          (HasDerivAt.comp s (hasDerivAt_psi (α := α) hε (show -ε < t₀ + s by linarith))
            (HasDerivAt.add (hasDerivAt_const s t₀) (hasDerivAt_id s))).congr_deriv (by ring)
        have hm := (HasDerivAt.mul hq hp).const_mul a
        rw [show (fun t : ℝ => a * (4 - ‖x‖ ^ 2 - 2 * t₀ * t - t ^ 2) * psi α ε (t₀ + t)) =
          fun t : ℝ => a * ((4 - ‖x‖ ^ 2 - 2 * t₀ * t - t ^ 2) * psi α ε (t₀ + t)) by
            ext t; ring]
        exact hm.deriv
      have hd1 : HasDerivAt (fun s : ℝ => (-2 * t₀ - 2 * s) * psi α ε (t₀ + s))
          ((-2) * psi α ε t₀ + (-2 * t₀) * dpsi α ε t₀) 0 := by
        have ha1 : HasDerivAt (fun s : ℝ => -2 * t₀ - 2 * s) (-2) 0 :=
          (HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (-2 * t₀)) ((hasDerivAt_id (0 : ℝ)).const_mul 2)).congr_deriv (by ring)
        have hb1 : HasDerivAt (fun s : ℝ => psi α ε (t₀ + s)) (dpsi α ε t₀) 0 :=
          (HasDerivAt.comp (0 : ℝ) (hasDerivAt_psi (α := α) hε (show -ε < t₀ + 0 by linarith))
            (HasDerivAt.add (hasDerivAt_const (0 : ℝ) t₀) (hasDerivAt_id (0 : ℝ)))).congr_deriv
            (by simp)
        exact (HasDerivAt.mul ha1 hb1).congr_deriv (by simp)
      have hd2 : HasDerivAt
          (fun s : ℝ => (4 - ‖x‖ ^ 2 - 2 * t₀ * s - s ^ 2) * dpsi α ε (t₀ + s))
          ((-2 * t₀) * dpsi α ε t₀ + (4 - ‖x‖ ^ 2) * (-α * dpsi α ε t₀ / (t₀ + ε))) 0 := by
        have ha2 : HasDerivAt (fun s : ℝ => 4 - ‖x‖ ^ 2 - 2 * t₀ * s - s ^ 2) (-2 * t₀) 0 :=
          (HasDerivAt.sub (HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (4 - ‖x‖ ^ 2)) ((hasDerivAt_id (0 : ℝ)).const_mul (2 * t₀))) (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by push_cast; ring)
        have hb2 : HasDerivAt (fun s : ℝ => dpsi α ε (t₀ + s))
            (-α * dpsi α ε t₀ / (t₀ + ε)) 0 :=
          (HasDerivAt.comp (0 : ℝ) (hasDerivAt_dpsi (α := α) hε (show -ε < t₀ + 0 by linarith))
            (HasDerivAt.add (hasDerivAt_const (0 : ℝ) t₀) (hasDerivAt_id (0 : ℝ)))).congr_deriv
            (by simp)
        exact (HasDerivAt.mul ha2 hb2).congr_deriv (by simp)
      have htot := ((HasDerivAt.add hd1 hd2).const_mul a).congr_of_eventuallyEq hev
      rw [htot.deriv]; ring
    · have hfun : (fun t : ℝ => uWitness n α C ε (x + t • EuclideanSpace.single i 1)) =
          fun t : ℝ => a * psi α ε t₀ * (4 - ‖x‖ ^ 2 - 2 * x i * t - t ^ 2) := by
        ext t
        have htc : (x + t • EuclideanSpace.single i (1 : ℝ)) L = t₀ := by
          simp [t₀, Ne.symm hi]
        dsimp only [uWitness]; rw [norm_add_single_sq, htc]
        ring
      have hd1 : (fun s : ℝ => deriv
          (fun t : ℝ => uWitness n α C ε (x + t • EuclideanSpace.single i 1)) s) =
          fun s : ℝ => a * psi α ε t₀ * (-2 * x i - 2 * s) := by
        ext s; rw [hfun]
        have hq : HasDerivAt (fun t : ℝ => 4 - ‖x‖ ^ 2 - 2 * x i * t - t ^ 2)
            (-2 * x i - 2 * s) s := by
          have h1 : HasDerivAt (fun t : ℝ => 4 - ‖x‖ ^ 2 - 2 * x i * t - t ^ 2)
              (0 - 2 * x i * 1 - ↑(2 : ℕ) * s ^ (2 - 1)) s :=
            HasDerivAt.sub (HasDerivAt.sub (hasDerivAt_const s (4 - ‖x‖ ^ 2)) ((hasDerivAt_id s).const_mul (2 * x i))) (hasDerivAt_pow 2 s)
          exact h1.congr_deriv (by push_cast; ring)
        exact (hq.const_mul (a * psi α ε t₀)).deriv
      rw [hd1]
      have hd2 : HasDerivAt (fun s : ℝ => a * psi α ε t₀ * (-2 * x i - 2 * s))
          (a * psi α ε t₀ * (-2)) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => -2 * x i - 2 * s) (-2) 0 := by
          have h1 : HasDerivAt (fun s : ℝ => -2 * x i - 2 * s) (0 - 2 * 1) 0 :=
            HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (-2 * x i)) ((hasDerivAt_id (0 : ℝ)).const_mul 2)
          exact h1.congr_deriv (by ring)
        exact h1.const_mul (a * psi α ε t₀)
      rw [hd2.deriv]; ring
  have hlap : laplacian (uWitness n α C ε) x =
      a * (-2 * ((n : ℝ) + 1) * psi α ε t₀ - 4 * t₀ * dpsi α ε t₀ +
        (4 - ‖x‖ ^ 2) * (-α * dpsi α ε t₀ / (t₀ + ε))) := by
    unfold laplacian
    simp_rw [hcoord]
    have hsplit : ∀ i : Fin (n + 1),
        (if i = L then
          a * (-2 * psi α ε t₀ - 4 * t₀ * dpsi α ε t₀ +
            (4 - ‖x‖ ^ 2) * (-α * dpsi α ε t₀ / (t₀ + ε)))
        else a * (-2 * psi α ε t₀)) =
        a * (-2 * psi α ε t₀) +
          if i = L then
            a * (-4 * t₀ * dpsi α ε t₀ + (4 - ‖x‖ ^ 2) * (-α * dpsi α ε t₀ / (t₀ + ε)))
          else 0 := by
      intro i; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hlap, hpart]
  simp only [fWitness, a, L, t₀]
  field_simp [hte.ne']
  ring

private theorem closure_openHalfBall_sub (n : ℕ) {R : ℝ} :
    closure (openHalfBall n R) ⊆ {x | ‖x‖ ≤ R ∧ 0 ≤ x (Fin.last n)} :=
  closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (Fin.last n)).continuous))

private theorem isOpen_openHalfBall (n : ℕ) (R : ℝ) : IsOpen (openHalfBall n R) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous)

private theorem uWitness_solution (n : ℕ) {α C ε : ℝ} (hε : 0 < ε) :
    IsHalfBallDirichletSolution α ε (uWitness n α C ε) (fWitness n α C ε) := by
  have hsub : closure (openHalfBall n 2) ⊆ {x | -ε < x (Fin.last n)} := fun x hx =>
    lt_of_lt_of_le (neg_lt_zero.mpr hε) (closure_openHalfBall_sub n hx).2
  have hcd : ContDiffOn ℝ 2 (uWitness n α C ε) {x | -ε < x (Fin.last n)} := by
    have hnsq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin (n + 1)) => ‖x‖ ^ 2) :=
      contDiff_norm_sq ℝ
    have hq : ContDiffOn ℝ 2
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) => scaleConst n α C / 12 * (4 - ‖x‖ ^ 2))
        {x | -ε < x (Fin.last n)} :=
      (contDiff_const.mul (contDiff_const.sub hnsq)).contDiffOn
    have hp : ContDiffOn ℝ 2
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) => psi α ε (x (Fin.last n)))
        {x | -ε < x (Fin.last n)} :=
      (contDiffOn_psi hε).comp
        (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff.contDiffOn
        fun x hx => hx
    exact hq.mul hp
  refine ⟨(hcd.mono hsub).continuousOn, hcd.mono (subset_closure.trans hsub),
    fun x hx => uWitness_pde hε hx, fun x hx => ?_⟩
  have hcl := closure_openHalfBall_sub n hx.1
  have hnot : x ∉ openHalfBall n 2 := by
    have h2 := hx.2; rwa [(isOpen_openHalfBall n 2).interior_eq] at h2
  unfold uWitness
  rcases eq_or_lt_of_le hcl.1 with hR | hR
  · rw [hR]; norm_num
  · have ht0 : x (Fin.last n) = 0 :=
      le_antisymm (not_lt.mp fun htp => hnot ⟨hR, htp⟩) hcl.2
    simp [ht0, psi_zero α hε]

/-- For every dimension `N = n + 1 ≥ 1`, every `α > 0`, every `C > 0`, and every sequence
`0 < ε_m → 0`, the explicit Dirichlet solutions `uWitness n α C (ε m)` satisfy `‖∇u^m‖ ≤ 1`
and `|f^m| ≤ C` on `B_2^+` while violating every uniform `C^{1, δ}(B_1^+)` bound. -/
theorem no_uniform_c1_holder (n : ℕ) {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    {ε : ℕ → ℝ} (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0)) :
    (∀ m, IsHalfBallDirichletSolution α (ε m)
      (uWitness n α C (ε m)) (fWitness n α C (ε m))) ∧
    (∀ m, ∀ x ∈ openHalfBall n 2, ‖fderiv ℝ (uWitness n α C (ε m)) x‖ ≤ 1) ∧
    (∀ m, ∀ x ∈ openHalfBall n 2, |fWitness n α C (ε m) x| ≤ C) ∧
    ¬ (∃ C₁ : ℝ, 0 < C₁ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ m, IsC1HolderBounded (openHalfBall n 1) δ C₁ (uWitness n α C (ε m))) := by
  have hden : 0 < (n : ℝ) + 3 + α := by positivity
  have hs_pos : 0 < scaleConst n α C := lt_min zero_lt_one (div_pos (by linarith) hden)
  have hs_le1 : scaleConst n α C ≤ 1 := min_le_left _ _
  have hs_leC : scaleConst n α C ≤ 3 * C / ((n : ℝ) + 3 + α) := min_le_right _ _
  refine ⟨fun m => uWitness_solution n (hε m), ?_, ?_, ?_⟩
  · intro m x hx
    have hxm := hε m
    have ht_lt : x (Fin.last n) < 2 :=
      (le_abs_self _).trans_lt ((PiLp.norm_apply_le x (Fin.last n)).trans_lt hx.1)
    have hpb := psi_bounds hα hxm hx.2.le
    have hdb := dpsi_bounds hα hxm hx.2.le
    have hnsq : 0 ≤ 4 - ‖x‖ ^ 2 ∧ 4 - ‖x‖ ^ 2 ≤ 4 :=
      ⟨by nlinarith [hx.1, norm_nonneg x], by nlinarith [sq_nonneg ‖x‖]⟩
    rw [(hasFDerivAt_uWitness (n := n) (α := α) (C := C) hxm (by linarith [hx.2])).fderiv, norm_smul]
    have hpL : ‖(EuclideanSpace.proj (Fin.last n) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa [one_mul, PiLp.proj_apply] using PiLp.norm_apply_le v (Fin.last n)
    let pL : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)
    have h1 : ‖(4 - ‖x‖ ^ 2) • (dpsi α (ε m) (x (Fin.last n)) • pL)‖ ≤ 4 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hnsq.1, Real.norm_of_nonneg hdb.1.le]
      have hdp : dpsi α (ε m) (x (Fin.last n)) * ‖pL‖ ≤ 1 :=
        mul_le_one₀ hdb.2 (norm_nonneg pL) hpL
      nlinarith [hnsq.2, mul_nonneg hdb.1.le (norm_nonneg pL)]
    have h2 : ‖psi α (ε m) (x (Fin.last n)) • (-(2 : ℝ) • innerSL ℝ x)‖ ≤ 8 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hpb.1, norm_neg, Real.norm_ofNat,
        innerSL_apply_norm]
      nlinarith [hpb.2, ht_lt, hx.1, norm_nonneg x]
    have hsum : ‖(4 - ‖x‖ ^ 2) • (dpsi α (ε m) (x (Fin.last n)) •
        (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) +
        psi α (ε m) (x (Fin.last n)) • (-(2 : ℝ) • innerSL ℝ x)‖ ≤ 12 :=
      (norm_add_le _ _).trans (by linarith)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ scaleConst n α C / 12)]
    nlinarith [hs_le1, norm_nonneg ((4 - ‖x‖ ^ 2) • (dpsi α (ε m) (x (Fin.last n)) •
      (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) +
      psi α (ε m) (x (Fin.last n)) • (-(2 : ℝ) • innerSL ℝ x))]
  · intro m x hx
    have hxm := hε m
    set t := x (Fin.last n)
    have ht_pos : 0 < t := hx.2
    have ht_lt : t < 2 :=
      (le_abs_self _).trans_lt ((PiLp.norm_apply_le x (Fin.last n)).trans_lt hx.1)
    have hpb := psi_bounds hα hxm ht_pos.le
    have hdb := dpsi_bounds hα hxm ht_pos.le
    have hfrac : 0 ≤ t / (t + ε m) ∧ t / (t + ε m) ≤ 1 :=
      ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
    have hf_nn : 0 ≤ fWitness n α C (ε m) x := by
      unfold fWitness
      refine mul_nonneg (by positivity) ?_
      have hterm : 0 ≤ 2 * α * t / (t + ε m) * psi α (ε m) t :=
        mul_nonneg (div_nonneg (mul_nonneg (by positivity) ht_pos.le) (by linarith)) hpb.1
      have hterm1 : 0 ≤ 2 * ((n : ℝ) + 1) * psi α (ε m) t :=
        mul_nonneg (by positivity) hpb.1
      have hterm2 : 0 ≤ 4 * t * dpsi α (ε m) t :=
        mul_nonneg (by linarith) hdb.1.le
      linarith
    rw [abs_of_nonneg hf_nn]
    unfold fWitness
    have h1 : 2 * ((n : ℝ) + 1) * psi α (ε m) t ≤ 4 * ((n : ℝ) + 1) := by
      have hn1 : 0 ≤ (n : ℝ) + 1 := by positivity
      nlinarith [hpb.2, ht_lt]
    have h2 : 4 * t * dpsi α (ε m) t ≤ 8 := by nlinarith [hdb.2, ht_lt]
    have h3 : 2 * α * t / (t + ε m) * psi α (ε m) t ≤ 4 * α := by
      rw [show 2 * α * t / (t + ε m) * psi α (ε m) t =
        2 * α * ((t / (t + ε m)) * psi α (ε m) t) by ring]
      have htp : (t / (t + ε m)) * psi α (ε m) t ≤ 2 := by nlinarith [hfrac.1, hfrac.2, hpb.1, hpb.2, ht_lt]
      nlinarith
    have hbr : 2 * ((n : ℝ) + 1) * psi α (ε m) t + 4 * t * dpsi α (ε m) t +
        2 * α * t / (t + ε m) * psi α (ε m) t ≤ 4 * ((n : ℝ) + 3 + α) := by linarith
    calc scaleConst n α C / 12 *
          (2 * ((n : ℝ) + 1) * psi α (ε m) t + 4 * t * dpsi α (ε m) t +
            2 * α * t / (t + ε m) * psi α (ε m) t)
        ≤ scaleConst n α C / 12 * (4 * ((n : ℝ) + 3 + α)) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ ≤ (3 * C / ((n : ℝ) + 3 + α)) / 12 * (4 * ((n : ℝ) + 3 + α)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = C := by field_simp [hden.ne']; ring
  · rintro ⟨C₁, hC₁, δ, hδ, hhold⟩
    let eL : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
    have heL : ‖eL‖ = 1 := by simp [eL]
    have hgap : 0 < (2 / 3 : ℝ) ^ α - (1 / 2 : ℝ) ^ α :=
      sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) hα)
    set η : ℝ := scaleConst n α C / 3 * ((2 / 3 : ℝ) ^ α - (1 / 2 : ℝ) ^ α)
    have hη : 0 < η := mul_pos (by positivity) hgap
    have htend : Tendsto
        (fun m => C₁ * (ε m / 2) ^ δ + scaleConst n α C / 12 * (ε m) ^ 2)
        atTop (𝓝 0) := by
      have h0d : Tendsto (fun m => ε m / 2) atTop (𝓝 (0 : ℝ)) := by simpa using hε0.div_const 2
      have h1 : Tendsto (fun m => C₁ * (ε m / 2) ^ δ) atTop (𝓝 (C₁ * (0 : ℝ) ^ δ)) :=
        (h0d.rpow_const (Or.inr hδ.le)).const_mul C₁
      rw [Real.zero_rpow hδ.ne', mul_zero] at h1
      have h2 : Tendsto (fun m => scaleConst n α C / 12 * (ε m) ^ 2) atTop (𝓝 0) := by
        simpa using (hε0.pow 2).const_mul (scaleConst n α C / 12)
      simpa using h1.add h2
    obtain ⟨m, hm1, hm2⟩ := ((hε0.eventually (gt_mem_nhds zero_lt_one)).and
      (htend.eventually (gt_mem_nhds hη))).exists
    have hxm := hε m
    let x : EuclideanSpace ℝ (Fin (n + 1)) := (ε m / 2) • eL
    let y : EuclideanSpace ℝ (Fin (n + 1)) := (ε m) • eL
    have hxB : x ∈ openHalfBall n 1 := by
      refine ⟨?_, ?_⟩
      · rw [norm_smul, heL, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
      · simp [x, eL]; positivity
    have hyB : y ∈ openHalfBall n 1 := by
      refine ⟨?_, ?_⟩
      · rw [norm_smul, heL, mul_one, Real.norm_of_nonneg hxm.le]; exact hm1
      · simp [y, eL, hxm]
    have hxy : ‖x - y‖ = ε m / 2 := by
      have hsub : x - y = (-(ε m / 2)) • eL := by
        simp only [x, y, ← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, heL, mul_one, norm_neg, Real.norm_of_nonneg (by positivity)]
    have hbound := (hhold m).2.2 x hxB y hyB
    rw [hxy] at hbound
    have hop : (fderiv ℝ (uWitness n α C (ε m)) x - fderiv ℝ (uWitness n α C (ε m)) y) eL ≤
        ‖fderiv ℝ (uWitness n α C (ε m)) x - fderiv ℝ (uWitness n α C (ε m)) y‖ := by
      calc (fderiv ℝ (uWitness n α C (ε m)) x - fderiv ℝ (uWitness n α C (ε m)) y) eL
          ≤ ‖(fderiv ℝ (uWitness n α C (ε m)) x - fderiv ℝ (uWitness n α C (ε m)) y) eL‖ :=
            le_abs_self _
        _ ≤ ‖fderiv ℝ (uWitness n α C (ε m)) x - fderiv ℝ (uWitness n α C (ε m)) y‖ * ‖eL‖ :=
            ContinuousLinearMap.le_opNorm _ eL
        _ = ‖fderiv ℝ (uWitness n α C (ε m)) x - fderiv ℝ (uWitness n α C (ε m)) y‖ := by
            rw [heL, mul_one]
    have hfx : (fderiv ℝ (uWitness n α C (ε m)) x) eL =
        scaleConst n α C / 12 *
          ((4 - (ε m / 2) ^ 2) * (2 / 3 : ℝ) ^ α - ε m * psi α (ε m) (ε m / 2)) := by
      rw [(hasFDerivAt_uWitness (n := n) (α := α) (C := C) hxm (by simp [x, eL]; linarith)).fderiv]
      have hnx : ‖x‖ = ε m / 2 := by
        rw [norm_smul, heL, mul_one, Real.norm_of_nonneg (by positivity)]
      have hdx : dpsi α (ε m) (x (Fin.last n)) = (2 / 3 : ℝ) ^ α := by
        simp only [dpsi, x, eL, PiLp.smul_apply, PiLp.single_apply, if_true,
          smul_eq_mul, mul_one]
        congr 1; field_simp [hxm.ne']; ring
      have hix : inner ℝ x eL = ε m / 2 := by
        simp [x, eL, inner_smul_left]
      have htx : x (Fin.last n) = ε m / 2 := by simp [x, eL]
      have heL1 : eL (Fin.last n) = 1 := by simp [eL]
      change scaleConst n α C / 12 * ((4 - ‖x‖ ^ 2) * (dpsi α (ε m) (x (Fin.last n)) *
        eL (Fin.last n)) + psi α (ε m) (x (Fin.last n)) * (-2 * inner ℝ x eL)) = _
      rw [hnx, hdx, htx, hix, heL1]; ring
    have hfy : (fderiv ℝ (uWitness n α C (ε m)) y) eL =
        scaleConst n α C / 12 *
          ((4 - (ε m) ^ 2) * (1 / 2 : ℝ) ^ α - 2 * ε m * psi α (ε m) (ε m)) := by
      rw [(hasFDerivAt_uWitness (n := n) (α := α) (C := C) hxm (by simp [y, eL]; linarith)).fderiv]
      have hny : ‖y‖ = ε m := by
        rw [norm_smul, heL, mul_one, Real.norm_of_nonneg hxm.le]
      have hdy : dpsi α (ε m) (y (Fin.last n)) = (1 / 2 : ℝ) ^ α := by
        simp only [dpsi, y, eL, PiLp.smul_apply, PiLp.single_apply, if_true,
          smul_eq_mul, mul_one]
        congr 1; field_simp [hxm.ne']; ring
      have hiy : inner ℝ y eL = ε m := by
        simp [y, eL, inner_smul_left]
      have hty : y (Fin.last n) = ε m := by simp [y, eL]
      have heL1 : eL (Fin.last n) = 1 := by simp [eL]
      change scaleConst n α C / 12 * ((4 - ‖y‖ ^ 2) * (dpsi α (ε m) (y (Fin.last n)) *
        eL (Fin.last n)) + psi α (ε m) (y (Fin.last n)) * (-2 * inner ℝ y eL)) = _
      rw [hny, hdy, hty, hiy, heL1]; ring
    have hpx := psi_bounds hα hxm (show 0 ≤ ε m / 2 by positivity)
    have hpy := psi_bounds hα hxm hxm.le
    have hd23 : (2 / 3 : ℝ) ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hα.le
    have hd12 : 0 ≤ (1 / 2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
    have hdiff : η - scaleConst n α C / 12 * (ε m) ^ 2 ≤
        (fderiv ℝ (uWitness n α C (ε m)) x - fderiv ℝ (uWitness n α C (ε m)) y) eL := by
      rw [sub_apply, hfx, hfy]
      have hsq : 0 ≤ (ε m) ^ 2 := sq_nonneg _
      have he1 : (ε m / 2) ^ 2 * (2 / 3 : ℝ) ^ α ≤ (ε m) ^ 2 / 4 := by nlinarith
      have he2 : ε m * psi α (ε m) (ε m / 2) ≤ (ε m) ^ 2 / 2 := by nlinarith [hpx.2]
      have he3 : 0 ≤ (ε m) ^ 2 * (1 / 2 : ℝ) ^ α := mul_nonneg hsq hd12
      have he4 : 0 ≤ 2 * ε m * psi α (ε m) (ε m) := by nlinarith [hpy.1]
      have hsc : 0 ≤ scaleConst n α C / 12 := by positivity
      have hbr : 4 * ((2 / 3 : ℝ) ^ α - (1 / 2 : ℝ) ^ α) - (ε m) ^ 2 ≤
          ((4 - (ε m / 2) ^ 2) * (2 / 3 : ℝ) ^ α - ε m * psi α (ε m) (ε m / 2)) -
            ((4 - (ε m) ^ 2) * (1 / 2 : ℝ) ^ α - 2 * ε m * psi α (ε m) (ε m)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbr hsc
      have hlhs : scaleConst n α C / 12 *
          (4 * ((2 / 3 : ℝ) ^ α - (1 / 2 : ℝ) ^ α) - (ε m) ^ 2) =
          η - scaleConst n α C / 12 * (ε m) ^ 2 := by simp only [η]; ring
      linarith
    linarith [hop, hbound, hdiff, hm2]

end MO376264

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376264.main) := by
  intro hmain
  have hε : ∀ m : ℕ, 0 < ((m : ℝ) + 1)⁻¹ := fun m => inv_pos.mpr (by positivity)
  have hε0 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨hsol, hgrad, hf, hno⟩ :=
    MO376264.no_uniform_c1_holder 2 zero_lt_one zero_lt_one hε hε0
  exact hno (hmain 2 le_rfl 1 zero_lt_one 1 zero_lt_one _ _ _ hε hε0 hsol hgrad hf)
