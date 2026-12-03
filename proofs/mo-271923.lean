import OMAStatements.S_mo_271923
import Mathlib

open Polynomial

namespace OMA.MO271923

/-- Gegenbauer polynomials with parameter `l`, via the three-term recurrence. -/
noncomputable def Gg (l : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 * C l * X
  | (n+2) => C (((n:ℝ) + 2)⁻¹) *
      (2 * ((n:ℝ[X]) + 1 + C l) * X * Gg l (n+1) - ((n:ℝ[X]) + 2 * C l) * Gg l n)

lemma Gg_zero (l : ℝ) : Gg l 0 = 1 := rfl

lemma Gg_one (l : ℝ) : Gg l 1 = 2 * C l * X := rfl

lemma Gg_rec (l : ℝ) (n : ℕ) :
    ((n:ℝ[X]) + 2) * Gg l (n+2) =
      2 * ((n:ℝ[X]) + 1 + C l) * X * Gg l (n+1) - ((n:ℝ[X]) + 2 * C l) * Gg l n := by
  have h1 : ((n:ℝ[X]) + 2) = C ((n:ℝ) + 2) := by rw [C_add, map_natCast, map_ofNat]
  have h2 : ((n:ℝ) + 2) ≠ 0 := by positivity
  show ((n:ℝ[X]) + 2) * (C (((n:ℝ) + 2)⁻¹) * _) = _
  rw [h1, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h2, C_1, one_mul]

lemma natX_ne (n : ℕ) : ((n:ℝ[X]) + 2) ≠ 0 := by
  have h1 : ((n:ℝ[X]) + 2) = C ((n:ℝ) + 2) := by rw [C_add, map_natCast, map_ofNat]
  rw [h1, Ne, C_eq_zero]; positivity

lemma Gg_AB (l : ℝ) (n : ℕ) :
    X * derivative (Gg l (n+1)) - derivative (Gg l n) = ((n:ℝ[X]) + 1) * Gg l (n+1) ∧
    derivative (Gg l (n+1)) - X * derivative (Gg l n) = ((n:ℝ[X]) + 2 * C l) * Gg l n := by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [Gg_zero, Gg_one]
    simp only [derivative_mul, derivative_ofNat, derivative_C, derivative_X,
      derivative_one, Nat.cast_zero]
    constructor <;> ring
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    have hR := Gg_rec l n
    have hRd := congrArg derivative hR
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_natCast,
      derivative_C, derivative_ofNat, derivative_one] at hRd
    have hB' : derivative (Gg l (n+2)) - X * derivative (Gg l (n+1)) =
        ((n:ℝ[X]) + 1 + 2 * C l) * Gg l (n+1) := by
      apply mul_left_cancel₀ (natX_ne n)
      linear_combination hRd + ((n:ℝ[X]) + 2 * C l) * hA
    push_cast
    refine ⟨?_, ?_⟩
    · linear_combination X * hB' - (hB - X * hA) - hR
    · linear_combination hB'

lemma Gg_ode (l : ℝ) (n : ℕ) :
    (1 - X * X) * derivative (derivative (Gg l n)) - (2 * C l + 1) * X * derivative (Gg l n)
      + (n:ℝ[X]) * ((n:ℝ[X]) + 2 * C l) * Gg l n = 0 := by
  cases n with
  | zero => simp [Gg_zero]
  | succ n =>
    obtain ⟨hA, hB⟩ := Gg_AB l n
    have hC : (1 - X * X) * derivative (Gg l (n+1)) =
        ((n:ℝ[X]) + 2 * C l) * Gg l n - ((n:ℝ[X]) + 1) * X * Gg l (n+1) := by
      linear_combination hB - X * hA
    have hD := congrArg derivative hC
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_natCast,
      derivative_C, derivative_ofNat, derivative_one] at hD
    push_cast
    linear_combination hD - ((n:ℝ[X]) + 2 * C l) * hA

lemma Gg_eval_one (l : ℝ) (hl : 0 < l) (n : ℕ) :
    0 < (Gg l n).eval 1 ∧
      ((n:ℝ) + 1) * (Gg l (n+1)).eval 1 = ((n:ℝ) + 2 * l) * (Gg l n).eval 1 := by
  induction n with
  | zero => simp [Gg_zero, Gg_one]
  | succ n ih =>
    obtain ⟨hpos, hrel⟩ := ih
    have hR := congrArg (eval 1) (Gg_rec l n)
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_C, eval_X,
      eval_one, mul_one] at hR
    constructor
    · have h1 : 0 < ((n:ℝ) + 1) * (Gg l (n+1)).eval 1 := by rw [hrel]; positivity
      have h2 : (0:ℝ) < (n:ℝ) + 1 := by positivity
      push_cast
      exact pos_of_mul_pos_right h1 h2.le
    · push_cast
      linear_combination hR + hrel

lemma Gg_neg (l : ℝ) (t : ℝ) (n : ℕ) :
    (Gg l n).eval (-t) = (-1)^n * (Gg l n).eval t ∧
      (Gg l (n+1)).eval (-t) = (-1)^(n+1) * (Gg l (n+1)).eval t := by
  induction n with
  | zero => simp [Gg_zero, Gg_one]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hR1 := congrArg (eval (-t)) (Gg_rec l n)
    have hR2 := congrArg (eval t) (Gg_rec l n)
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_C, eval_X,
      eval_one] at hR1 hR2
    have hne : ((n:ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [hR1, ih.1, ih.2]
    linear_combination (-(-1:ℝ)^n) * hR2

lemma ode_zero (a b t0 : ℝ) (p : ℝ[X])
    (hode : (1 - X * X) * derivative (derivative p) - C a * X * derivative p + C b * p = 0)
    (h0 : p.eval t0 = 0) (h1 : (derivative p).eval t0 = 0) (ht : 1 - t0 * t0 ≠ 0) :
    p = 0 := by
  have hq : ∀ j : ℕ, derivative (derivative^[j] p) = derivative^[j+1] p :=
    fun j => (Function.iterate_succ_apply' _ _ _).symm
  have key : ∀ k : ℕ, ∃ α β : ℝ, (1 - X * X) * derivative^[k+2] p =
      C α * X * derivative^[k+1] p + C β * derivative^[k] p := by
    intro k
    induction k with
    | zero =>
      refine ⟨a, -b, ?_⟩
      show (1 - X * X) * derivative (derivative p) = C a * X * derivative p + C (-b) * p
      rw [C_neg]
      linear_combination hode
    | succ k ih =>
      obtain ⟨α, β, h⟩ := ih
      refine ⟨α + 2, α + β, ?_⟩
      have hd := congrArg derivative h
      simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
        derivative_one, hq] at hd
      rw [C_add, C_add, show C (2:ℝ) = (2:ℝ[X]) from rfl]
      linear_combination hd
  have hv : ∀ k, (derivative^[k] p).eval t0 = 0 ∧ (derivative^[k+1] p).eval t0 = 0 := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨α, β, h⟩ := key k
      have := congrArg (eval t0) h
      simp only [eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_add, ih.1, ih.2,
        mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left ht
  rw [← taylor_eq_zero (r := t0)]
  ext k
  rw [taylor_coeff, coeff_zero]
  have hfac := congrFun (factorial_smul_hasseDeriv (R := ℝ) k) p
  simp only [LinearMap.smul_apply] at hfac
  have h2 : (k.factorial : ℝ) * (hasseDeriv k p).eval t0 = 0 := by
    rw [← (hv k).1, ← hfac, nsmul_eq_mul, eval_mul, eval_natCast]
  exact (mul_eq_zero.mp h2).resolve_left (by positivity)


lemma hasDerivAt_quad (t s : ℝ) : HasDerivAt (fun s : ℝ => s^2 - 2*t*s + 1) (2*s - 2*t) s := by
  have := ((hasDerivAt_pow 2 s).sub ((hasDerivAt_id' s).const_mul (2*t))).add_const 1
  exact this.congr_deriv (by norm_num)

lemma taylor1d (l t : ℝ) : ∀ n : ℕ,
    iteratedDeriv n (fun s : ℝ => (s^2 - 2*t*s + 1) ^ (-l)) 0 = (n.factorial : ℝ) * (Gg l n).eval t := by
  set g : ℝ → ℝ := fun s => (s^2 - 2*t*s + 1) ^ (-l) with hg
  set U : Set ℝ := {s | 0 < s^2 - 2*t*s + 1} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have h0U : (0:ℝ) ∈ U := by simp [hU]
  have hgc : ∀ m : ℕ, ContDiffOn ℝ m g U := by
    intro m s hs
    apply ContDiffAt.contDiffWithinAt
    exact ContDiffAt.rpow_const_of_ne (by fun_prop) (ne_of_gt hs)
  have hdiff : ∀ k, ∀ s ∈ U, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k+1) g s) s := by
    intro k s hs
    have h1 : DifferentiableOn ℝ (iteratedDerivWithin k g U) U :=
      (hgc (k+1)).differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k)
        hUo.uniqueDiffOn
    have h2 : DifferentiableOn ℝ (iteratedDeriv k g) U :=
      h1.congr (fun x hx => (iteratedDerivWithin_of_isOpen hUo hx).symm)
    have h3 := (h2.differentiableAt (hUo.mem_nhds hs)).hasDerivAt
    rw [iteratedDeriv_succ]; exact h3
  have hJ : ∀ k : ℕ, ∀ s ∈ U, (s^2 - 2*t*s + 1) * iteratedDeriv (k+1) g s
      + ((k:ℝ) + l) * (2*s - 2*t) * iteratedDeriv k g s
      + (k:ℝ) * ((k:ℝ) - 1 + 2*l) * iteratedDeriv (k-1) g s = 0 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs' : (s^2 - 2*t*s + 1) ≠ 0 := ne_of_gt hs
      have hd : HasDerivAt g ((2*s - 2*t) * (-l) * (s^2 - 2*t*s + 1) ^ (-l - 1)) s :=
        (hasDerivAt_quad t s).rpow_const (Or.inl hs')
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, iteratedDeriv_zero,
        iteratedDeriv_one]
      rw [hd.deriv, Real.rpow_sub_one hs']
      simp only [hg]
      have key : (s^2 - 2*t*s + 1) * ((s^2 - 2*t*s + 1) ^ (-l) / (s^2 - 2*t*s + 1)) =
          (s^2 - 2*t*s + 1) ^ (-l) := mul_div_cancel₀ _ hs'
      linear_combination ((2*s - 2*t) * (-l)) * key
    | succ k ih =>
      intro s hs
      set c : ℝ := (k:ℝ) * ((k:ℝ) - 1 + 2*l) with hc
      have e3 : HasDerivAt (fun s => c * iteratedDeriv (k-1) g s) (c * iteratedDeriv k g s) s := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · have hc0 : c = 0 := by simp [hc, hk]
          rw [hc0]; simp only [zero_mul]; exact hasDerivAt_const _ _
        · have := (hdiff (k-1) s hs).const_mul c
          rwa [Nat.sub_add_cancel hk] at this
      have e1 := (hasDerivAt_quad t s).mul (hdiff (k+1) s hs)
      have e2 := ((((hasDerivAt_id' s).const_mul 2).sub_const (2*t)).const_mul ((k:ℝ) + l)).mul
        (hdiff k s hs)
      have hF := (e1.add e2).add e3
      have hF0 : (fun _ : ℝ => (0:ℝ)) =ᶠ[nhds s] (fun s => (s^2 - 2*t*s + 1) * iteratedDeriv (k+1) g s
          + ((k:ℝ) + l) * (2*s - 2*t) * iteratedDeriv k g s + c * iteratedDeriv (k-1) g s) :=
        Filter.eventually_of_mem (hUo.mem_nhds hs) (fun x hx => (ih x hx).symm)
      have hF' := hF.congr_of_eventuallyEq hF0
      have := hF'.unique (hasDerivAt_const s (0:ℝ))
      push_cast
      try simp only [Nat.add_sub_cancel]
      linear_combination this
  have hJ0 : ∀ k : ℕ, iteratedDeriv (k+1) g 0 - 2*t*((k:ℝ) + l) * iteratedDeriv k g 0
      + (k:ℝ) * ((k:ℝ) - 1 + 2*l) * iteratedDeriv (k-1) g 0 = 0 := by
    intro k; have := hJ k 0 h0U; linear_combination this
  have hg0 : g 0 = 1 := by simp [hg]
  have hval : ∀ m, iteratedDeriv m g 0 = (m.factorial:ℝ) * (Gg l m).eval t ∧
      iteratedDeriv (m+1) g 0 = ((m+1).factorial:ℝ) * (Gg l (m+1)).eval t := by
    intro m
    induction m with
    | zero =>
      have j := hJ0 0
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, iteratedDeriv_zero] at j
      rw [hg0] at j
      refine ⟨by simp [hg0, Gg_zero], ?_⟩
      rw [zero_add, Gg_one]
      simp only [eval_mul, eval_ofNat, eval_C, eval_X, Nat.factorial_one, Nat.cast_one, one_mul]
      linear_combination j
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have j := hJ0 (m+1)
      simp only [Nat.add_sub_cancel] at j
      rw [ih.1, ih.2] at j
      have hR := congrArg (eval t) (Gg_rec l m)
      simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_C, eval_X,
        eval_one] at hR
      simp only [Nat.factorial_succ] at j ⊢
      push_cast at j ⊢
      linear_combination j - ((m:ℝ) + 1) * (m.factorial:ℝ) * hR
  intro n
  exact (hval n).1


lemma Z_eq_iter (d n : ℕ) (e v : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    OMA.S_mo_271923.Z d n e v = ((n.factorial:ℝ))⁻¹ *
      iteratedDeriv n (fun s : ℝ => OMA.S_mo_271923.fundSol d e (s • v)) 0 := by
  set S : Set (EuclideanSpace ℝ (Fin d)) := {y | y ≠ e} with hS
  have hSo : IsOpen S := isOpen_ne
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := by
    show (0 : EuclideanSpace ℝ (Fin d)) ≠ e
    intro h; rw [← h, norm_zero] at he; exact zero_ne_one he
  have hfc : ContDiffOn ℝ n (OMA.S_mo_271923.fundSol d e) S := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    have hy' : y - e ≠ 0 := sub_ne_zero.mpr hy
    have hn : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin d) => ‖z - e‖) y :=
      (contDiffAt_norm ℝ hy').comp y (contDiffAt_id.sub contDiffAt_const)
    have hne : ‖y - e‖ ^ (d-2) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hy')
    exact contDiffAt_const.div (hn.pow (d - 2)) hne
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : ∀ s : ℝ, L s = s • v := fun s => rfl
  have hL0 : L 0 ∈ S := by rw [hL, zero_smul]; exact h0S
  have hpre : IsOpen (L ⁻¹' S) := hSo.preimage L.continuous
  have key := L.iteratedFDerivWithin_comp_right hfc hSo.uniqueDiffOn hpre.uniqueDiffOn hL0
    (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre (show (0:ℝ) ∈ L ⁻¹' S from hL0),
    iteratedFDerivWithin_of_isOpen n hSo hL0] at key
  have hcomp : (fun s : ℝ => OMA.S_mo_271923.fundSol d e (s • v)) =
      OMA.S_mo_271923.fundSol d e ∘ L := by
    funext s; simp [hL]
  unfold OMA.S_mo_271923.Z
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp, key]
  simp [hL]

lemma Z_unit (d n : ℕ) (e v : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) :
    OMA.S_mo_271923.Z d n e v = (Gg (((d - 2 : ℕ) : ℝ) / 2) n).eval (inner ℝ v e) := by
  rw [Z_eq_iter d n e v he]
  have hfun : (fun s : ℝ => OMA.S_mo_271923.fundSol d e (s • v)) =
      fun s => (s^2 - 2 * (inner ℝ v e) * s + 1) ^ (-((((d - 2 : ℕ) : ℝ) / 2))) := by
    funext s
    unfold OMA.S_mo_271923.fundSol
    have hsq : ‖s • v - e‖ ^ 2 = s^2 - 2 * (inner ℝ v e) * s + 1 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, hv, he, Real.norm_eq_abs, mul_one,
        sq_abs]; ring
    rw [← hsq, Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast ‖s • v - e‖ 2,
      ← Real.rpow_mul (norm_nonneg _),
      show ((2:ℕ):ℝ) * ((((d - 2 : ℕ) : ℝ) / 2)) = ((d-2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast, one_div]
  rw [hfun, taylor1d _ _ n, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

lemma Z_smul (d n : ℕ) (e x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    OMA.S_mo_271923.Z d n e (c • x) = c^n * OMA.S_mo_271923.Z d n e x := by
  unfold OMA.S_mo_271923.Z
  have := (iteratedFDeriv ℝ n (OMA.S_mo_271923.fundSol d e) 0).map_smul_univ
    (fun _ => c) (fun _ => x)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [this]; ring

lemma Z_diff (d n : ℕ) (e : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (OMA.S_mo_271923.Z d n e) := by
  unfold OMA.S_mo_271923.Z
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ n (OMA.S_mo_271923.fundSol d e) 0 (fun _ => x)) :=
    (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.2 fun _ => contDiff_id)
  exact (h1.differentiable one_ne_zero).const_mul _

end OMA.MO271923

theorem OMA.solution : type_of% @OMA.S_mo_271923.main := by
  intro d hd n hn e he x hx hfd
  have hdiff := OMA.MO271923.Z_diff d n e
  have hlpos : 0 < (((d - 2 : ℕ) : ℝ) / 2) := by
    have : (1:ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 2)
    linarith
  have hunit : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      OMA.S_mo_271923.Z d n e v =
        (OMA.MO271923.Gg (((d - 2 : ℕ) : ℝ) / 2) n).eval (inner ℝ v e) :=
    fun v hv => OMA.MO271923.Z_unit d n e v he hv
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hxu : ‖x‖ • u = x := by rw [hu_def, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  clear_value u
  have hfu : fderiv ℝ (OMA.S_mo_271923.Z d n e) u = 0 := by
    have h1 : HasFDerivAt (fun y => OMA.S_mo_271923.Z d n e (‖x‖ • y))
        ((fderiv ℝ (OMA.S_mo_271923.Z d n e) (‖x‖ • u)).comp
          (‖x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) u :=
      (hdiff (‖x‖ • u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul ‖x‖)
    rw [hxu, hfd, ContinuousLinearMap.zero_comp] at h1
    have h2 : HasFDerivAt (fun y => ‖x‖^n * OMA.S_mo_271923.Z d n e y)
        (‖x‖^n • fderiv ℝ (OMA.S_mo_271923.Z d n e) u) u :=
      (hdiff u).hasFDerivAt.const_mul (‖x‖^n)
    have heq : (fun y => OMA.S_mo_271923.Z d n e (‖x‖ • y)) =
        fun y => ‖x‖^n * OMA.S_mo_271923.Z d n e y :=
      funext fun y => OMA.MO271923.Z_smul d n e y ‖x‖
    rw [heq] at h1
    have h3 := h1.unique h2
    exact (smul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero _ hr.ne')
  have hZu : OMA.S_mo_271923.Z d n e u = 0 := by
    have h1 := (hdiff ((1:ℝ) • u)).hasFDerivAt.comp_hasDerivAt (1:ℝ)
      ((hasDerivAt_id (1:ℝ)).smul_const u)
    simp only [one_smul, hfu, ContinuousLinearMap.zero_apply] at h1
    have h2 : HasDerivAt (fun c : ℝ => OMA.S_mo_271923.Z d n e (c • u))
        ((n:ℝ) * 1^(n-1) * OMA.S_mo_271923.Z d n e u) 1 := by
      have := (hasDerivAt_pow n (1:ℝ)).mul_const (OMA.S_mo_271923.Z d n e u)
      have heq : (fun c : ℝ => OMA.S_mo_271923.Z d n e (c • u)) =
          fun c : ℝ => c ^ n * OMA.S_mo_271923.Z d n e u :=
        funext fun c => OMA.MO271923.Z_smul d n e u c
      rw [heq]; exact this
    have h3 := h1.unique h2
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    rw [one_pow, mul_one] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left hn0
  have ht0 : |inner ℝ u e| ≤ 1 := by
    have := abs_real_inner_le_norm u e; rw [hu, he, one_mul] at this; exact this
  have hG0 : (OMA.MO271923.Gg (((d - 2 : ℕ) : ℝ) / 2) n).eval (inner ℝ u e) = 0 := by
    rw [← hunit u hu]; exact hZu
  have hG1pos := (OMA.MO271923.Gg_eval_one _ hlpos n).1
  rcases eq_or_lt_of_le ht0 with h | h
  · rcases (abs_eq zero_le_one).mp h with h' | h'
    · rw [h'] at hG0; linarith
    · rw [h', (OMA.MO271923.Gg_neg _ 1 n).1] at hG0
      rcases mul_eq_zero.mp hG0 with h'' | h''
      · exact absurd h'' (pow_ne_zero _ (by norm_num))
      · linarith
  · set t0 := inner ℝ u e with ht0def
    have hc : 0 < 1 - t0 * t0 := by
      have := abs_lt.mp h; nlinarith
    have hGd : (Polynomial.derivative (OMA.MO271923.Gg (((d - 2 : ℕ) : ℝ) / 2) n)).eval t0 = 0 := by
      set c : ℝ := 1 - t0 * t0 with hcdef
      set w : EuclideanSpace ℝ (Fin d) := e - t0 • u with hw
      have huu : inner ℝ u u = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      have hee : inner ℝ e e = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
      have hue : inner ℝ u e = t0 := by rw [ht0def]
      have heu : inner ℝ e u = t0 := by rw [real_inner_comm, hue]
      have hwu : inner ℝ w u = 0 := by
        simp only [hw, inner_sub_left, real_inner_smul_left, heu, huu]; try ring
      have huw : inner ℝ u w = 0 := by rw [real_inner_comm]; exact hwu
      have hww : inner ℝ w w = c := by
        simp only [hw, hcdef, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, hee, heu, hue, huu]
        try ring
      have hwe : inner ℝ w e = c := by
        simp only [hw, hcdef, inner_sub_left, real_inner_smul_left, hee, hue]; try ring
      have hden : ∀ s : ℝ, 1 + c * s^2 ≠ 0 := fun s => by positivity
      let y : ℝ → EuclideanSpace ℝ (Fin d) :=
        fun s => (1 + c * s^2)⁻¹ • ((1 - c * s^2) • u + (2 * s) • w)
      let φ : ℝ → ℝ := fun s => ((1 - c * s^2) * t0 + 2 * s * c) / (1 + c * s^2)
      have hy1 : ∀ s, ‖y s‖ = 1 := by
        intro s
        have h2 : ‖y s‖^2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [y, real_inner_smul_left, real_inner_smul_right, inner_add_left,
            inner_add_right, huu, huw, hwu, hww]
          field_simp [hden s]
          try ring
        have := norm_nonneg (y s)
        nlinarith
      have hyφ : ∀ s, inner ℝ (y s) e = φ s := by
        intro s
        simp only [y, φ, real_inner_smul_left, inner_add_left, hue, hwe]
        field_simp [hden s]
        try ring
      have hy0 : y 0 = u := by simp [y]
      have hyd : DifferentiableAt ℝ y 0 := by
        have h1 : DifferentiableAt ℝ (fun s : ℝ => (1 + c * s^2)⁻¹) 0 :=
          (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => 1 + c * s^2) 0).inv (hden 0)
        have h2 : DifferentiableAt ℝ (fun s : ℝ => (1 - c * s^2) • u + (2 * s) • w) 0 := by
          fun_prop
        exact h1.smul h2
      have hφ : HasDerivAt φ (2 * c) 0 := by
        have hn := ((((hasDerivAt_pow 2 (0:ℝ)).const_mul c).const_sub 1).mul_const t0).add
          (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const c)
        have hd := ((hasDerivAt_pow 2 (0:ℝ)).const_mul c).const_add 1
        exact (hn.div hd (hden 0)).congr_deriv (by norm_num)
      have h1 := (hdiff (y 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hyd.hasDerivAt
      rw [hy0, hfu, ContinuousLinearMap.zero_apply] at h1
      have h2 : HasDerivAt (fun s => (OMA.MO271923.Gg (((d - 2 : ℕ) : ℝ) / 2) n).eval (φ s))
          ((Polynomial.derivative (OMA.MO271923.Gg (((d - 2 : ℕ) : ℝ) / 2) n)).eval (φ 0) * (2 * c))
          0 :=
        ((OMA.MO271923.Gg (((d - 2 : ℕ) : ℝ) / 2) n).hasDerivAt (φ 0)).comp 0 hφ
      have heq : (OMA.S_mo_271923.Z d n e ∘ y) =
          fun s => (OMA.MO271923.Gg (((d - 2 : ℕ) : ℝ) / 2) n).eval (φ s) := by
        funext s; simp only [Function.comp]; rw [hunit _ (hy1 s), hyφ]
      rw [heq] at h1
      have h3 := h1.unique h2
      have hφ0 : φ 0 = t0 := by simp [φ]
      rw [hφ0] at h3
      have hc2 : 2 * c ≠ 0 := by positivity
      exact (mul_eq_zero.mp h3.symm).resolve_right hc2
    have hode := OMA.MO271923.Gg_ode (((d - 2 : ℕ) : ℝ) / 2) n
    have hC1 : (2 * Polynomial.C (((d - 2 : ℕ) : ℝ) / 2) + 1 : Polynomial ℝ) =
        Polynomial.C (2 * (((d - 2 : ℕ) : ℝ) / 2) + 1) := by
      rw [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1, map_ofNat]
    have hC2 : ((n : Polynomial ℝ) * ((n : Polynomial ℝ) + 2 * Polynomial.C (((d - 2 : ℕ) : ℝ) / 2))) =
        Polynomial.C ((n:ℝ) * ((n:ℝ) + 2 * (((d - 2 : ℕ) : ℝ) / 2))) := by
      rw [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_mul, map_natCast, map_ofNat]
    rw [hC1, hC2] at hode
    have hz := OMA.MO271923.ode_zero _ _ t0 _ hode hG0 hGd hc.ne'
    rw [hz] at hG1pos
    simp at hG1pos
