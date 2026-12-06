import OMAStatements.S_mo_242796
open scoped ContDiff
open MeasureTheory Set

noncomputable def SX (u : ℝ → ℝ → ℝ) (x t : ℝ) := deriv (fun y => u y t) x

lemma smoothSX {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ u.uncurry) :
    ContDiff ℝ ∞ (SX u).uncurry := by
  have he : (SX u).uncurry = fun p : ℝ × ℝ => fderiv ℝ u.uncurry p (1, 0) := by
    funext p
    have h := (hu.differentiable (by simp) p).hasFDerivAt
    have g : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (h.comp_hasDerivAt p.1 g).deriv
  rw [he]
  exact (hu.fderiv_right (by simp)).clm_apply contDiff_const

lemma periodicSX {u : ℝ → ℝ → ℝ} {L : ℝ}
    (hp : ∀ t, Function.Periodic (fun x => u x t) L) :
    ∀ t, Function.Periodic (fun x => SX u x t) L := by
  intro t x
  have h : (fun x => u (x + L) t) = (fun x => u x t) := funext (hp t)
  change deriv (fun y => u y t) (x + L) = deriv (fun y => u y t) x
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f x) h

lemma slice {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ u.uncurry) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => u x t) :=
  hu.comp (contDiff_id.prodMk contDiff_const)

lemma fluxDeriv {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ u.uncurry) (x t : ℝ) :
    HasDerivAt (fun x => u x t * SX (SX u) x t + (SX u x t)^2 -
      (4/3 : ℝ) * (u x t)^3)
      (u x t * SX (SX (SX u)) x t + 3 * SX u x t * SX (SX u) x t -
      4 * (u x t)^2 * SX u x t) x := by
  have h0 := ((slice hu t).differentiable (by simp) x).hasDerivAt
  have h1 := ((slice (smoothSX hu) t).differentiable (by simp) x).hasDerivAt
  have h2 := ((slice (smoothSX (smoothSX hu)) t).differentiable (by simp) x).hasDerivAt
  convert (h0.mul h2).add (h1.pow 2) |>.sub ((h0.pow 3).const_mul (4/3 : ℝ)) using 1 <;>
    first | rfl | (dsimp [SX]; ring)


lemma conserve {u : ℝ → ℝ → ℝ} {L a b : ℝ}
    (hu : ContDiff ℝ ∞ u.uncurry)
    (hp : ∀ t, Function.Periodic (fun x => u x t) L)
    (he : ∀ t ∈ uIcc a b, ∀ x, deriv (fun s => u x s - SX (SX u) x s) t =
      u x t * SX (SX (SX u)) x t + 3 * SX u x t * SX (SX u) x t -
      4 * (u x t)^2 * SX u x t) :
    (∫ x in 0..L, u x a - SX (SX u) x a) =
    (∫ x in 0..L, u x b - SX (SX u) x b) := by
  let R := fun x t => u x t * SX (SX (SX u)) x t +
    3 * SX u x t * SX (SX u) x t - 4 * (u x t)^2 * SX u x t
  have h1 := smoothSX hu
  have h2 := smoothSX h1
  have h3 := smoothSX h2
  have hR : Continuous R.uncurry := by
    exact (hu.continuous.mul h3.continuous).add
      ((continuous_const.mul h1.continuous).mul h2.continuous) |>.sub
      ((continuous_const.mul (hu.continuous.pow 2)).mul h1.continuous)
  have hz : ∀ t, (∫ x in 0..L, R x t) = 0 := by
    intro t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => fluxDeriv hu x t)
      ((hR.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L)
    have p0 : u L t = u 0 t := by simpa using hp t 0
    have p1 : SX u L t = SX u 0 t := by simpa using periodicSX hp t 0
    have p2 : SX (SX u) L t = SX (SX u) 0 t := by
      simpa using periodicSX (periodicSX hp) t 0
    simpa only [R, zero_add, p0, p1, p2, sub_self] using h
  have ht : ∀ x, (∫ t in a..b, R x t) =
      (u x b - SX (SX u) x b) - (u x a - SX (SX u) x a) := by
    intro x
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      have hm : Differentiable ℝ (fun s => u x s - SX (SX u) x s) :=
        ((hu.sub h2).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      simpa only [he t ht x] using (hm t).hasDerivAt
    · exact (hR.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hi : IntegrableOn R.uncurry (uIoc 0 L ×ˢ uIoc a b) :=
    (hR.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hs := MeasureTheory.intervalIntegral_intervalIntegral_swap hi
  simp_rw [hz, intervalIntegral.integral_zero, ht] at hs
  rw [intervalIntegral.integral_sub] at hs
  · exact (sub_eq_zero.mp hs).symm
  · exact ((hu.sub h2).continuous.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L
  · exact ((hu.sub h2).continuous.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L

theorem OMA.solution : type_of% @OMA.S_mo_242796.main := by
  refine ⟨2, (fun z => z 0 - z 2), (contDiff_apply ℝ ℝ 0).sub (contDiff_apply ℝ ℝ 2), ?_⟩
  intro L hL
  constructor
  · intro u a b hu hp he
    have hh := conserve hu hp (a := a) (b := b) (L := L) ?_
    · simpa [OMA.S_mo_242796.conservedIntegral, iteratedDeriv_succ, SX,
        OMA.S_mo_242796.dx] using hh
    · intro t ht x
      simpa [OMA.S_mo_242796.Equation, OMA.S_mo_242796.dx, SX] using he t ht x
  · refine ⟨(fun _ _ => 0), (fun _ _ => 1), contDiff_const, contDiff_const, ?_, ?_⟩
    · intro t
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x; rfl
      · intro x; rfl
      · intro x; simp [OMA.S_mo_242796.Equation, OMA.S_mo_242796.dx]
      · intro x; simp [OMA.S_mo_242796.Equation, OMA.S_mo_242796.dx]
    · simpa [OMA.S_mo_242796.conservedIntegral, iteratedDeriv_succ] using ne_of_lt hL
