import OMAStatements.S_mo_258975
import Mathlib

/-!
The statement is false. The right side of the coboundary condition is symmetric in f and g,
so antisymmetrising gives poisson c = poisson d for cohomologous c, d. But area forms 1 and 2
are cohomologous on the plane (difference d(-x dy)), while the brackets of x and y differ:
1/1 versus 1/2.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258975.main) := by
  rintro ⟨C, h1, h2⟩
  have hc : OMA.S_mo_258975.cohom 1 2 := by
    refine ⟨fun _ => 0, fun p => -p.1, contDiff_const, contDiff_fst.neg, fun p u v => ?_⟩
    have hb : fderiv ℝ (fun p : ℝ × ℝ => -p.1) p = -ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (hasFDerivAt_fst.neg).fderiv
    have ha : ∀ w, fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p w = 0 := by simp
    have hb' : ∀ w : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => -p.1) p w = -w.1 := fun w => by
      rw [hb]
      rfl
    rw [ha, ha, hb', hb']
    unfold OMA.S_mo_258975.area
    ring
  obtain ⟨T, hT⟩ := h2 1 2 one_ne_zero two_ne_zero hc
  let f : OMA.S_mo_258975.A := ⟨Prod.fst, contDiff_fst⟩
  let g : OMA.S_mo_258975.A := ⟨Prod.snd, contDiff_snd⟩
  have hprod : OMA.S_mo_258975.prod f g = OMA.S_mo_258975.prod g f :=
    Subtype.ext (funext fun x => by
      show f.1 x * g.1 x = g.1 x * f.1 x
      exact mul_comm _ _)
  have e1 := hT f g (0, 0)
  have e2 := hT g f (0, 0)
  rw [hprod] at e1
  have hp : ∀ c, OMA.S_mo_258975.poisson c f g (0, 0) = 1 / c := by
    intro c
    show (fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) *
        fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) -
        fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) *
        fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) / c = 1 / c
    rw [fderiv_fst, fderiv_snd]
    show (1 * 1 - 0 * 0 : ℝ) / c = 1 / c
    norm_num
  have k1 := h1 1 one_ne_zero f g (0, 0)
  have k2 := h1 2 two_ne_zero f g (0, 0)
  linarith [hp 1, hp 2, mul_comm (f.1 (0, 0)) ((T g).1 (0, 0)),
    mul_comm ((T f).1 (0, 0)) (g.1 (0, 0))]
