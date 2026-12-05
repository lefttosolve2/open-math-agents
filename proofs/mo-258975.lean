import OMAStatements.S_mo_258975
import Mathlib

open scoped ContDiff

-- The statement is false: cohom 1 2 holds (a = 0, b = -x), the Hochschild coboundary of T is
-- symmetric in (f, g), so the antisymmetric parts of C 1 and C 2 agree, i.e. poisson 1 = poisson 2,
-- which fails for f = x, g = y at the origin (1 versus 1/2).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258975.main) := by
  rintro ⟨C, h1, h2⟩
  have hco : OMA.S_mo_258975.cohom 1 2 := by
    refine ⟨fun _ => 0, fun p => -p.1, contDiff_const, contDiff_fst.neg, ?_⟩
    intro p u v
    have ha : ∀ w : ℝ × ℝ, fderiv ℝ (fun _ : ℝ × ℝ => (0:ℝ)) p w = 0 := by
      intro w
      simp
    have hb : ∀ w : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => -q.1) p w = -w.1 := by
      intro w
      have hd : HasFDerivAt (fun q : ℝ × ℝ => -q.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        hasFDerivAt_fst.neg
      rw [hd.fderiv]
      simp
    rw [ha, ha, hb, hb]
    unfold OMA.S_mo_258975.area
    ring
  obtain ⟨T, hT⟩ := h2 1 2 one_ne_zero two_ne_zero hco
  have hprod : ∀ f g : OMA.S_mo_258975.A,
      OMA.S_mo_258975.prod g f = OMA.S_mo_258975.prod f g := by
    intro f g
    apply Subtype.ext
    funext x
    simp [OMA.S_mo_258975.prod, mul_comm]
  have key : ∀ (f g : OMA.S_mo_258975.A) (p : ℝ × ℝ),
      OMA.S_mo_258975.poisson 1 f g p = OMA.S_mo_258975.poisson 2 f g p := by
    intro f g p
    have e1 := hT f g p
    have e2 := hT g f p
    rw [hprod f g] at e2
    have p1 := h1 1 one_ne_zero f g p
    have p2 := h1 2 two_ne_zero f g p
    linarith
  have q := key ⟨Prod.fst, contDiff_fst⟩ ⟨Prod.snd, contDiff_snd⟩ (0, 0)
  simp [OMA.S_mo_258975.poisson, fderiv_fst, fderiv_snd] at q
