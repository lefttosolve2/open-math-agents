import OMAStatements.S_mo_354426

open OMA.S_mo_354426 Function

namespace OMA.P_mo_354426

theorem crit : StableSectionCriterion := by
  unfold StableSectionCriterion
  intro G P X _ L R s hL hR hLR hL1 hR1 hs hbij p q
  have hA : ∀ (k g : G) (x : X), ∃ x', R k (R g⁻¹ (L g (s x))) = R g⁻¹ (L g (s x')) := by
    intro k g x
    obtain ⟨x', hx'⟩ := hs (g⁻¹ * k * g) x
    refine ⟨x', ?_⟩
    rw [← hx']
    simp only [hLR, hR]
    congr 1
    group
  have hB : ∀ (k g : G) (y : X), ∃ y',
      L k (R g⁻¹ (L g (s y))) = R (k * g)⁻¹ (L (k * g) (s y')) := by
    intro k g y
    obtain ⟨y', hy'⟩ := hs (g⁻¹ * k * g) y
    refine ⟨y', ?_⟩
    rw [← hy']
    simp only [hLR, hR, hL]
    congr 1
    group
  obtain ⟨⟨g, x⟩, hp⟩ := hbij.2 p
  obtain ⟨⟨g', y⟩, hq⟩ := hbij.2 q
  have hp' : R g⁻¹ (L g (s x)) = p := hp
  have hq' : R g'⁻¹ (L g' (s y)) = q := hq
  obtain ⟨x1, hx1⟩ := hA (g * g'⁻¹)⁻¹ g x
  obtain ⟨y1, hy1⟩ := hB (g * g'⁻¹) g' y
  have hgg : g * g'⁻¹ * g' = g := by group
  rw [hgg] at hy1
  refine ⟨(g, x1, y1), ⟨g * g'⁻¹, ?_, ?_⟩, ?_⟩
  · rw [← hp']; exact hx1
  · rw [← hq']; exact hy1
  · rintro ⟨g2, u, v⟩ ⟨h2, e1, e2⟩
    rw [← hq'] at e2
    obtain ⟨y', hy'⟩ := hB h2 g' y
    rw [hy'] at e2
    have i2 : ((h2 * g', y') : G × X) = (g2, v) := hbij.1 e2
    rw [← hp'] at e1
    obtain ⟨x', hx'⟩ := hA h2⁻¹ g x
    rw [hx'] at e1
    have i1 : ((g, x') : G × X) = (g2, u) := hbij.1 e1
    simp only [Prod.mk.injEq] at i1 i2
    have hh : h2 = g * g'⁻¹ := by rw [i1.1, ← i2.1]; group
    rw [hh] at hx' hy'
    have j1 : ((g, x1) : G × X) = (g, x') := hbij.1 (hx1.symm.trans hx')
    have j2 : ((g, y1) : G × X) = (g * g'⁻¹ * g', y') := hbij.1 (hy1.symm.trans hy')
    simp only [Prod.mk.injEq] at j1 j2
    simp only [Prod.mk.injEq]
    exact ⟨i1.1.symm, i1.2.symm.trans j1.2.symm, i2.2.symm.trans j2.2.symm⟩

theorem qc_surj : Surjective quotientCoordinates := by
  rintro ⟨a, b, c⟩
  exact ⟨((a, c), (0, b)), by simp [quotientCoordinates]⟩

theorem qc_iff : ∀ p q, quotientCoordinates p = quotientCoordinates q ↔
      ∃ g, q = (right p.1 (-g), left g p.2) := by
  rintro ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩
  simp only [quotientCoordinates, right, left, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨q3 - p3, ⟨h1.symm, by linear_combination -h3⟩, by ring, h2.symm⟩
  · rintro ⟨g, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1.symm, h4.symm, by linear_combination -h2 - h3⟩

theorem orig_iso (a b : ℂ) (h : a + b ≠ 0) : IsAnalyticIso (original a b) := by
  have e : original a b = fun p : ℂ × ℂ => (p.1 + a * p.2, b * p.2 + -p.1) := by
    funext p; rfl
  rw [e]
  refine ⟨by fun_prop, fun p => ((b * p.1 - a * p.2) / (a + b), (p.1 + p.2) / (a + b)),
    by fun_prop, ?_, ?_⟩
  · intro p
    refine Prod.ext ?_ ?_
    · show (b * (p.1 + a * p.2) - a * (b * p.2 + -p.1)) / (a + b) = p.1
      rw [div_eq_iff h]; ring
    · show (p.1 + a * p.2 + (b * p.2 + -p.1)) / (a + b) = p.2
      rw [div_eq_iff h]; ring
  · intro p
    refine Prod.ext ?_ ?_
    · show (b * p.1 - a * p.2) / (a + b) + a * ((p.1 + p.2) / (a + b)) = p.1
      field_simp; ring
    · show b * ((p.1 + p.2) / (a + b)) + -((b * p.1 - a * p.2) / (a + b)) = p.2
      field_simp; ring

theorem diag_iso (a b : ℂ) (h : a + b ≠ 0) (hab : a ≠ b) : IsAnalyticIso (diagonal a b) := by
  have hD : (a - b) * (a + b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) h
  have e : diagonal a b = fun p : ℂ × ℂ × ℂ =>
      (p.1 + a * p.2.1, b * p.2.2 + -p.1, b * p.2.1 + a * p.2.2) := by
    funext p; rfl
  rw [e]
  refine ⟨by fun_prop, fun p =>
    (p.1 - a * ((a * (p.1 + p.2.1) - b * p.2.2) / ((a - b) * (a + b))),
     (a * (p.1 + p.2.1) - b * p.2.2) / ((a - b) * (a + b)),
     (a * p.2.2 - b * (p.1 + p.2.1)) / ((a - b) * (a + b))), by fun_prop, ?_, ?_⟩
  · intro p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show p.1 + a * p.2.1 - a * ((a * (p.1 + a * p.2.1 + (b * p.2.2 + -p.1))
          - b * (b * p.2.1 + a * p.2.2)) / ((a - b) * (a + b))) = p.1
      field_simp; ring
    · show (a * (p.1 + a * p.2.1 + (b * p.2.2 + -p.1))
          - b * (b * p.2.1 + a * p.2.2)) / ((a - b) * (a + b)) = p.2.1
      rw [div_eq_iff hD]; ring
    · show (a * (b * p.2.1 + a * p.2.2) - b * (p.1 + a * p.2.1 + (b * p.2.2 + -p.1)))
          / ((a - b) * (a + b)) = p.2.2
      rw [div_eq_iff hD]; ring
  · intro p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show p.1 - a * ((a * (p.1 + p.2.1) - b * p.2.2) / ((a - b) * (a + b)))
          + a * ((a * (p.1 + p.2.1) - b * p.2.2) / ((a - b) * (a + b))) = p.1
      ring
    · show b * ((a * p.2.2 - b * (p.1 + p.2.1)) / ((a - b) * (a + b)))
          + -(p.1 - a * ((a * (p.1 + p.2.1) - b * p.2.2) / ((a - b) * (a + b)))) = p.2.1
      field_simp; ring
    · show b * ((a * (p.1 + p.2.1) - b * p.2.2) / ((a - b) * (a + b)))
          + a * ((a * p.2.2 - b * (p.1 + p.2.1)) / ((a - b) * (a + b))) = p.2.2
      field_simp; ring

theorem diag_not (a : ℂ) : ¬ IsAnalyticIso (diagonal a a) := by
  rintro ⟨_, inv, _, hl, _⟩
  have e : diagonal a a (-a, 1, -1) = diagonal a a 0 := by
    show ((-a + a * 1, a * (-1) + - -a, a * 1 + a * (-1)) : ℂ × ℂ × ℂ)
      = (0 + a * 0, a * 0 + -0, a * 0 + a * 0)
    simp
  have := congrArg (fun p : ℂ × ℂ × ℂ => p.2.1) (hl.injective e)
  simp at this

end OMA.P_mo_354426

theorem OMA.solution : type_of% @OMA.S_mo_354426.main := by
  refine ⟨OMA.P_mo_354426.crit, OMA.P_mo_354426.qc_surj, OMA.P_mo_354426.qc_iff, ?_⟩
  intro a b h
  refine ⟨OMA.P_mo_354426.orig_iso a b h, ⟨?_, OMA.P_mo_354426.diag_iso a b h⟩⟩
  intro hiso hab
  subst hab
  exact OMA.P_mo_354426.diag_not a hiso
