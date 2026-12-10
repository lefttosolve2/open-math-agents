import OMAStatements.S_mo_352563

-- Credit: @para1lel
-- @KenXiao1 uses the separator enlargement in desk note #2222845.

namespace OMA.R_mo_352563_R1

open Set MeasureTheory OMA.S_mo_352563

private theorem separate_pieces {T : Triangle} (p : Packing T) :
    ∃ (f : Plane →L[ℝ] ℝ) (a : ℝ), f ≠ 0 ∧
      p.piece ⊆ f ⁻¹' Iic a ∧ p.motion '' p.piece ⊆ f ⁻¹' Ici a := by
  let D := p.motion '' p.piece
  let G := p.motion.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have hDc : Convex ℝ D := p.convex_piece.affine_image G
  have hDk : IsCompact D := p.compact_piece.image p.motion.continuous
  have hDi : (interior D).Nonempty := by
    change (interior (p.motion.toHomeomorph '' p.piece)).Nonempty
    rw [← p.motion.toHomeomorph.image_interior]
    exact p.hasInterior.image _
  obtain ⟨f, a, hleft, hright⟩ := geometric_hahn_banach_open_open
    p.convex_piece.interior isOpen_interior hDc.interior isOpen_interior p.separate
  have hne : f ≠ 0 := by
    obtain ⟨x, hx⟩ := p.hasInterior
    obtain ⟨y, hy⟩ := hDi
    intro hf
    have hl : (0 : ℝ) < a := by simpa [hf] using hleft x hx
    have hr : a < (0 : ℝ) := by simpa [hf] using hright y hy
    exact (lt_asymm hl hr)
  refine ⟨f, a, hne, ?_, ?_⟩
  · rw [← p.compact_piece.isClosed.closure_eq,
      ← p.convex_piece.closure_interior_eq_closure_of_nonempty_interior p.hasInterior]
    exact closure_minimal (fun x hx => (hleft x hx).le) (isClosed_Iic.preimage f.continuous)
  · change D ⊆ f ⁻¹' Ici a
    rw [← hDk.isClosed.closure_eq, ← hDc.closure_interior_eq_closure_of_nonempty_interior hDi]
    exact closure_minimal (fun x hx => (hright x hx).le) (isClosed_Ici.preimage f.continuous)

private theorem opposite_halfspace_interiors (f : Plane →L[ℝ] ℝ) (hf : f ≠ 0) (a : ℝ)
    {P Q : Set Plane} (hP : P ⊆ f ⁻¹' Iic a) (hQ : Q ⊆ f ⁻¹' Ici a) :
    Disjoint (interior P) (interior Q) := by
  have ho := f.isOpenMap_of_ne_zero hf
  have h₁ : f '' interior P ⊆ Iio a := by
    rw [← interior_Iic]
    exact interior_maximal (image_subset_iff.mpr (interior_subset.trans hP)) (ho _ isOpen_interior)
  have h₂ : f '' interior Q ⊆ Ioi a := by
    rw [← interior_Ici]
    exact interior_maximal (image_subset_iff.mpr (interior_subset.trans hQ)) (ho _ isOpen_interior)
  refine disjoint_left.mpr fun x hx hy => ?_
  have hl : f x < a := h₁ ⟨x, hx, rfl⟩
  have hr : a < f x := h₂ ⟨x, hy, rfl⟩
  exact lt_asymm hl hr

/-- For each fixed motion and separator, only the full feasible intersection needs testing. -/
def H1 : Prop :=
  ∃ (best : (T : Triangle) → Packing T) (worst : Triangle),
    (∀ (T : Triangle) (p : Packing T) (f : Plane →L[ℝ] ℝ) (a : ℝ), f ≠ 0 →
      p.piece = (T.closedInterior ∩ p.motion ⁻¹' T.closedInterior) ∩
        (f ⁻¹' Iic a ∩ p.motion ⁻¹' (f ⁻¹' Ici a)) → coverage p ≤ coverage (best T)) ∧
    (∀ T : Triangle, coverage (best worst) ≤ coverage (best T))

def H2 : Prop := ∀ (T : Triangle) (p : Packing T),
  ∃ q : Packing T, q.motion = p.motion ∧ p.piece ⊆ q.piece ∧ coverage p ≤ coverage q ∧
    ∃ (f : Plane →L[ℝ] ℝ) (a : ℝ), f ≠ 0 ∧
      q.piece = (T.closedInterior ∩ q.motion ⁻¹' T.closedInterior) ∩
        (f ⁻¹' Iic a ∩ q.motion ⁻¹' (f ⁻¹' Ici a))

/-- At fixed motion and separator, completing a packing cannot lower its coverage. -/
theorem separator_completion : H2 := by
  intro T p
  obtain ⟨f, a, hf, hleft, hright⟩ := separate_pieces p
  let g := p.motion
  let G := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  let P := (T.closedInterior ∩ g ⁻¹' T.closedInterior) ∩
    (f ⁻¹' Iic a ∩ g ⁻¹' (f ⁻¹' Ici a))
  have hsub : p.piece ⊆ P := fun x hx =>
    ⟨⟨p.first_inside hx, p.second_inside ⟨x, hx, rfl⟩⟩, ⟨hleft hx, hright ⟨x, hx, rfl⟩⟩⟩
  have hTc : Convex ℝ T.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull _ _
  have hTk := T.isCompact_closedInterior
  have hL : IsClosed (f ⁻¹' Iic a) := isClosed_Iic.preimage f.continuous
  have hR : IsClosed (f ⁻¹' Ici a) := isClosed_Ici.preimage f.continuous
  have hPk : IsCompact P :=
    (hTk.inter_right (hTk.isClosed.preimage g.continuous)).inter_right (hL.inter (hR.preimage g.continuous))
  have hLc : Convex ℝ (f ⁻¹' Iic a) := (convex_Iic a).linear_preimage f.toLinearMap
  have hRc : Convex ℝ (f ⁻¹' Ici a) := (convex_Ici a).linear_preimage f.toLinearMap
  have hPc : Convex ℝ P :=
    (hTc.inter (hTc.affine_preimage G)).inter (hLc.inter (hRc.affine_preimage G))
  let q : Packing T :=
    { piece := P
      motion := g
      compact_piece := hPk
      convex_piece := hPc
      hasInterior := p.hasInterior.mono (interior_mono hsub)
      first_inside := fun _ hx => hx.1.1
      second_inside := by
        rintro y ⟨x, hx, hxy⟩
        rw [← hxy]
        exact hx.1.2
      separate := by
        apply opposite_halfspace_interiors f hf a
        · exact fun _ hx => hx.2.1
        · rintro y ⟨x, hx, hxy⟩
          rw [← hxy]
          exact hx.2.2 }
  refine ⟨q, rfl, hsub, ?_, f, a, hf, rfl⟩
  have hvol : volume (q.piece ∪ q.motion '' q.piece) ≠ ⊤ :=
    (hPk.union (hPk.image g.continuous)).measure_ne_top
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hvol (measure_mono (union_subset_union hsub (image_mono hsub))))
    ENNReal.toReal_nonneg

theorem main : H1 → H2 → type_of% @OMA.S_mo_352563.main := by
  rintro ⟨best, worst, hbest, hworst⟩ hcomplete
  refine ⟨best, worst, ?_, hworst⟩
  intro T p
  obtain ⟨q, _, _, hpq, f, a, hf, hq⟩ := hcomplete T p
  exact hpq.trans (hbest T q f a hf hq)

theorem separator_criterion : (type_of% @OMA.S_mo_352563.main) ↔ H1 := by
  refine ⟨?_, fun h => main h separator_completion⟩
  rintro ⟨best, worst, hbest, hworst⟩
  exact ⟨best, worst, fun T p _ _ _ _ => hbest T p, hworst⟩

end OMA.R_mo_352563_R1
