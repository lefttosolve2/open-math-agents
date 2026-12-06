import OMAStatements.S_mo_237097
import Mathlib

open OMA.S_mo_237097 MvPolynomial

namespace H237097

noncomputable def v0 : SpaceCoords := ((0 : PlaneCoords), (1 : ℂ))

theorem v0_ne : v0 ≠ 0 := by
  intro h
  have := congrArg Prod.snd h
  simp [v0] at this

noncomputable def P0 : Space := Projectivization.mk ℂ v0 v0_ne

theorem rep_eq {v w : SpaceCoords} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw) : ∃ a : ℂ, v = a • w := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).1 h
  exact ⟨a, ha.symm⟩

theorem quad_zero (p : Quadric) : quad p 0 = 0 := by
  simp [quad, xPart, yPart]

theorem P0_mem (p q : Quadric) : P0 ∈ intersection p q := by
  intro v hv hvP
  obtain ⟨a, rfl⟩ := rep_eq hv v0_ne hvP
  have : (a • v0).1 = 0 := by simp [v0]
  rw [this, quad_zero, quad_zero]
  simp

theorem no_drop (Q : Plane) : ¬ dropsLastCoordinate P0 Q := by
  rintro ⟨v, hv, hfst, h1, -⟩
  obtain ⟨a, rfl⟩ := rep_eq hv v0_ne h1
  apply hfst
  simp [v0]

noncomputable def lx (p : Quadric) : MvPolynomial (Fin 4) ℂ :=
  C p.xx * X 0 + C p.xy * X 1 + C p.xz * X 2

noncomputable def ly (p : Quadric) : MvPolynomial (Fin 4) ℂ :=
  C p.yy * X 1 + C p.yz * X 2

noncomputable def D (p q : Quadric) : MvPolynomial (Fin 4) ℂ :=
  (X 3 - lx p) * (X 3 - ly q) - ly p * lx q

theorem lx_hom (p : Quadric) : (lx p).IsHomogeneous 1 := by
  unfold lx
  exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

theorem ly_hom (p : Quadric) : (ly p).IsHomogeneous 1 := by
  unfold ly
  exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

theorem D_hom (p q : Quadric) : (D p q).IsHomogeneous 2 := by
  unfold D
  have h1 : (X 3 - lx p : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := (isHomogeneous_X ℂ 3).sub (lx_hom p)
  have h2 : (X 3 - ly q : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := (isHomogeneous_X ℂ 3).sub (ly_hom q)
  exact (h1.mul h2).sub ((ly_hom p).mul (lx_hom q))

theorem eval_lx (p : Quadric) (v : SpaceCoords) : eval (coordinates v) (lx p) = xPart p v.1 := by
  simp [lx, xPart, coordinates]

theorem eval_ly (p : Quadric) (v : SpaceCoords) : eval (coordinates v) (ly p) = yPart p v.1 := by
  simp [ly, yPart, coordinates]

theorem eval_D (p q : Quadric) (v : SpaceCoords) : eval (coordinates v) (D p q) =
    (v.2 - xPart p v.1) * (v.2 - yPart q v.1) - yPart p v.1 * xPart q v.1 := by
  simp only [D, map_sub, map_mul, eval_lx, eval_ly]
  simp [coordinates]

theorem closed_zeros (g : MvPolynomial (Fin 4) ℂ) (d : ℕ) (hg : g.IsHomogeneous d) :
    @IsClosed Space zariski (projectiveZeros g) := by
  letI : TopologicalSpace Space := zariski
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨g, d, hg, rfl⟩

theorem axis_closed : @IsClosed Space zariski axis :=
  letI : TopologicalSpace Space := zariski
  (closed_zeros _ 1 (isHomogeneous_X ℂ 0)).inter (closed_zeros _ 1 (isHomogeneous_X ℂ 1))

theorem not_axis {P : Space} (hP : P ∉ axis) (v : SpaceCoords) (hv : v ≠ 0)
    (hvP : Projectivization.mk ℂ v hv = P) : v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hP
  constructor
  · intro w hw hwP
    obtain ⟨a, rfl⟩ := rep_eq hw hv (hwP.trans hvP.symm)
    simp [coordinates, h.1]
  · intro w hw hwP
    obtain ⟨a, rfl⟩ := rep_eq hw hv (hwP.trans hvP.symm)
    simp [coordinates, h.2]

end H237097

open H237097 in
theorem OMA.solution : type_of% @OMA.S_mo_237097.main := by
  letI : TopologicalSpace Space := zariski
  intro p q hirr
  refine ⟨?_, ?_⟩
  · intro P hP hdrop
    obtain ⟨v, hv, hfst, h1, h2⟩ := hdrop
    have e3ne : (![0, 0, 1] : PlaneCoords) ≠ 0 := by
      intro h
      have hz := congrFun h 2
      simp at hz
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ v.1 (![0, 0, 1] : PlaneCoords) hfst e3ne).1 h2
    have hv0 : v.1 0 = 0 := by rw [← ha]; simp
    have hv1 : v.1 1 = 0 := by rw [← ha]; simp
    have hv2 : v.1 2 = a := by rw [← ha]; simp
    have ha0 : a ≠ 0 := by
      intro h0
      apply hfst
      rw [← ha, h0, zero_smul]
    obtain ⟨E1, E2⟩ := hP v hv h1
    simp only [quad, xPart, yPart, hv0, hv1, hv2] at E1 E2
    have hpz : p.zz = 0 := by
      have : p.zz * a ^ 2 = 0 := by linear_combination -E1
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) ha0
    have hqz : q.zz = 0 := by
      have : q.zz * a ^ 2 = 0 := by linear_combination -E2
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) ha0
    have hsub : intersection p q ⊆ axis ∪ projectiveZeros (D p q) := by
      intro P' hP'
      by_cases hax : P' ∈ axis
      · exact Or.inl hax
      right
      intro w hw hwP
      have hxy := not_axis hax w hw hwP
      obtain ⟨F1, F2⟩ := hP' w hw hwP
      simp only [quad, hpz, hqz, zero_mul, add_zero] at F1 F2
      rw [eval_D]
      set x := w.1 0
      set y := w.1 1
      set t := w.2
      have hdx : ((t - xPart p w.1) * (t - yPart q w.1) - yPart p w.1 * xPart q w.1) * x = 0 := by
        linear_combination (t - yPart q w.1) * F1 + yPart p w.1 * F2
      have hdy : ((t - xPart p w.1) * (t - yPart q w.1) - yPart p w.1 * xPart q w.1) * y = 0 := by
        linear_combination (t - xPart p w.1) * F2 + xPart q w.1 * F1
      rcases hxy with h | h
      · exact (mul_eq_zero.1 hdx).resolve_right h
      · exact (mul_eq_zero.1 hdy).resolve_right h
    rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hirr.2) axis (projectiveZeros (D p q))
      axis_closed (closed_zeros _ 2 (D_hom p q)) hsub with h | h
    · exact h
    · exfalso
      have := h (P0_mem p q) v0 v0_ne rfl
      rw [eval_D] at this
      simp [v0, xPart, yPart] at this
  · rintro ⟨f, hf⟩
    exact no_drop _ (hf ⟨P0, P0_mem p q⟩)
