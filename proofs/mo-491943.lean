import OMAStatements.S_mo_491943
import Mathlib

/-!
Take f = X 0 and g = X 0: the zero polynomial defines their bisector and has degree 0,
so D 1 1 = 0. Then for f = X 0, g = X 1 the bisector exists (X 0 ^ 2 - X 1 ^ 2), so D would
give a constant polynomial c defining it; the origin lies on the bisector so c = 0, but the
point (1, 0) is not on it, contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_491943.main := by
  rintro ⟨D, hD⟩
  have footx : ∀ p q : OMA.S_mo_491943.Point,
      OMA.S_mo_491943.IsNormalFoot (MvPolynomial.X 0) p q ↔ q 0 = 0 ∧ q 1 = p 1 := by
    intro p q
    unfold OMA.S_mo_491943.IsNormalFoot
    rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      MvPolynomial.eval_X, map_zero, map_one]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have footy : ∀ p r : OMA.S_mo_491943.Point,
      OMA.S_mo_491943.IsNormalFoot (MvPolynomial.X 1) p r ↔ r 1 = 0 ∧ r 0 = p 0 := by
    intro p r
    unfold OMA.S_mo_491943.IsNormalFoot
    rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      MvPolynomial.eval_X, map_zero, map_one]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hb1 : OMA.S_mo_491943.DefinesBisector (MvPolynomial.X 0) (MvPolynomial.X 0) 0 := by
    intro p
    rw [map_zero]
    exact ⟨fun _ => ⟨![0, p 1], ![0, p 1], (footx p _).2 ⟨rfl, rfl⟩, (footx p _).2 ⟨rfl, rfl⟩,
      rfl⟩, fun _ => rfl⟩
  obtain ⟨h, -, hdeg, hmin⟩ := hD _ _ ⟨0, hb1⟩
  have hD11 : D 1 1 = 0 := by
    have := hmin 0 hb1
    rw [MvPolynomial.totalDegree_zero, Nat.le_zero] at this
    rw [MvPolynomial.totalDegree_X] at hdeg
    omega
  have hb2 : OMA.S_mo_491943.DefinesBisector (MvPolynomial.X 0) (MvPolynomial.X 1)
      ((MvPolynomial.X 0 : OMA.S_mo_491943.PlanePoly) ^ 2 - MvPolynomial.X 1 ^ 2) := by
    intro p
    simp only [map_sub, map_pow, MvPolynomial.eval_X]
    constructor
    · intro hp
      refine ⟨![0, p 1], ![p 0, 0], (footx p _).2 ⟨rfl, rfl⟩, (footy p _).2 ⟨rfl, rfl⟩, ?_⟩
      show (p 0 - 0) ^ 2 + (p 1 - p 1) ^ 2 = (p 0 - p 0) ^ 2 + (p 1 - 0) ^ 2
      linear_combination hp
    · rintro ⟨q, r, hq, hr, hd⟩
      rw [footx] at hq
      rw [footy] at hr
      unfold OMA.S_mo_491943.sqDist at hd
      rw [hq.1, hq.2, hr.1, hr.2] at hd
      linear_combination hd
  obtain ⟨h', hB, hdeg2, -⟩ := hD _ _ ⟨_, hb2⟩
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X, hD11,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg2
  have hev : ∀ p, MvPolynomial.eval p h' = h'.coeff 0 := fun p =>
    (congrArg (MvPolynomial.eval p) hdeg2).trans (MvPolynomial.eval_C _)
  have hc : h'.coeff 0 = 0 := by
    rw [← hev ![0, 0], hB]
    exact ⟨![0, 0], ![0, 0], (footx _ _).2 ⟨rfl, rfl⟩, (footy _ _).2 ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨q, r, hq, hr, hd⟩ := (hB ![1, 0]).1 ((hev _).trans hc)
  rw [footx] at hq
  rw [footy] at hr
  unfold OMA.S_mo_491943.sqDist at hd
  rw [hq.1, hq.2, hr.1, hr.2] at hd
  norm_num at hd
