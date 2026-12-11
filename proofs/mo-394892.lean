import OMAStatements.S_mo_394892
import Mathlib

-- Problem: mo-394892
-- Upstream: https://mathoverflow.net/questions/394892
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_394892

open OMA.S_mo_394892 Polynomial

variable {K : Type} [Field K]

noncomputable def realize : S_mo_394892.Poly K → Polynomial K
  | [] => 0
  | a :: p => C a + X * realize p

theorem realize_coeff (p : S_mo_394892.Poly K) (i : ℕ) :
    (realize p).coeff i = polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [realize, polyCoeff]
  | cons a p ih =>
    cases i with
    | zero => simp [realize, polyCoeff]
    | succ i => simp [realize, polyCoeff, coeff_X_mul, ih]

theorem equiv_iff (p q : S_mo_394892.Poly K) :
    polyEquiv p q ↔ realize p = realize q := by
  constructor
  · intro h
    ext i
    rw [realize_coeff, realize_coeff]
    exact h i
  · intro h i
    rw [← realize_coeff, ← realize_coeff, h]

theorem realize_add (p q : S_mo_394892.Poly K) :
    realize (polyAdd p q) = realize p + realize q := by
  induction p generalizing q with
  | nil => simp [polyAdd, realize]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, realize]
    | cons b q =>
      simp only [polyAdd, realize, ih, map_add, mul_add]
      ring

theorem realize_smul (a : K) (p : S_mo_394892.Poly K) :
    realize (polySmul a p) = C a * realize p := by
  induction p with
  | nil => simp [polySmul, realize]
  | cons b p ih =>
    simp only [polySmul, realize, ih, map_mul]
    ring

theorem realize_mul (p q : S_mo_394892.Poly K) :
    realize (polyMul p q) = realize p * realize q := by
  induction p with
  | nil => simp [polyMul, realize]
  | cons a p ih =>
    simp only [polyMul, realize_add, realize_smul, realize, map_zero, zero_add, ih]
    ring

theorem realize_surj (P : Polynomial K) : ∃ p : S_mo_394892.Poly K, realize p = P := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨[a], by simp [realize]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨polyAdd a b, by rw [realize_add, ha, hb]⟩
  | monomial n a h =>
    obtain ⟨p, hp⟩ := h
    refine ⟨0 :: p, ?_⟩
    simp only [realize, map_zero, zero_add, hp]
    rw [pow_succ]
    ring

theorem cusp_iff (p : S_mo_394892.Poly K) : InCuspRing p ↔ (realize p).coeff 1 = 0 := by
  rw [realize_coeff]
  rfl

theorem cusp_add_mul (p q : S_mo_394892.Poly K) (hp : InCuspRing p) (hq : InCuspRing q) :
    InCuspRing (polyAdd p q) ∧ InCuspRing (polyMul p q) := by
  rw [cusp_iff] at hp hq ⊢
  rw [cusp_iff, realize_add, realize_mul, coeff_add, coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, hp, hq]

theorem root_exists (u v : Polynomial K) (h : u^3 = v^2) :
    ∃ w : Polynomial K, w^2 = u ∧ w^3 = v := by
  by_cases hu : u = 0
  · have hv : v = 0 := by
      have : v^2 = 0 := by rw [← h, hu]; simp
      exact by_contra fun hv => pow_ne_zero 2 hv this
    exact ⟨0, by simp [hu, hv]⟩
  have hd : u^2 ∣ v^2 := ⟨u, by rw [← h]; ring⟩
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  have he : u^2 * u = u^2 * w^2 := by
    calc
      u^2 * u = u^3 := by ring
      _ = v^2 := h
      _ = u^2 * w^2 := by rw [hw, mul_pow]
  have hw2 : w^2 = u := (mul_left_cancel₀ (pow_ne_zero _ hu) he).symm
  exact ⟨w, hw2, by rw [hw, ← hw2]; ring⟩

theorem cusp_no_iso : ¬ Nonempty (RingIsoToCusp K) := by
  rintro ⟨e⟩
  let a : S_mo_394892.Poly K := [0, 0, 1]
  let b : S_mo_394892.Poly K := [0, 0, 0, 1]
  have ha : InCuspRing a := by simp [a, InCuspRing, polyCoeff]
  have hb : InCuspRing b := by simp [b, InCuspRing, polyCoeff]
  have ra : realize a = X^2 := by simp [a, realize]; ring
  have rb : realize b = X^3 := by simp [b, realize]; ring
  let u := e.invFun a
  let v := e.invFun b
  have eu : realize (e.toFun u) = X^2 := ((equiv_iff _ _).mp (e.right_inv a ha)).trans ra
  have ev : realize (e.toFun v) = X^3 := ((equiv_iff _ _).mp (e.right_inv b hb)).trans rb
  have em (p q : S_mo_394892.Poly K) :
      realize (e.toFun (polyMul p q)) = realize (e.toFun p) * realize (e.toFun q) := by
    rw [← realize_mul]
    exact (equiv_iff _ _).mp (e.map_mul p q)
  have inj (p q : S_mo_394892.Poly K) (h : realize (e.toFun p) = realize (e.toFun q)) :
      realize p = realize q := by
    have hh := e.inv_equiv _ _ ((equiv_iff _ _).mpr h)
    exact ((equiv_iff _ _).mp (e.left_inv p)).symm.trans
      (((equiv_iff _ _).mp hh).trans ((equiv_iff _ _).mp (e.left_inv q)))
  have h : realize u ^ 3 = realize v ^ 2 := by
    have hh := inj (polyMul (polyMul u u) u) (polyMul v v) (by rw [em, em, em, eu, ev]; ring)
    rw [realize_mul, realize_mul, realize_mul] at hh
    convert hh using 1 <;> ring
  obtain ⟨W, hW2, hW3⟩ := root_exists _ _ h
  obtain ⟨w, hw⟩ := realize_surj W
  have h2 : realize (e.toFun w)^2 = X^2 := by
    have hh : realize (polyMul w w) = realize u := by rw [realize_mul, hw, ← pow_two, hW2]
    have hm := (equiv_iff _ _).mp (e.map_equiv _ _ ((equiv_iff _ _).mpr hh))
    rw [em, eu] at hm
    simpa [pow_two] using hm
  have h3 : realize (e.toFun w)^3 = X^3 := by
    have hh : realize (polyMul (polyMul w w) w) = realize v := by
      rw [realize_mul, realize_mul, hw, ← pow_two, ← pow_succ, hW3]
    have hm := (equiv_iff _ _).mp (e.map_equiv _ _ ((equiv_iff _ _).mpr hh))
    rw [em, em, ev] at hm
    simpa [pow_succ] using hm
  have hX : realize (e.toFun w) = (X : Polynomial K) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero)
    calc
      X^2 * realize (e.toFun w) = realize (e.toFun w)^3 := by rw [← h2]; ring
      _ = X^3 := h3
      _ = X^2 * X := by ring
  have hc := (cusp_iff _).mp (e.to_mem w)
  rw [hX, coeff_X_one] at hc
  exact one_ne_zero hc

end OMA.Aux_mo_394892

theorem OMA.solution : type_of% @OMA.S_mo_394892.main := by
  classical
  open OMA.S_mo_394892 OMA.Aux_mo_394892 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K inst
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, v, w⟩
      simp [fX, gY, pX, pY, OnQuadricCone, mul_left_comm, mul_comm]
    · rintro ⟨x, v, w⟩ hx
      change x ≠ 0 at hx
      simp only [fX, gY, flopXY, flopYX, Prod.mk.injEq, true_and]
      repeat' constructor <;> field_simp <;> simp
    · rintro ⟨x, v, w⟩ ⟨a, b, c⟩ h hEq
      simp only [fX, Prod.mk.injEq] at hEq
      obtain ⟨rfl, h1, h2, rfl⟩ := hEq
      have hv : v = b := by
        rcases h with hx | hw
        · exact mul_left_cancel₀ hx h2
        · exact mul_left_cancel₀ hw h1
      subst b
      rfl
    · rintro ⟨x, z, t⟩ ⟨a, b, c⟩ h hEq
      simp only [gY, Prod.mk.injEq] at hEq
      obtain ⟨rfl, h1, rfl, h2⟩ := hEq
      have ht : t = c := by
        rcases h with hx | hz
        · exact mul_left_cancel₀ hx h2
        · exact mul_left_cancel₀ hz h1
      subst c
      rfl
    · intro v
      simp [fX]
    · intro t
      simp [gY]
  · intro K inst deq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro τ
      simp [pX, pY, curveW, curveX, curveY]
    · intro τ hτ
      simp [flopXY, curveX, curveY]
    · intro a b h
      simp only [curveX, fX, zero_mul, Prod.mk.injEq, true_and, and_true] at h
      obtain ⟨h2, h3⟩ := h
      by_cases ha : a = 0
      · subst a
        simp at h2
        exact h2.symm
      · apply mul_left_cancel₀ (mul_ne_zero ha ha)
        calc
          (a * a) * a = (b * b) * b := h3
          _ = (a * a) * b := by rw [h2]
    · intro a b h
      simp only [curveY, gY, mul_zero, Prod.mk.injEq, true_and, and_true] at h
      obtain ⟨h2, h3⟩ := h
      by_cases ha : a = 0
      · subst a
        simp at h2
        exact h2.symm
      · apply mul_left_cancel₀ (mul_ne_zero ha ha)
        calc
          (a * a) * a = (b * b) * b := h3
          _ = (a * a) * b := by rw [h2]
    · refine ⟨?_, ?_, cusp_add_mul, ?_, ?_, cusp_no_iso⟩
      · rfl
      · rfl
      · simp [InCuspRing, polyX, polyCoeff]
      · simp [InCuspRing, polyX, polyMul, polyAdd, polySmul, polyCoeff]
  · intro K inst
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x1 w1 x2 w2 h
      simpa [fX] using h
    · intro x w hx
      simp [flopXY]
    · intro x t hx
      simp [flopYX]
    · simp [gY, Prod.mk.injEq]
    · rintro ⟨P, h⟩
      have h0 := h 1 0
      cases P with
      | nil => simp [poly2MulX, poly2W, polyCoeff] at h0
      | cons p P =>
        cases P with
        | nil => simp [poly2MulX, poly2W, polyCoeff] at h0
        | cons q P => simp [poly2MulX, poly2W, polyCoeff] at h0
  · intro L inst A AX AY hAX hAY iAX iAY cAX cAY x
    constructor
    · intro hx
      apply cAY
      obtain ⟨p, hp, hlast, hc, he⟩ := iAX x hx
      exact ⟨p, hp, hlast, fun i => hAY _ (hc i), he⟩
    · intro hx
      apply cAX
      obtain ⟨p, hp, hlast, hc, he⟩ := iAY x hx
      exact ⟨p, hp, hlast, fun i => hAX _ (hc i), he⟩
