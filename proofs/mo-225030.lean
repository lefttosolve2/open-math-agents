import OMAStatements.S_mo_225030
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.X180w5A

open OMA.S_mo_225030

theorem det_zero_of_prop {R : Type} [CommRing R] (x y : Bool → R) (c : R)
    (h : ∀ k, x k = c * y k) : detRow x y = 0 := by
  simp only [detRow, h]; ring

theorem unit_of_det {R : Type} [CommRing R] (i j : Bool) (s t : R)
    (h : detRow (row i s) (row j t) = 0) :
    ∃ c : Rˣ, change (row j t) (row i s) c := by
  cases i <;> cases j <;> simp [detRow, row] at h
  · refine ⟨1, ?_⟩
    have : s = t := (sub_eq_zero.mp h).symm
    intro k; cases k <;> simp [row, this]
  · have h1 : s * t = 1 := (sub_eq_zero.mp h).symm
    refine ⟨Units.mkOfMulEqOne s t h1, ?_⟩
    intro k; cases k <;> simp [row, h1]
  · have h1 : s * t = 1 := sub_eq_zero.mp h
    refine ⟨Units.mkOfMulEqOne s t h1, ?_⟩
    intro k; cases k <;> simp [row, h1]
  · refine ⟨1, ?_⟩
    have : s = t := sub_eq_zero.mp h
    intro k; cases k <;> simp [row, this]

theorem part1 (R : Type) [CommRing R] (j : Bool) (t : R) :
    Function.Surjective (directImage (row j t)) ∧
      ∀ (i : Bool) (s : R),
        (detRow (row i s) (row j t) = 0 ↔
          ∃ c : R, ∀ v : Bool → R, q (row i s) v = c * q (row j t) v) ∧
        (detRow (row i s) (row j t) = 0 ↔
          ∃ c : Rˣ, change (row j t) (row i s) c) := by
  refine ⟨?_, ?_⟩
  · intro r
    refine ⟨fun k => if k = j then C r else 0, ?_⟩
    cases j <;> simp [directImage, q, row]
  · intro i s
    refine ⟨⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩, ⟨unit_of_det i j s t, fun ⟨c, hc⟩ => ?_⟩⟩
    · obtain ⟨c, hc⟩ := unit_of_det i j s t h
      refine ⟨c, fun v => ?_⟩
      simp only [q, hc false, hc true]; ring
    · apply det_zero_of_prop _ _ c
      intro k
      have := hc (fun m => if m = k then 1 else 0)
      cases k <;> simpa [q] using this
    · exact det_zero_of_prop _ _ c (fun k => hc k)

theorem part2 (R : Type) [CommRing R] (x x' y y' : Bool → R) (a b : Rˣ)
    (ha : change x x' a) (hb : change y y' b) :
    (∀ v, directImage y' v = (b : R) * directImage y v) ∧
      x' true = (a : R) * x true ∧ y' true = (b : R) * y true ∧
      detRow x' y' = (a : R) * (b : R) * detRow x y := by
  refine ⟨fun v => ?_, ha true, hb true, ?_⟩
  · simp only [directImage, q, hb false, hb true]; ring
  · simp only [detRow, ha false, ha true, hb false, hb true]; ring

theorem part3 (i j : Bool) : (row i (X : Plane) true ≠ 0) ∧
      (row j (C (X : ℂ[X]) : Plane) true ≠ 0) ∧
      detRow (row i (X : Plane)) (row j (C (X : ℂ[X]))) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · cases i <;> simp [row, X_ne_zero]
  · cases j <;> simp [row, X_ne_zero]
  · cases i <;> cases j <;> simp only [detRow, row] <;> simp <;> intro h
    · have := congrArg (fun p : Plane => p.coeff 1) h
      simp at this
    · have := congrArg (fun p : Plane => p.coeff 0) h
      simp at this
    · have := congrArg (fun p : Plane => p.coeff 0) h
      simp at this
    · have := congrArg (fun p : Plane => p.coeff 1) h
      simp at this

theorem inv_iff {R : Type} [CommRing R] (a : Rˣ) (s : R) : s = ↑a⁻¹ ↔ (a : R) * s = 1 := by
  constructor
  · rintro rfl; simp
  · intro h
    calc s = (↑a⁻¹ : R) * ((a : R) * s) := by simp
      _ = ↑a⁻¹ := by rw [h, mul_one]

theorem part4 (R : Type) [CommRing R] (i k : Bool) (s t : R) (a : Rˣ) :
    change (row i s) (row k t) a ↔
        row k t i = (a : R) ∧ row i s k = (↑a⁻¹ : R) ∧ (i = k → s = t) := by
  simp only [change]
  constructor
  · intro h
    have h0 := h false
    have h1 := h true
    cases i <;> cases k <;> simp [row] at h0 h1 ⊢
    · have ha : a = 1 := Units.ext h0.symm
      subst ha; simp at h1; exact ⟨by simp, by simp, h1.symm⟩
    · exact ⟨h0, (inv_iff a s).mpr h1.symm⟩
    · exact ⟨h1, (inv_iff a s).mpr h0.symm⟩
    · have ha : a = 1 := Units.ext h1.symm
      subst ha; simp at h0; exact ⟨by simp, by simp, h0.symm⟩
  · rintro ⟨h0, h1, h2⟩ m
    cases i <;> cases k <;> cases m <;> simp [row] at h0 h1 h2 ⊢
    all_goals first | exact h0 | exact h0.symm | exact h2.symm |
      exact ((inv_iff a s).mp h1).symm | (rw [← h0]; simp; done) |
      (rw [← h0, h2]; simp; done) | (rw [← h0]; simp [h2]; done)

theorem part7 (L : Transition) : (associated detRow L ↔ L = tensor first second) ∧
      (associated (fun x _ => x true) L ↔ L = first) ∧
      (associated (fun _ y => y true) L ↔ L = second) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · funext a b
    have := h (fun k => cond k 0 1) (fun k => cond k 1 0) a b
    simp [detRow] at this
    simp [tensor, first, second, this]
  · rintro rfl x y a b; simp only [detRow, tensor, first, second]; ring
  · funext a b
    have := h (fun _ => 1) (fun _ => 1) a b
    simp at this
    simp [first, this]
  · rintro rfl x y a b; simp [first]
  · funext a b
    have := h (fun _ => 1) (fun _ => 1) a b
    simp at this
    simp [second, this]
  · rintro rfl x y a b; simp [second]

theorem unit_const (w : Planeˣ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ s t : ℂ,
    (((w : Plane).eval (C s)).eval t) = c := by
  obtain ⟨r, hr, hrw⟩ := Polynomial.isUnit_iff.mp w.isUnit
  obtain ⟨c, hc, hcr⟩ := Polynomial.isUnit_iff.mp hr
  refine ⟨c, hc.ne_zero, fun s t => ?_⟩
  rw [← hrw, ← hcr]; simp

theorem chg (t : ℂ) (ht : t ≠ 0) :
    change (row false t⁻¹) (row true t) (Units.mk0 t ht) := by
  intro k; cases k <;> simp [row, ht]

theorem chg1 (i : Bool) (s : ℂ) : change (row i s) (row i s) 1 := by
  intro k; simp

theorem not_compat (L M : Transition)
    (hLM : ∀ b : ℂˣ, ∀ c c' : ℂ, c' * L 1 b = M 1 b * c → c' * b = c) :
    ¬ compatible L M := by
  rintro ⟨u, hu⟩
  obtain ⟨c0, h0, hc0⟩ := unit_const (u false false)
  obtain ⟨c1, h1, hc1⟩ := unit_const (u false true)
  have e2 := hLM _ _ _ (hu false false false true 0 2⁻¹ 0 2 1 (Units.mk0 2 (by norm_num))
    (chg1 false 0) (chg 2 (by norm_num)))
  have e3 := hLM _ _ _ (hu false false false true 0 3⁻¹ 0 3 1 (Units.mk0 3 (by norm_num))
    (chg1 false 0) (chg 3 (by norm_num)))
  rw [hc0, hc1] at e2 e3
  simp at e2 e3
  apply h1
  linear_combination e3 - e2

end OMA.X180w5A

open OMA.S_mo_225030 in
theorem OMA.solution : type_of% @OMA.S_mo_225030.main := by
  refine ⟨fun R _ j t => OMA.X180w5A.part1 R j t, fun R _ x x' y y' a b ha hb =>
    OMA.X180w5A.part2 R x x' y y' a b ha hb, OMA.X180w5A.part3,
    fun R _ i k s t a => OMA.X180w5A.part4 R i k s t a, ?_, ?_, OMA.X180w5A.part7, ?_, ?_⟩
  · intro R _ x; simp [detRow, row]
  · intro R _ y v w p
    constructor
    · simp only [directImage, q, Pi.add_apply, eval_add]; ring
    · simp only [directImage, q, eval_mul]; ring
  · apply OMA.X180w5A.not_compat
    intro b c c' h
    simpa [tensor, first, second] using h
  · apply OMA.X180w5A.not_compat
    intro b c c' h
    simpa [second] using h
