import OMAStatements.S_mo_225030
import Mathlib

-- Problem: mo-225030
-- Upstream: https://mathoverflow.net/questions/225030
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_225030

open Polynomial OMA.S_mo_225030

variable {R : Type} [CommRing R]

lemma detRow_scale (x y : Bool → R) (a b : R) :
    detRow (fun k => a * x k) (fun k => b * y k) =
      a * b * detRow x y := by
  unfold detRow
  ring

lemma detRow_zero_iff_scalar (x : Bool → R) (j : Bool) (t : R) :
    detRow x (row j t) = 0 ↔ ∃ c : R, ∀ k, x k = c * row j t k := by
  constructor
  · intro h
    refine ⟨x j, ?_⟩
    cases j <;> intro k <;> cases k <;> simp [detRow, row, sub_eq_zero] at h ⊢
    · exact h.symm
    · exact h
  · rintro ⟨c, hc⟩
    unfold detRow
    rw [hc false, hc true]
    ring

lemma chart_factor (i j : Bool) (s t : R) :
    (detRow (row i s) (row j t) = 0 ↔
      ∃ c : R, ∀ v : Bool → R, q (row i s) v = c * q (row j t) v) ∧
    (detRow (row i s) (row j t) = 0 ↔
      ∃ c : Rˣ, change (row j t) (row i s) c) := by
  rw [detRow_zero_iff_scalar]
  constructor
  · constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, fun v => ?_⟩
      unfold q
      rw [hc false, hc true]
      ring
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      intro k
      cases k
      · simpa [q, row] using hc (row false (0 : R))
      · simpa [q, row] using hc (row true (0 : R))
  · constructor
    · rintro ⟨c, hc⟩
      have h : c * row j t i = 1 := by simpa [row] using (hc i).symm
      exact ⟨⟨c, row j t i, h, (mul_comm _ _).trans h⟩, hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, hc⟩

lemma change_iff_pivots (i k : Bool) (s t : R) (a : Rˣ) :
    change (row i s) (row k t) a ↔
      row k t i = (a : R) ∧ row i s k = (↑a⁻¹ : R) ∧ (i = k → s = t) := by
  constructor
  · intro h
    have hi : row k t i = (a : R) := by simpa [row] using h i
    have hk : (1 : R) = (a : R) * row i s k := by simpa [row] using h k
    refine ⟨hi, ?_, ?_⟩
    · rw [← one_mul (row i s k), ← a.inv_mul, mul_assoc, ← hk, mul_one]
    · rintro rfl
      have ha : (a : R) = 1 := by simpa [row] using hi.symm
      cases i
      · simpa [row, ha] using (h true).symm
      · simpa [row, ha] using (h false).symm
  · rintro ⟨hi, hk, hst⟩ l
    by_cases hik : i = k
    · subst k
      have ha : (a : R) = 1 := by simpa [row] using hi.symm
      rw [ha, one_mul, hst rfl]
    · by_cases hli : l = i
      · subst l
        simpa [row] using hi
      · have hlk : l = k := by cases l <;> cases i <;> cases k <;> simp_all
        subst l
        rw [hk, a.mul_inv]
        simp [row]

lemma associated_iff_of_value_one
    (f : (Bool → ℂ) → (Bool → ℂ) → ℂ) (L M : Transition)
    (hM : associated f M) (x y : Bool → ℂ) (hxy : f x y = 1) :
    associated f L ↔ L = M := by
  constructor
  · intro hL
    funext a b
    simpa [hxy] using (hL x y a b).symm.trans (hM x y a b)
  · rintro rfl
    exact hM

lemma plane_unit_constant (u : Planeˣ) :
    ∃ c : ℂ, c ≠ 0 ∧ (u : Plane) = C (C c) := by
  obtain ⟨p, hp, houter⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨c, hc, hinner⟩ := Polynomial.isUnit_iff.mp hp
  exact ⟨c, hc.ne_zero, houter.symm.trans (congrArg C hinner.symm)⟩

lemma incompatible_on_second_chart (L M : Transition)
    (hL : ∀ b : ℂˣ, L 1 b = (b : ℂ)) (hM : ∀ b : ℂˣ, M 1 b = 1) :
    ¬ compatible L M := by
  rintro ⟨u, hu⟩
  obtain ⟨c, _, hc⟩ := plane_unit_constant (u false false)
  obtain ⟨d, hd, he⟩ := plane_unit_constant (u false true)
  have hx : change (row false (0 : ℂ)) (row false 0) 1 := by
    intro k
    simp
  have transition (b : ℂˣ) (hb : (b : ℂ) * (b : ℂ) = 1) :
      d * (b : ℂ) = c := by
    have hy : change (row false (b : ℂ)) (row true (b : ℂ)) b := by
      intro k
      cases k <;> simp [row, hb]
    simpa [hc, he, hL, hM] using
      hu false false false true 0 (b : ℂ) 0 (b : ℂ) 1 b hx hy
  have h₁ : d = c := by simpa using transition 1 (by simp)
  have h₂ : -d = c := by simpa using transition (-1) (by simp)
  exact hd (by linear_combination (h₁ - h₂) / 2)

end OMA.Aux_mo_225030

open Polynomial OMA.S_mo_225030 OMA.Aux_mo_225030 in
theorem OMA.solution : type_of% @OMA.S_mo_225030.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ j t
    refine ⟨?_, fun i s => chart_factor i j s t⟩
    intro z
    refine ⟨fun k => if k = j then C z else 0, ?_⟩
    cases j <;> simp [directImage, q, row]
  · intro R _ x x' y y' a b hx hy
    refine ⟨?_, hx true, hy true, ?_⟩
    · intro v
      unfold directImage q
      rw [hy false, hy true]
      ring
    · have hxx : x' = fun k => (a : R) * x k := funext hx
      have hyy : y' = fun k => (b : R) * y k := funext hy
      rw [hxx, hyy, detRow_scale]
  · intro i j
    refine ⟨?_, ?_, ?_⟩
    · cases i <;> simp [row]
    · cases j <;> simp [row]
    · intro h
      have he := congrArg (fun p : Plane => p.eval 0) h
      cases i <;> cases j <;> simp [detRow, row] at he
  · intro R _ i k s t a
    exact change_iff_pivots i k s t a
  · intro R _ x
    simp [detRow, row]
  · intro R _ y v w p
    constructor
    · simp [directImage, q, mul_add]
      ring
    · simp only [directImage, q, eval_mul]
      ring
  · intro L
    refine ⟨?_, ?_, ?_⟩
    · refine associated_iff_of_value_one detRow L (tensor first second) ?_
        (row false 0) (row true 0) ?_
      · intro x y a b
        exact detRow_scale x y a b
      · simp [detRow, row]
    · refine associated_iff_of_value_one _ L first ?_ (row true 0) (row false 0) ?_
      · intro x y a b
        rfl
      · simp [row]
    · refine associated_iff_of_value_one _ L second ?_ (row false 0) (row true 0) ?_
      · intro x y a b
        rfl
      · simp [row]
  · apply incompatible_on_second_chart
    · intro b
      simp [tensor, first, second]
    · intro b
      simp [first]
  · apply incompatible_on_second_chart
    · intro b
      rfl
    · intro b
      rfl
