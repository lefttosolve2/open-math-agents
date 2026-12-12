import OMAStatements.S_mo_225030

open OMA.S_mo_225030
open Polynomial

namespace OMA.P_mo_225030

private lemma plane_unit_const (u : Planeˣ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s t : ℂ, (((u : Plane).eval (C s)).eval t) = c := by
  have h1 : (u : Plane).natDegree = 0 := by
    have hmul : (u : Plane) * ((u⁻¹ : Planeˣ) : Plane) = 1 := u.mul_inv
    have hu0 : (u : Plane) ≠ 0 := u.ne_zero
    have hv0 : ((u⁻¹ : Planeˣ) : Plane) ≠ 0 := u⁻¹.ne_zero
    have hdeg := Polynomial.natDegree_mul hu0 hv0
    rw [hmul, Polynomial.natDegree_one] at hdeg
    omega
  have hp : (u : Plane) = C ((u : Plane).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h1
  set q : ℂ[X] := (u : Plane).coeff 0
  set r : ℂ[X] := ((u⁻¹ : Planeˣ) : Plane).coeff 0
  have hqr : q * r = 1 := by
    have hmul := congrArg (fun p => p.coeff 0) u.mul_inv
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero] at hmul
    exact hmul
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, zero_mul] at hqr
    exact zero_ne_one hqr
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hqr
    exact zero_ne_one hqr
  have h2 : q.natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul hq0 hr0
    rw [hqr, Polynomial.natDegree_one] at hdeg
    omega
  set c : ℂ := q.coeff 0
  have hq : q = C c := Polynomial.eq_C_of_natDegree_eq_zero h2
  refine ⟨c, ?_, ?_⟩
  · intro hc
    have : q = 0 := by rw [hq, hc, map_zero]
    exact hq0 this
  · intro s t
    rw [hp, hq, Polynomial.eval_C, Polynomial.eval_C]

private lemma not_compatible_of_second {L M : Transition}
    (hL1 : L 1 1 = 1)
    (hL2 : L 1 (Units.mk0 (2 : ℂ) (by norm_num)) = 2)
    (hM1 : M 1 1 = 1)
    (hM2 : M 1 (Units.mk0 (2 : ℂ) (by norm_num)) = 1) :
    ¬ compatible L M := by
  rintro ⟨u, hu⟩
  obtain ⟨c1, hc1, huc1⟩ := plane_unit_const (u false true)
  obtain ⟨c0, _, huc0⟩ := plane_unit_const (u false false)
  have hch_a : change (row false (0 : ℂ)) (row false (0 : ℂ)) 1 := by
    intro k
    cases k <;> simp [row]
  have hch_b1 : change (row false (1 : ℂ)) (row true (1 : ℂ)) 1 := by
    intro k
    cases k <;> simp [row]
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  set b2 : ℂˣ := Units.mk0 (2 : ℂ) h2ne
  have hch_b2 : change (row false ((2 : ℂ)⁻¹)) (row true (2 : ℂ)) b2 := by
    intro k
    cases k <;> simp [row, b2, h2ne]
  have eq1 := hu false false false true 0 1 0 1 1 1 hch_a hch_b1
  have eq2 := hu false false false true 0 ((2 : ℂ)⁻¹) 0 2 1 b2 hch_a hch_b2
  rw [huc1, huc0, hL1, hM1] at eq1
  rw [huc1, huc0, hL2, hM2] at eq2
  apply hc1
  linear_combination eq2 - eq1

end OMA.P_mo_225030

theorem OMA.solution : type_of% @OMA.S_mo_225030.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ j t
    refine ⟨?_, ?_⟩
    · intro r
      refine ⟨fun k => if k = j then C r else 0, ?_⟩
      cases j <;> simp [directImage, q, row]
    · intro i s
      constructor
      · constructor
        · intro hdet
          cases i <;> cases j
          · refine ⟨1, fun v => ?_⟩
            have hst : t = s := by
              have : t - s = 0 := by simpa [detRow, row] using hdet
              exact sub_eq_zero.mp this
            simp [q, row, hst]
          · refine ⟨s, fun v => ?_⟩
            have hst : 1 - s * t = 0 := by simpa [detRow, row] using hdet
            have hst' : s * t = 1 := (sub_eq_zero.mp hst).symm
            simp only [q, row, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
            calc v false + s * v true
                = (s * t) * v false + s * v true := by rw [hst', one_mul]
              _ = s * (t * v false + v true) := by ring
          · refine ⟨s, fun v => ?_⟩
            have hst : s * t - 1 = 0 := by simpa [detRow, row] using hdet
            have hst' : s * t = 1 := sub_eq_zero.mp hst
            simp only [q, row, Bool.true_eq_false, ↓reduceIte, one_mul, mul_one]
            calc s * v false + v true
                = s * v false + (s * t) * v true := by rw [hst', one_mul]
              _ = s * (v false + t * v true) := by ring
          · refine ⟨1, fun v => ?_⟩
            have hst : s = t := by
              have : s - t = 0 := by simpa [detRow, row] using hdet
              exact sub_eq_zero.mp this
            simp [q, row, hst]
        · rintro ⟨c, hc⟩
          have hf := hc (fun k => if k = false then 1 else 0)
          have ht := hc (fun k => if k = true then 1 else 0)
          cases i <;> cases j <;> simp [detRow, q, row] at hf ht ⊢
          · subst hf; rw [ht]; ring
          · subst ht; rw [← hf]; ring
          · subst hf; rw [← ht]; ring
          · subst ht; rw [hf]; ring
      · constructor
        · intro hdet
          cases i <;> cases j
          · refine ⟨1, fun k => ?_⟩
            have hst : t = s := sub_eq_zero.mp (by simpa [detRow, row] using hdet)
            cases k <;> simp [row, hst]
          · have hst : s * t = 1 := (sub_eq_zero.mp (by simpa [detRow, row] using hdet)).symm
            refine ⟨⟨s, t, hst, by rw [mul_comm, hst]⟩, fun k => ?_⟩
            cases k <;> simp [row, hst]
          · have hst : s * t = 1 := sub_eq_zero.mp (by simpa [detRow, row] using hdet)
            refine ⟨⟨s, t, hst, by rw [mul_comm, hst]⟩, fun k => ?_⟩
            cases k <;> simp [row, hst]
          · refine ⟨1, fun k => ?_⟩
            have hst : s = t := sub_eq_zero.mp (by simpa [detRow, row] using hdet)
            cases k <;> simp [row, hst]
        · rintro ⟨c, hc⟩
          have hf := hc false
          have ht := hc true
          cases i <;> cases j <;> simp [detRow, row] at hf ht ⊢
          · rw [ht, ← hf]; ring
          · rw [ht, ← hf]; ring
          · rw [hf, ← ht]; ring
          · rw [hf, ← ht]; ring
  · intro R _ x x' y y' a b hx hy
    refine ⟨?_, hx true, hy true, ?_⟩
    · intro v
      simp only [directImage, q, hy false, hy true]
      ring
    · simp only [detRow, hx false, hx true, hy false, hy true]
      ring
  · intro i j
    refine ⟨?_, ?_, ?_⟩
    · cases i <;> simp [row]
    · cases j <;> simp [row]
    · cases i <;> cases j <;> simp only [detRow, row, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, one_mul, mul_one] <;> intro h
      · have h0 := congrArg (Polynomial.eval 0) h
        simp at h0
      · have h0 := congrArg (Polynomial.eval 0) h
        simp at h0
      · have h0 := congrArg (Polynomial.eval 0) h
        simp at h0
      · have h0 := congrArg (Polynomial.eval 0) h
        simp at h0
  · intro R _ i k s t a
    constructor
    · intro h
      have hf := h false
      have ht := h true
      cases i <;> cases k <;> simp [row] at hf ht ⊢
      · refine ⟨hf, ?_, ?_⟩
        · have : a = 1 := Units.ext hf.symm
          simp [this]
        · rw [← hf, one_mul] at ht
          exact ht.symm
      · refine ⟨hf, ?_⟩
        calc s = (↑a⁻¹ : R) * ((a : R) * s) := by simp
          _ = (↑a⁻¹ : R) * 1 := by rw [← ht]
          _ = (↑a⁻¹ : R) := mul_one _
      · refine ⟨ht, ?_⟩
        calc s = (↑a⁻¹ : R) * ((a : R) * s) := by simp
          _ = (↑a⁻¹ : R) * 1 := by rw [← hf]
          _ = (↑a⁻¹ : R) := mul_one _
      · refine ⟨ht, ?_, ?_⟩
        · have : a = 1 := Units.ext ht.symm
          simp [this]
        · rw [← ht, one_mul] at hf
          exact hf.symm
    · rintro ⟨h1, h2, h3⟩ m
      cases i <;> cases k <;> simp [row] at h1 h2 h3 ⊢
      · cases m <;> simp [row, ← h1, h3]
      · cases m <;> simp [row, h1, h2]
      · cases m <;> simp [row, h1, h2]
      · cases m <;> simp [row, ← h1, h3]
  · intro R _ x
    simp [detRow, row]
  · intro R _ y v w p
    constructor
    · simp only [directImage, q, Pi.add_apply, Polynomial.eval_add]
      ring
    · simp only [directImage, q, Polynomial.eval_mul]
      ring
  · intro L
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        funext a b
        have := h (fun k => if k = false then 1 else 0) (fun k => if k = true then 1 else 0) a b
        simpa [detRow, tensor, first, second] using this.symm
      · rintro rfl x y a b
        simp only [detRow, tensor, first, second]
        ring
    · constructor
      · intro h
        funext a b
        have := h (fun _ => 1) (fun _ => 0) a b
        simpa [first] using this.symm
      · rintro rfl x y a b
        simp [first]
    · constructor
      · intro h
        funext a b
        have := h (fun _ => 0) (fun _ => 1) a b
        simpa [second] using this.symm
      · rintro rfl x y a b
        simp [second]
  · exact OMA.P_mo_225030.not_compatible_of_second
      (by simp [tensor, first, second])
      (by simp [tensor, first, second])
      (by simp [first])
      (by simp [first])
  · exact OMA.P_mo_225030.not_compatible_of_second
      (by simp [second])
      (by simp [second])
      rfl
      rfl
