-- Upstream: statements/mo-225030.lean (declaration OMA.S_mo_225030.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_225030
import Mathlib

open OMA.S_mo_225030 Polynomial

namespace SB225030

lemma qIff {R : Type} [CommRing R] (x y : Bool → R) :
    (∃ c : R, ∀ v : Bool → R, q x v = c * q y v) ↔
      ∃ c : R, x false = c * y false ∧ x true = c * y true := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, ?_, ?_⟩
    · simpa [q] using h (fun k => if k then 0 else 1)
    · simpa [q] using h (fun k => if k then 1 else 0)
  · rintro ⟨c, h1, h2⟩
    exact ⟨c, fun v => by simp only [q, h1, h2]; ring⟩

@[simp] lemma rff {R : Type} [CommRing R] (s : R) : row false s false = 1 := by simp [row]
@[simp] lemma rft {R : Type} [CommRing R] (s : R) : row false s true = s := by simp [row]
@[simp] lemma rtf {R : Type} [CommRing R] (s : R) : row true s false = s := by simp [row]
@[simp] lemma rtt {R : Type} [CommRing R] (s : R) : row true s true = 1 := by simp [row]

lemma chIff {R : Type} [CommRing R] (x x' : Bool → R) (a : Rˣ) :
    change x x' a ↔ x' false = a * x false ∧ x' true = a * x true := by
  simp [change, Bool.forall_bool]

lemma oneIff {R : Type} [CommRing R] (a : Rˣ) (s : R) : 1 = (a : R) * s ↔ s = ↑a⁻¹ := by
  constructor
  · intro h
    calc s = ↑a⁻¹ * (↑a * s) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑a⁻¹ := by rw [← h, mul_one]
  · rintro rfl
    simp

lemma unitConst (u : Planeˣ) : ∃ z : ℂ, z ≠ 0 ∧ ∀ s t : ℂ,
    ((u : Plane).eval (C s)).eval t = z := by
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨z, hz, hzr⟩ := Polynomial.isUnit_iff.mp hr
  refine ⟨z, hz.ne_zero, fun s t => ?_⟩
  rw [← hru, ← hzr]
  simp

lemma ch1 : change (row false (1 : ℂ)) (row true 1) 1 := by
  intro k; cases k <;> simp [row]

lemma ch2 : change (row false ((1 : ℂ) / 2)) (row true 2) (Units.mk0 2 two_ne_zero) := by
  intro k; cases k <;> simp [row]

lemma notCompat (L M : Transition) (h1 : L 1 1 = M 1 1)
    (h2 : L 1 (Units.mk0 2 two_ne_zero) = 2 * M 1 (Units.mk0 2 two_ne_zero))
    (hM : M 1 (Units.mk0 2 two_ne_zero) = M 1 1) (hM1 : M 1 1 ≠ 0) :
    ¬ compatible L M := by
  rintro ⟨u, hu⟩
  obtain ⟨c, hc0, hc⟩ := unitConst (u true true)
  obtain ⟨d, -, hd⟩ := unitConst (u false false)
  have e1 := hu false false true true 1 1 1 1 1 1 ch1 ch1
  have e2 := hu false false true true 1 (1 / 2) 1 2 1 (Units.mk0 2 two_ne_zero) ch1 ch2
  rw [hc, hd] at e1 e2
  rw [h1] at e1
  rw [h2, hM] at e2
  have : c * M 1 1 = 0 := by linear_combination e2 - e1
  exact hc0 (by simpa [hM1] using this)

end SB225030

open SB225030 in
theorem OMA.solution : type_of% @OMA.S_mo_225030.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ j t
    refine ⟨?_, fun i s => ⟨?_, ?_⟩⟩
    · intro r
      refine ⟨fun k => if k = j then C r else 0, ?_⟩
      cases j <;> simp [directImage, q, row]
    · rw [qIff]
      cases i <;> cases j <;> simp only [detRow, rff, rft, rtf, rtt]
      · constructor
        · intro h; exact ⟨1, by ring, by linear_combination -h⟩
        · rintro ⟨c, h1, h2⟩; linear_combination t * h1 - h2
      · constructor
        · intro h; exact ⟨s, by linear_combination h, by ring⟩
        · rintro ⟨c, h1, h2⟩; linear_combination h1 - t * h2
      · constructor
        · intro h; exact ⟨s, by ring, by linear_combination -h⟩
        · rintro ⟨c, h1, h2⟩; linear_combination t * h1 - h2
      · constructor
        · intro h; exact ⟨1, by linear_combination h, by ring⟩
        · rintro ⟨c, h1, h2⟩; linear_combination h1 - t * h2
    · simp only [chIff]
      cases i <;> cases j <;> simp only [detRow, rff, rft, rtf, rtt]
      · constructor
        · intro h; exact ⟨1, by simp, by simp; linear_combination -h⟩
        · rintro ⟨c, h1, h2⟩; linear_combination t * h1 - h2
      · constructor
        · intro h
          exact ⟨Units.mkOfMulEqOne s t (by linear_combination -h),
            by rw [Units.val_mkOfMulEqOne]; linear_combination h,
            by rw [Units.val_mkOfMulEqOne]; ring⟩
        · rintro ⟨c, h1, h2⟩; linear_combination h1 - t * h2
      · constructor
        · intro h
          exact ⟨Units.mkOfMulEqOne s t (by linear_combination h),
            by rw [Units.val_mkOfMulEqOne]; ring,
            by rw [Units.val_mkOfMulEqOne]; linear_combination -h⟩
        · rintro ⟨c, h1, h2⟩; linear_combination t * h1 - h2
      · constructor
        · intro h; exact ⟨1, by simp; linear_combination h, by simp⟩
        · rintro ⟨c, h1, h2⟩; linear_combination h1 - t * h2
  · intro R _ x x' y y' a b hx hy
    refine ⟨fun v => ?_, hx true, hy true, ?_⟩
    · simp only [directImage, q, hy false, hy true]; ring
    · simp only [detRow, hx false, hx true, hy false, hy true]; ring
  · intro i j
    refine ⟨?_, ?_, ?_⟩
    · cases i <;> simp [row, X_ne_zero]
    · cases j <;> simp [row, X_ne_zero]
    · intro h
      have := congrArg (Polynomial.eval 0) h
      cases i <;> cases j <;> simp [detRow, row, X_ne_zero] at this
  · intro R _ i k s t a
    rw [chIff]
    cases i <;> cases k <;> simp only [rff, rft, rtf, rtt]
    · constructor
      · rintro ⟨h1, h2⟩
        have ha : a = 1 := Units.ext (by simpa using h1.symm)
        subst ha; simp at h2 ⊢; exact h2.symm
      · rintro ⟨h1, -, h3⟩
        have ha : a = 1 := Units.ext h1.symm
        subst ha; simp [(h3 trivial).symm]
    · constructor
      · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1, (oneIff a s).1 h2, by simp⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨by simp [h1], (oneIff a s).2 h2⟩
    · constructor
      · rintro ⟨h1, h2⟩; exact ⟨by simpa using h2, (oneIff a s).1 h1, by simp⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨(oneIff a s).2 h2, by simp [h1]⟩
    · constructor
      · rintro ⟨h2, h1⟩
        have ha : a = 1 := Units.ext (by simpa using h1.symm)
        subst ha; simp at h2 ⊢; exact h2.symm
      · rintro ⟨h1, -, h3⟩
        have ha : a = 1 := Units.ext h1.symm
        subst ha; simp [(h3 trivial).symm]
  · intro R _ x
    simp [detRow, row]
  · intro R _ y v w p
    constructor
    · simp only [directImage, q, Pi.add_apply, eval_add]; ring
    · simp only [directImage, q, eval_mul]; ring
  · intro L
    refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
    · funext a b
      have := h (row false 0) (row true 0) a b
      simp [detRow, row] at this
      simp [tensor, first, second, this]
    · rintro rfl x y a b
      simp only [detRow, tensor, first, second]; ring
    · funext a b
      have := h (fun _ => 1) (fun _ => 1) a b
      simp at this
      simp [first, this]
    · rintro rfl x y a b
      simp [first]
    · funext a b
      have := h (fun _ => 1) (fun _ => 1) a b
      simp at this
      simp [second, this]
    · rintro rfl x y a b
      simp [second]
  · exact notCompat _ _ (by simp [tensor, first, second]) (by simp [tensor, first, second])
      (by simp [first]) (by simp [first])
  · exact notCompat _ _ (by simp [second]) (by simp [second]) rfl one_ne_zero
