import OMAStatements.S_mo_154146
import Mathlib

/-!
At x = 0 the equation gives (1 - A 0) u 0 = 0, so u 0 = 0. For q = 0 the equation at x gives
A x u x = u 0 = 0, so u = 0. For q nonzero, r picks (by choice) a point of each orbit of the
dilation, and a solution is determined by its values at these points, propagated by the step
permutation T, whose first component follows the dilation.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_154146.main := by
  intro q A _ _ _ _ h1 hA
  have h0 : ∀ u : ℝ → OMA.S_mo_154146.Vector, OMA.S_mo_154146.Solutions q A u → u 0 = 0 := by
    intro u hS
    have h := hS 0
    rw [mul_zero] at h
    apply Matrix.eq_zero_of_mulVec_eq_zero h1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← h, sub_self]
  refine ⟨?_, ?_⟩
  · intro hq u
    constructor
    · intro hS
      have hu0 := h0 u hS
      funext x
      by_cases hx : x = 0
      · rw [hx, hu0, Pi.zero_apply]
      · apply Matrix.eq_zero_of_mulVec_eq_zero (hA x hx)
        rw [← hS x, hq, zero_mul, hu0]
    · rintro rfl
      intro x
      simp
  · intro hq d T
    have T1 : ∀ z : OMA.S_mo_154146.NonzeroReal × OMA.S_mo_154146.Vector,
        T z = (d z.1, A (z.1 : ℝ) *ᵥ z.2) := fun _ => rfl
    have Tinv : ∀ z : OMA.S_mo_154146.NonzeroReal × OMA.S_mo_154146.Vector,
        (T⁻¹ z).1 = d⁻¹ z.1 := fun _ => rfl
    have Tfst : ∀ (k : ℤ) (z : OMA.S_mo_154146.NonzeroReal × OMA.S_mo_154146.Vector),
        ((T ^ k) z).1 = (d ^ k) z.1 := by
      intro k
      induction k using Int.induction_on with
      | zero => intro z; simp only [_root_.zpow_zero, Equiv.Perm.one_apply]
      | succ k ih =>
        intro z
        rw [_root_.zpow_add_one, _root_.zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, T1]
      | pred k ih =>
        intro z
        rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Tinv]
    let O : OMA.S_mo_154146.NonzeroReal → Set OMA.S_mo_154146.NonzeroReal :=
      fun x => {y | ∃ k : ℤ, (d ^ k) y = x}
    have hO : ∀ x, O (d x) = O x := by
      intro x
      ext y
      constructor
      · rintro ⟨k, hk⟩
        show ∃ k : ℤ, (d ^ k) y = x
        exact ⟨-1 + k, by
          rw [_root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply, hk]
          exact d.symm_apply_apply x⟩
      · rintro ⟨k, hk⟩
        show ∃ k : ℤ, (d ^ k) y = d x
        exact ⟨1 + k, by rw [_root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply, hk]⟩
    have hmem : ∀ x, x ∈ O x := fun x => show ∃ k : ℤ, (d ^ k) x = x from ⟨0, by simp⟩
    have Nz : Nonempty OMA.S_mo_154146.NonzeroReal := ⟨⟨1, one_ne_zero⟩⟩
    let r : OMA.S_mo_154146.NonzeroReal → OMA.S_mo_154146.NonzeroReal :=
      fun x => Classical.epsilon (fun y => y ∈ O x)
    have hr1 : ∀ x, ∃ k : ℤ, (d ^ k) (r x) = x :=
      fun x => Classical.epsilon_spec (p := fun y => y ∈ O x) ⟨x, hmem x⟩
    have hr2 : ∀ x, r (d x) = r x := by
      intro x
      show Classical.epsilon (fun y => y ∈ O (d x)) = Classical.epsilon (fun y => y ∈ O x)
      rw [hO]
    refine ⟨r, hr1, hr2, ?_⟩
    intro u
    constructor
    · intro hS
      refine ⟨h0 u hS, fun y => u y, ?_⟩
      have TG : ∀ y : OMA.S_mo_154146.NonzeroReal, T (y, u y) = (d y, u (d y)) := by
        intro y
        rw [T1]
        exact Prod.ext rfl (hS y).symm
      have TGk : ∀ (k : ℤ) (y : OMA.S_mo_154146.NonzeroReal),
          (T ^ k) (y, u y) = ((d ^ k) y, u ((d ^ k) y)) := by
        intro k
        induction k using Int.induction_on with
        | zero => intro y; simp only [_root_.zpow_zero, Equiv.Perm.one_apply]
        | succ k ih =>
          intro y
          rw [_root_.zpow_add_one, _root_.zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, TG, ih]
        | pred k ih =>
          intro y
          have hinv : T⁻¹ (y, u y) = (d⁻¹ y, u (d⁻¹ y)) := by
            rw [Equiv.Perm.inv_eq_iff_eq, TG, show d (d⁻¹ y) = y from d.apply_symm_apply y]
          rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, ih]
      intro x k hk
      show u x = ((T ^ k) (r x, u (r x))).2
      rw [TGk, hk]
    · rintro ⟨hu0, b, hb⟩ x
      by_cases hx : x = 0
      · rw [hx, mul_zero, hu0, Matrix.mulVec_zero]
      · obtain ⟨k, hk⟩ := hr1 ⟨x, hx⟩
        have hk' : (d ^ (1 + k)) (r (d ⟨x, hx⟩)) = d ⟨x, hx⟩ := by
          rw [hr2, _root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply, hk]
        have e2 := hb ⟨x, hx⟩ k hk
        have e3 : ((T ^ k) (r ⟨x, hx⟩, b (r ⟨x, hx⟩))).1 = ⟨x, hx⟩ := by
          rw [Tfst]
          exact hk
        calc u (q * x) = u (d ⟨x, hx⟩) := rfl
          _ = ((T ^ (1 + k)) (r (d ⟨x, hx⟩), b (r (d ⟨x, hx⟩)))).2 := hb (d ⟨x, hx⟩) (1 + k) hk'
          _ = (T ((T ^ k) (r ⟨x, hx⟩, b (r ⟨x, hx⟩)))).2 := by
            rw [hr2, _root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply]
          _ = A (((T ^ k) (r ⟨x, hx⟩, b (r ⟨x, hx⟩))).1 : ℝ) *ᵥ
                ((T ^ k) (r ⟨x, hx⟩, b (r ⟨x, hx⟩))).2 := by rw [T1]
          _ = A x *ᵥ u x := by rw [e3, ← e2]
