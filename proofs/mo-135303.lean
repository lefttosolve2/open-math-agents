import OMAStatements.S_mo_135303
import Mathlib

-- Problem: mo-135303
-- Upstream: https://mathoverflow.net/questions/135303
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_135303

lemma sub_map {R : Type*} [Ring R] {f : R → R}
    (h : ∀ x y, f (x + y) = f x + f y) (x y : R) :
    f (x - y) = f x - f y := by
  apply eq_sub_of_add_eq
  rw [← h, sub_add_cancel]

end OMA.Aux_mo_135303

open OMA.S_mo_135303 OMA.Aux_mo_135303

theorem OMA.solution : type_of% @OMA.S_mo_135303.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ d σ H a b sa da sb db
    obtain ⟨D, _, S, P, _, E, F, L⟩ := H
    change d b = a * a + a * a at db
    have cube (x y : R) : masseyCube x y = x * y + y * x := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cube, D, L, L b, da, sa, db]
      noncomm_ring
    · rw [cube, masseyTriple, sa]
      noncomm_ring
    · intro c dc
      constructor
      · rw [cube, cube]
        change _ = a * (c - b) + (c - b) * a
        noncomm_ring
      · rw [sub_map D, dc, db]
        exact sub_self _
    · intro w sw
      dsimp only
      have sd : σ (d w) = -d w := by
        have h := E w
        rw [sw] at h
        simpa only [neg_neg] using (congrArg Neg.neg h).symm
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [S, sa, sd, neg_add]
      · rw [D, da, F, add_zero]
      · simp only [two_mul, S, sub_map S, P, sw, sa, sb, sd]
        noncomm_ring
      · change _ = (a + d w) * (a + d w) + (a + d w) * (a + d w)
        simp only [two_mul, D, sub_map D, L, sw, sa, da, db, F]
        noncomm_ring
      · simp only [cube, two_mul, D, sub_map D, L, P, sw, sa, sb, da, db, F]
        noncomm_ring
  · intro R _ d σ H x y z u v dx dy dz du dv
    obtain ⟨D, _, S, P, I, E, _, L⟩ := H
    have sz : σ 0 = 0 := by
      simpa using (S 0 0).symm
    unfold masseyTriple
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sub_map D, L, L u, E, I, dx, sz, dv, du, dz]
      noncomm_ring
    · intro r s dr ds
      refine ⟨?_, ?_, ?_⟩
      · noncomm_ring
      · rw [sub_map D, dr, du, sub_self]
      · rw [sub_map D, ds, dv, sub_self]
    · intro w
      constructor
      · rw [D, du, L, dy, mul_zero, add_zero, add_mul]
      · rw [S, L, E, I, dv]
        noncomm_ring
    · intro _ w
      constructor
      · rw [D, dv, L, E, I, dy, sz, neg_zero, zero_mul, zero_add, mul_add]
      · rw [L, E, I, du, P]
        noncomm_ring
  · intro R _
    constructor
    · intro x y z
      simp only [superComm, show (1 * 2 : ℕ) % 2 = 0 by rfl,
        show (1 * 1 : ℕ) % 2 ≠ 0 by decide, if_true, if_false]
      noncomm_ring
    · intro d σ H x y sx sy
      obtain ⟨D, _, _, _, _, _, _, L⟩ := H
      change d (x * y + y * x) = (d x * y - y * d x) - (x * d y - d y * x)
      rw [D, L, L y, sx, sy]
      noncomm_ring
  · intro R _ d H t u dt
    have power (k : ℕ) : d (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
      induction k with
      | zero => simp [dt]
      | succ k ih =>
        rw [pow_succ t (k + 1), H.2, ih, dt, pow_succ]
        push_cast
        ring
    refine ⟨power, ?_⟩
    intro M _ f hf k
    rw [← map_nsmul, nsmul_eq_mul, ← mul_assoc, ← power, hf]
