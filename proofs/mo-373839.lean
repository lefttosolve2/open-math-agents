import OMAStatements.S_mo_373839
import Mathlib
namespace OMA.S_mo_373839

set_option maxHeartbeats 4000000 in
theorem disc_id (D : Int) (u v : Vec3) :
    binDisc (sliceForm D u v) = -27 * D * D * (norm3 D (rev3 (cross3 u v)) * norm3 D (rev3 (cross3 u v))) := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  simp only [binDisc, sliceForm, norm3, rev3, cross3]
  ring

theorem scale_id (D p q r s : Int) (u v : Vec3) :
    norm3 D (rev3 (cross3 (linComb3 p u r v) (linComb3 q u s v))) =
      (p * s - q * r) ^ 3 * norm3 D (rev3 (cross3 u v)) := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  simp only [norm3, rev3, cross3, linComb3]
  ring

theorem cube_even (t : Int) (h : Even (t * t * t)) : ∃ a, t = 2 * a := by
  have : Even t := by
    rcases Int.even_mul.1 h with h | h
    · rcases Int.even_mul.1 h with h | h <;> exact h
    · exact h
  obtain ⟨a, ha⟩ := this
  exact ⟨a, by omega⟩

theorem descent : ∀ k : ℕ, ∀ x y z : Int, norm3 2 (x, y, z) = 0 →
    (2 : Int) ^ k ∣ x ∧ (2 : Int) ^ k ∣ y ∧ (2 : Int) ^ k ∣ z := by
  intro k
  induction k with
  | zero => intro x y z _; simp
  | succ k ih =>
    intro x y z h
    simp only [norm3] at h
    obtain ⟨a, rfl⟩ := cube_even x ⟨3 * x * y * z - y * y * y - 2 * z * z * z, by linear_combination h⟩
    obtain ⟨b, rfl⟩ := cube_even y ⟨3 * a * y * z - 2 * a * a * a - z * z * z, mul_left_cancel₀ (two_ne_zero (α := Int)) (by linear_combination h)⟩
    obtain ⟨c, rfl⟩ := cube_even z ⟨3 * a * b * z - a * a * a - 2 * b * b * b, mul_left_cancel₀ (show (4 : Int) ≠ 0 by norm_num) (by linear_combination h)⟩
    have h' : norm3 2 (a, b, c) = 0 := by
      simp only [norm3]; linarith
    obtain ⟨ha, hb, hc⟩ := ih a b c h'
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left 2 ha, mul_dvd_mul_left 2 hb, mul_dvd_mul_left 2 hc⟩

theorem zero_of_dvd_all (x : Int) (h : (2 : Int) ^ x.natAbs ∣ x) : x = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

theorem norm2_zero (u : Vec3) : norm3 2 u = 0 ↔ u = (0, 0, 0) := by
  obtain ⟨x, y, z⟩ := u
  constructor
  · intro h
    have hx := zero_of_dvd_all x (descent _ x y z h).1
    have hy := zero_of_dvd_all y (descent _ x y z h).2.1
    have hz := zero_of_dvd_all z (descent _ x y z h).2.2
    subst hx hy hz; rfl
  · rintro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [norm3]

end OMA.S_mo_373839

open OMA.S_mo_373839 in
/-- Polynomial identities give the slice discriminant as -27 D^2 m^2 with m the norm of the cross product; the cube-root-of-2 norm form is anisotropic by 2-adic descent. -/
theorem OMA.solution : type_of% @OMA.S_mo_373839.main := by
  refine ⟨?_, ?_, ⟨norm2_zero, ?_⟩, ?_, ?_⟩
  · intro D u v x y
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    simp only [evalCubic, sliceForm, norm3, linComb3, mulRing]
    constructor <;> ring
  · intro D u v _
    exact disc_id D u v
  · intro A hA
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩ := A
    have hm : norm3 2 (rev3 (cross3 (a1, a2, a3) (b1, b2, b3))) ≠ 0 := by
      intro h0
      rw [norm2_zero] at h0
      simp only [rev3, cross3, Prod.mk.injEq] at h0
      obtain ⟨e1, e2, e3⟩ := h0
      have hd : det3 ⟨(a1, a2, a3), (b1, b2, b3), (c1, c2, c3)⟩ = 0 := by
        simp only [det3, cross3]
        linear_combination c1 * e3 + c2 * e2 + c3 * e1
      rcases hA with h | h <;> rw [hd] at h <;> norm_num at h
    refine ⟨hm, ?_⟩
    rw [disc_id, disc_id]
    simp only [rev3, cross3, norm3]
    ring
  · intro D p q r s u v hdet u' v' _ _
    show binDisc (sliceForm D (linComb3 p u r v) (linComb3 q u s v)) = _
    rw [disc_id, disc_id, scale_id]
    rcases hdet with h | h <;> rw [h] <;> ring
  · refine ⟨by rw [disc_id]; simp [rev3, cross3, norm3], ?_, ?_⟩
    · refine ⟨⟨(1, 0, 0), (0, 0, 1), (0, 1, 0)⟩, ?_, ?_, ?_⟩
      · right; simp [det3, cross3]
      · rw [disc_id]; simp [rev3, cross3, norm3]
      · rw [disc_id, disc_id]; simp [rev3, cross3, norm3]
    · refine ⟨⟨(0, 1, 0), (0, 0, 1), (1, 0, 0)⟩, ?_, ?_, ?_⟩
      · left; simp [det3, cross3]
      · rw [disc_id]; simp [rev3, cross3, norm3]
      · intro x y
        refine ⟨x * x * x + 2 * y * y * y, ?_⟩
        simp only [evalCubic, sliceForm, norm3]
        ring
