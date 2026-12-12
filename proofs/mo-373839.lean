-- Upstream: statements/mo-373839.lean (declaration OMA.S_mo_373839.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_373839
import Mathlib

open OMA.S_mo_373839

namespace OMA.P373839

theorem discId (D : Int) (u v : Vec3) :
    binDisc (sliceForm D u v) =
      -27 * D * D * (norm3 D (rev3 (cross3 u v)) * norm3 D (rev3 (cross3 u v))) := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  simp only [binDisc, sliceForm, norm3, rev3, cross3]
  ring

theorem crossLin (p q r s : Int) (u v : Vec3) :
    rev3 (cross3 (linComb3 p u r v) (linComb3 q u s v)) =
      ((p * s - q * r) * (rev3 (cross3 u v)).1, (p * s - q * r) * (rev3 (cross3 u v)).2.1,
        (p * s - q * r) * (rev3 (cross3 u v)).2.2) := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  simp only [rev3, cross3, linComb3, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem normSmul (D k : Int) (w : Vec3) :
    norm3 D (k * w.1, k * w.2.1, k * w.2.2) = k ^ 3 * norm3 D w := by
  obtain ⟨a, b, c⟩ := w
  simp only [norm3]
  ring

theorem evenCube (t : Int) (h : 2 ∣ t * t * t) : 2 ∣ t :=
  Int.prime_two.dvd_of_dvd_pow (n := 3) (by rwa [show t ^ 3 = t * t * t by ring])

theorem desc : ∀ n : Nat, ∀ x y z : Int, x.natAbs + y.natAbs + z.natAbs ≤ n →
    norm3 2 (x, y, z) = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  intro n
  induction n with
  | zero => intro x y z hn _; omega
  | succ n ih =>
    intro x y z hn h
    simp only [norm3] at h
    obtain ⟨a, rfl⟩ := evenCube x ⟨-(y * y * y) - 2 * z * z * z + 3 * x * y * z, by
      linear_combination h⟩
    obtain ⟨b, rfl⟩ := evenCube y ⟨-2 * a * a * a - z * z * z + 3 * a * y * z, by
      apply mul_left_cancel₀ (two_ne_zero : (2 : Int) ≠ 0)
      linear_combination h⟩
    obtain ⟨c, rfl⟩ := evenCube z ⟨-a * a * a - 2 * b * b * b + 3 * a * b * z, by
      apply mul_left_cancel₀ (show (4 : Int) ≠ 0 by norm_num)
      linear_combination h⟩
    have h' : norm3 2 (a, b, c) = 0 := by
      simp only [norm3]
      apply mul_left_cancel₀ (show (8 : Int) ≠ 0 by norm_num)
      linear_combination h
    simp only [Int.natAbs_mul, show (2 : Int).natAbs = 2 from rfl] at hn
    have hb : a.natAbs + b.natAbs + c.natAbs ≤ n := by omega
    obtain ⟨rfl, rfl, rfl⟩ := ih a b c hb h'
    simp

theorem normZero (u : Vec3) : norm3 2 u = 0 ↔ u = (0, 0, 0) := by
  constructor
  · intro h
    obtain ⟨x, y, z⟩ := u
    obtain ⟨rfl, rfl, rfl⟩ := desc _ x y z le_rfl h
    rfl
  · rintro rfl
    rfl

end OMA.P373839

open OMA.P373839 in
theorem OMA.solution : type_of% @OMA.S_mo_373839.main := by
  refine ⟨fun D u v x y => ⟨?_, ?_⟩, fun D u v _ => discId D u v, ⟨normZero, ?_⟩, ?_, ?_⟩
  · obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    simp only [evalCubic, sliceForm, norm3, linComb3]
    ring
  · obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    simp only [norm3, mulRing]
    ring
  · intro A hA
    dsimp only
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩ := A
    refine ⟨fun hm => ?_, ?_⟩
    · have e := (normZero _).1 hm
      simp only [rev3, cross3, Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      have hd : det3 ⟨(a1, a2, a3), (b1, b2, b3), (c1, c2, c3)⟩ = 0 := by
        simp only [det3, cross3]
        linear_combination c1 * e3 + c2 * e2 + c3 * e1
      unfold isGL3Z at hA
      omega
    · rw [discId, discId]
      simp only [norm3, rev3, cross3]
      ring
  · intro D p q r s u v hdet
    dsimp only
    intro _ _
    rw [discId, discId, crossLin, normSmul]
    have hd : (p * s - q * r) ^ 2 = 1 := by
      rcases hdet with h | h <;> rw [h] <;> norm_num
    linear_combination (-27 * D * D * (norm3 D (rev3 (cross3 u v)) * norm3 D (rev3 (cross3 u v))) *
      ((p * s - q * r) ^ 4 + (p * s - q * r) ^ 2 + 1)) * hd
  · refine ⟨rfl, ⟨⟨(1, 0, 0), (0, 0, 1), (0, 1, 0)⟩, Or.inr rfl, rfl, by decide⟩,
      ⟨⟨(0, 1, 0), (0, 0, 1), (1, 0, 0)⟩, Or.inl rfl, rfl, fun x y => ⟨x * x * x + 2 * y * y * y, ?_⟩⟩⟩
    simp only [evalCubic, sliceForm, norm3]
    ring
