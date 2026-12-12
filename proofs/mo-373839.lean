import OMAStatements.S_mo_373839
import Mathlib
-- Credit: @pankajarm

namespace OMA.X174w3A
open OMA.S_mo_373839

theorem descent (N : ℕ) : ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs ≤ N →
    x*x*x + 2*y*y*y + 4*z*z*z - 6*x*y*z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  induction N with
  | zero => intro x y z h _; omega
  | succ N ih =>
    intro x y z hN h
    obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' x
    swap
    · exfalso
      have h2 : (2:ℤ) * (4*a*a*a + 6*a*a + 3*a + y*y*y + 2*z*z*z - 6*a*y*z - 3*y*z) + 1 = 0 := by
        linear_combination h
      omega
    obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' y
    swap
    · exfalso
      have h2 : (2:ℤ) * ((2:ℤ) * (2*a*a*a + 4*b*b*b + 6*b*b + 3*b + z*z*z - 6*a*b*z - 3*a*z) + 1) = 0 := by
        linear_combination h
      omega
    obtain ⟨c, rfl | rfl⟩ := Int.even_or_odd' z
    swap
    · exfalso
      have h2 : (4:ℤ) * ((2:ℤ) * (a*a*a + 2*b*b*b + 4*c*c*c + 6*c*c + 3*c - 6*a*b*c - 3*a*b) + 1) = 0 := by
        linear_combination h
      omega
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h0; simp
    · exfalso
      have h3' : (8:ℤ) * (a*a*a + 2*b*b*b + 4*c*c*c - 6*a*b*c) = 0 := by linear_combination h
      have h3 : a*a*a + 2*b*b*b + 4*c*c*c - 6*a*b*c = 0 := by omega
      have := ih a b c (by omega) h3
      exact h0 this

theorem norm2_zero (u : Vec3) : norm3 2 u = 0 ↔ u = (0, 0, 0) := by
  obtain ⟨x, y, z⟩ := u
  constructor
  · intro h
    have h' : x*x*x + 2*y*y*y + 4*z*z*z - 6*x*y*z = 0 := by
      simp only [norm3] at h; linear_combination h
    obtain ⟨rfl, rfl, rfl⟩ := descent _ x y z le_rfl h'
    rfl
  · intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [norm3]

theorem disc_formula (D : ℤ) (u v : Vec3) :
    binDisc (sliceForm D u v) = -27 * D * D * (norm3 D (rev3 (cross3 u v)) * norm3 D (rev3 (cross3 u v))) := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  simp only [binDisc, sliceForm, norm3, rev3, cross3]
  ring

theorem cross_lin (p q r s : ℤ) (u v : Vec3) :
    cross3 (linComb3 p u r v) (linComb3 q u s v) =
      ((p*s - q*r) * (cross3 u v).1, (p*s - q*r) * (cross3 u v).2.1, (p*s - q*r) * (cross3 u v).2.2) := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  simp only [cross3, linComb3, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem norm_smul (D t : ℤ) (w : Vec3) :
    norm3 D (rev3 (t * w.1, t * w.2.1, t * w.2.2)) = t*t*t * norm3 D (rev3 w) := by
  obtain ⟨a, b, c⟩ := w
  simp only [norm3, rev3]; ring

end OMA.X174w3A

open OMA.S_mo_373839 OMA.X174w3A in
theorem OMA.solution : type_of% @OMA.S_mo_373839.main := by
  refine ⟨?_, ?_, ⟨norm2_zero, ?_⟩, ?_, ?_⟩
  · intro D u v x y
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    simp only [evalCubic, sliceForm, norm3, linComb3, mulRing]
    constructor <;> ring
  · intro D u v _
    exact disc_formula D u v
  · intro A hA
    have hne : norm3 2 (rev3 (cross3 A.c1 A.c2)) ≠ 0 := by
      intro h
      rw [norm2_zero] at h
      obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩ := A
      simp only [rev3, cross3, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [isGL3Z, det3, cross3] at hA
      have e : (a1 * (b2 * c3 - b3 * c2) + a2 * (b3 * c1 - b1 * c3) + a3 * (b1 * c2 - b2 * c1)) =
          c1 * (a2 * b3 - a3 * b2) + c2 * (a3 * b1 - a1 * b3) + c3 * (a1 * b2 - a2 * b1) := by ring
      rw [e, h1, h2, h3] at hA
      simp at hA
    refine ⟨hne, ?_⟩
    rw [disc_formula, disc_formula]
    simp only [norm3, rev3, cross3]; ring
  · intro D p q r s u v hdet u' v' _ _
    show binDisc (sliceForm D (linComb3 p u r v) (linComb3 q u s v)) = _
    rw [disc_formula, disc_formula, cross_lin, norm_smul]
    rcases hdet with h | h <;> rw [h] <;> ring
  · refine ⟨by decide, ⟨⟨(1,0,0), (0,0,1), (0,1,0)⟩, by unfold isGL3Z; decide, by decide, by decide⟩,
      ⟨⟨(0,1,0), (0,0,1), (1,0,0)⟩, by unfold isGL3Z; decide, by decide, ?_⟩⟩
    intro x y
    simp only [evalCubic, sliceForm, norm3]
    exact ⟨x*x*x + 2*y*y*y, by ring⟩
