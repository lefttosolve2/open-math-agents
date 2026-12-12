import OMAStatements.S_mo_253171
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_253171

theorem OMA.solution : type_of% @OMA.S_mo_253171.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro s t y1 y2
    simp [onFlag, triv1] <;> ring
  · intro s t y
    rcases y with ⟨y0, y1, y2⟩
    constructor
    · intro h
      change 1 * y0 + s * y1 + t * y2 = 0 at h
      have hy : y0 = -(s * y1 + t * y2) := by omega
      subst y0
      rfl
    · intro h
      have hy : y0 = -(s * y1 + t * y2) :=
        congrArg (fun xy : Pt3 × Pt3 => xy.2.x0) h
      subst y0
      simp [onFlag] <;> ring
  · intro u v x1 x2
    simp [onFlag, triv2] <;> ring
  · intro u v x
    rcases x with ⟨x0, x1, x2⟩
    constructor
    · intro h
      change x0 * 1 + x1 * u + x2 * v = 0 at h
      rw [mul_comm x1 u, mul_comm x2 v] at h
      have hx : x0 = -(u * x1 + v * x2) := by omega
      subst x0
      rfl
    · intro h
      have hx : x0 = -(u * x1 + v * x2) :=
        congrArg (fun xy : Pt3 × Pt3 => xy.1.x0) h
      subst x0
      simp [onFlag] <;> ring
  · decide
  · intro p q hp hq
    have hq0 : q = 0 := by simpa [cup3, classA] using hp
    have hp0 : p = 0 := by simpa [cup3, classB] using hq
    exact ⟨hp0, hq0⟩
  · intro u
    constructor <;> simp [cup3, classA, classB] <;> ring
  · rintro ⟨p, q⟩
    have ha : cup3 ⟨p, q⟩ ⟨p, q⟩ classA = q * (2 * p + q) := by
      simp [cup3, classA] <;> ring
    have hb : cup3 ⟨p, q⟩ ⟨p, q⟩ classB = p * (p + 2 * q) := by
      simp [cup3, classB] <;> ring
    rw [ha, hb]
    change (_ ∧ _) ↔ (p = 0 ∧ q = 0)
    simp only [mul_eq_zero]
    omega
