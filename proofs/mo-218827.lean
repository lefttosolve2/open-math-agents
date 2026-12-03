import OMAStatements.S_mo_218827

namespace OMA.P_mo_218827
open OMA.S_mo_218827

theorem solution : ∀ steps : List (ℤ × ℤ),
    (∀ v ∈ steps, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
    (steps.map (fun v => v.1+v.2)).sum = 0 →
    (steps.length : ℤ) % 2 = 0 := by
  have hmod : ∀ steps : List (ℤ × ℤ),
      (∀ v ∈ steps, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      (steps.map (fun v => v.1 + v.2)).sum % 2 = (steps.length : ℤ) % 2 := by
    intro steps
    induction steps with
    | nil => intro _; simp
    | cons v vs ih =>
      intro hv
      have hv0 := hv v (by simp)
      have hvs := ih (fun w hw => hv w (by simp [hw]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rcases hv0 with rfl | rfl | rfl | rfl <;> omega
  intro steps hv hsum
  have h := hmod steps hv
  rw [hsum] at h
  omega

end OMA.P_mo_218827

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := OMA.P_mo_218827.solution
