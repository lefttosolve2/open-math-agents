import OMAStatements.S_mo_357167

open OMA.S_mo_357167

theorem OMA.solution : type_of% @OMA.S_mo_357167.main := by
  intro R _ d A hdd hL
  have key : ∀ x : R, d (d x + A * x) + A * (d x + A * x) = (d A + A * A) * x := by
    intro x
    rw [map_add, hdd, hL, mul_add, add_mul, mul_assoc]
    abel
  refine ⟨key, ?_⟩
  constructor
  · intro h
    have h1 := h 1
    simp only at h1
    rw [key, mul_one] at h1
    exact h1
  · intro h x
    show d (d x + A * x) + A * (d x + A * x) = 0
    rw [key, h, zero_mul]
