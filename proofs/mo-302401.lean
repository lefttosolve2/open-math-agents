import OMAStatements.S_mo_302401

open OMA.S_mo_302401 in
theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  intro x hx0 hxs
  have hb : ∀ s c y : ℝ, c ≤ y → betValue s c y = 1 - (1 + s) * c := by
    intro s c y hcy
    unfold betValue
    rw [max_eq_left (by linarith), min_eq_left hcy]
    ring
  refine ⟨⟨fun h s hs => ?_, fun h s hs => ?_⟩, fun h y hy s hs => ?_⟩
  · have h1 := h s hs
    rw [hb s (x s) (x 0) (hxs s hs).2] at h1
    unfold checkValue at h1
    rw [eq_div_iff (by linarith)]
    linarith
  · rw [hb s (x s) (x 0) (hxs s hs).2, h s hs]
    unfold checkValue
    field_simp
  · have hc : x s ≤ y := le_trans (hxs s hs).2 hy.1
    rw [hb s (x s) y hc, h s hs]
    unfold checkValue
    field_simp
    ring
