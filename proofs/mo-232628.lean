import OMAStatements.S_mo_232628

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h bounded s t θ hθ hθ₁
  unfold OMA.S_mo_232628.dual
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hs : sInf (Set.range (fun y => f y + s * h y)) ≤ f x + s * h x :=
    csInf_le (bounded s) (Set.mem_range_self x)
  have ht : sInf (Set.range (fun y => f y + t * h y)) ≤ f x + t * h x :=
    csInf_le (bounded t) (Set.mem_range_self x)
  calc
    _ ≤ (1 - θ) * (f x + s * h x) + θ * (f x + t * h x) :=
      add_le_add (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hθ₁))
        (mul_le_mul_of_nonneg_left ht hθ)
    _ = _ := by ring
