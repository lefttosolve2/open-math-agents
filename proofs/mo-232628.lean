import OMAStatements.S_mo_232628

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X inst f h bounded s t θ hθ hθone
  have pointwise (u : ℝ) (x : X) : OMA.S_mo_232628.dual f h u ≤ f x + u * h x :=
    csInf_le (bounded u) (Set.mem_range_self x)
  change _ ≤ sInf (Set.range (fun x : X => f x + ((1 - θ) * s + θ * t) * h x))
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  calc
    _ ≤ (1 - θ) * (f x + s * h x) + θ * (f x + t * h x) :=
      add_le_add (mul_le_mul_of_nonneg_left (pointwise s x) (sub_nonneg.mpr hθone))
        (mul_le_mul_of_nonneg_left (pointwise t x) hθ)
    _ = f x + ((1 - θ) * s + θ * t) * h x := by ring
