import OMAStatements.S_mo_232628

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hb s t θ hθ0 hθ1
  unfold OMA.S_mo_232628.dual
  refine le_csInf (Set.range_nonempty _) ?_
  rintro b ⟨x, rfl⟩
  have h1 : sInf (Set.range (fun x => f x + s * h x)) ≤ f x + s * h x :=
    csInf_le (hb s) ⟨x, rfl⟩
  have h2 : sInf (Set.range (fun x => f x + t * h x)) ≤ f x + t * h x :=
    csInf_le (hb t) ⟨x, rfl⟩
  have h3 : (1 - θ) * sInf (Set.range (fun x => f x + s * h x)) ≤
      (1 - θ) * (f x + s * h x) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : θ * sInf (Set.range (fun x => f x + t * h x)) ≤ θ * (f x + t * h x) :=
    mul_le_mul_of_nonneg_left h2 hθ0
  have h5 : f x + ((1 - θ) * s + θ * t) * h x =
      (1 - θ) * (f x + s * h x) + θ * (f x + t * h x) := by ring
  show (1 - θ) * sInf (Set.range (fun x => f x + s * h x)) +
      θ * sInf (Set.range (fun x => f x + t * h x)) ≤ f x + ((1 - θ) * s + θ * t) * h x
  rw [h5]
  exact add_le_add h3 h4
