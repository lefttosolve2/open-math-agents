import OMAStatements.S_mo_232628

/-!
# Proof for MathOverflow 232628

For any nonempty feasible set `X` and functions `f, h : X → ℝ` whose Lagrangian `f x + t * h x`
is bounded below for every `t : ℝ`, `dual f h t = sInf (Set.range fun x => f x + t * h x)` is a
pointwise infimum of affine functions of `t`, hence concave: for `0 ≤ θ ≤ 1`, every `x : X`
satisfies `(1 - θ) * dual f h s + θ * dual f h t ≤ f x + ((1 - θ) * s + θ * t) * h x`, and taking
the infimum over `x` gives `(1 - θ) * dual f h s + θ * dual f h t ≤ dual f h ((1 - θ) * s + θ * t)`.
-/

/-- Proof of `OMA.S_mo_232628.main`: the 1D Lagrangian dual function is concave whenever its
infima are finite. -/
theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hbdd s t θ hθ0 hθ1
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hs : OMA.S_mo_232628.dual f h s ≤ f x + s * h x :=
    csInf_le (hbdd s) ⟨x, rfl⟩
  have ht : OMA.S_mo_232628.dual f h t ≤ f x + t * h x :=
    csInf_le (hbdd t) ⟨x, rfl⟩
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  nlinarith
