import OMAStatements.S_mo_53360
theorem OMA.solution : type_of% @OMA.S_mo_53360.main := by
  intro H _ _ _ C ev D P E cC ce cD cP cE ci ec dc prod dp ep pd unit ee de opp
  let L (g : H) := D g * Ring.inverse g
  have recover (g : H) (hg : IsUnit g) : C (ev g) * E (L g) = g := by
    have ode : L g * g = D g := Ring.inverse_mul_cancel_right _ _ hg
    have const : D (g * E (-L g)) = 0 := by
      rw [prod, de, ← ode]
      ring
    have p0 : P 0 = 0 := by simpa using pd 0
    have id := pd (g * E (-L g))
    rw [const, p0, map_mul, ee, mul_one] at id
    rw [← sub_eq_zero.mp id.symm, mul_assoc, opp, mul_one]
  let A := {f : H // IsUnit (D f)}
  let B := ℂ × {b : ℂ // b ≠ 0} × H
  let F : A → B := fun f =>
    (ev f.val, ⟨ev (D f.val), (f.property.map ev).ne_zero⟩, L (D f.val))
  let v : B → H := fun y => C y.2.1.val * E y.2.2
  have dv (y : B) : D (C y.1 + P (v y)) = v y := by rw [map_add, dc, dp, zero_add]
  have uv (y : B) : IsUnit (v y) :=
    ((isUnit_iff_ne_zero.mpr y.2.1.property).map C).mul (unit _)
  let R : B → A := fun y => ⟨C y.1 + P (v y), by rw [dv]; exact uv y⟩
  have left : Function.LeftInverse R F := by
    intro f
    apply Subtype.ext
    change C (ev f.val) + P (C (ev (D f.val)) * E (L (D f.val))) = f.val
    rw [recover _ f.property, pd, add_sub_cancel]
  have right : Function.RightInverse R F := by
    intro y
    apply Prod.ext
    · change ev (C y.1 + P (v y)) = y.1
      rw [map_add, ec, ep, add_zero]
    apply Prod.ext
    · apply Subtype.ext
      change ev (D (C y.1 + P (v y))) = y.2.1.val
      rw [dv]
      simp only [v, map_mul, ec, ee, mul_one]
    · change L (D (C y.1 + P (v y))) = y.2.2
      rw [dv]
      symm
      apply (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (uv y)).mpr
      unfold v
      rw [prod, dc, de]
      ring
  have cf : Continuous F := by
    have cdf : Continuous (fun f : A => D f.val) := cD.comp continuous_subtype_val
    exact (ce.comp continuous_subtype_val).prodMk
      (((ce.comp cdf).subtype_mk _).prodMk
        ((cD.comp cdf).mul (ci.comp (cdf.subtype_mk fun f => f.property))))
  have cr : Continuous R := by
    have cv : Continuous v :=
      (cC.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
        (cE.comp (continuous_snd.comp continuous_snd))
    exact ((cC.comp continuous_fst).add (cP.comp cv)).subtype_mk _
  refine ⟨⟨⟨⟨F,R,left,right⟩,cf,cr⟩, fun _ => ⟨rfl,rfl,rfl⟩⟩, ?_⟩
  intro f u line
  by_contra hu
  have h := (IsUnit.map ev (line (-(ev (D f)) / ev (D u)))).ne_zero
  rw [map_add, prod, dc, zero_mul, zero_add, map_add, map_mul, ec, div_mul_cancel₀ _ hu,
    add_neg_cancel] at h
  exact h rfl
