import OMAStatements.S_mo_390751

open AffineSubspace EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_390751.main := by
  intro n s hs
  let r := reflection s
  have hr : r * r = 1 := by
    apply AffineIsometryEquiv.ext
    intro p
    exact reflection_involutive s p
  have hri : r⁻¹ = r := by
    calc
      r⁻¹ = r⁻¹ * (r * r) := by rw [hr, mul_one]
      _ = r := by group
  refine ⟨MulAut.conj r, ?_, ?_⟩
  · intro g
    change r * (r * g * r⁻¹) * r⁻¹ = g
    rw [hri]
    calc
      r * (r * g * r) * r = (r * r) * g * (r * r) := by simp [mul_assoc]
      _ = g := by simp [hr]
  intro g
  change r * g * r⁻¹ = g ↔ s.map g.toAffineEquiv.toAffineMap = s
  have hc : r * g * r⁻¹ = g ↔ r * g = g * r := by
    constructor
    · intro h
      simpa [mul_assoc] using congrArg (· * r) h
    · intro h
      rw [h]
      simp [mul_assoc]
  rw [hc]
  constructor
  · intro h
    have hpoint (p : _) : r (g p) = g (r p) :=
      congrArg (fun e : _ ≃ᵃⁱ[ℝ] _ => e p) h
    ext p
    rw [mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      change g q ∈ s
      rw [← reflection_eq_self_iff]
      exact (hpoint q).trans (congrArg g ((reflection_eq_self_iff q).2 hq))
    · intro hp
      refine ⟨g.symm p, ?_, g.apply_symm_apply p⟩
      rw [← reflection_eq_self_iff]
      apply g.injective
      rw [← hpoint, g.apply_symm_apply, (reflection_eq_self_iff p).2 hp]
  · intro h
    apply AffineIsometryEquiv.ext
    intro p
    change r (g p) = g (r p)
    exact (eq_reflection_of_eq_subspace h.symm (g p)).trans
      (reflection_map s g.toAffineIsometry p)
