import OMAStatements.S_mo_374033

-- Problem: Is every tricolourable knot chiral?
-- Upstream: formal-conjectures statements/mo-374033.lean:0 (declaration OMA.S_mo_374033.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
No: the square knot (the closure of the 3-braid σ₁³σ₂⁻³, a trefoil summed with its mirror)
is tricolourable and equivalent to its mirror image. The equivalence conjugates by the
half twist Δ = σ₁σ₂σ₁, which exchanges σ₁ and σ₂, using only Artin relations, cancellations
and cyclic shifts.
-/

namespace OMA.MO374033

open OMA.S_mo_374033

/-- σ₁ -/
abbrev A : Letter 3 := (0, true)
/-- σ₁⁻¹ -/
abbrev a : Letter 3 := (0, false)
/-- σ₂ -/
abbrev B : Letter 3 := (1, true)
/-- σ₂⁻¹ -/
abbrev b : Letter 3 := (1, false)

/-- The square knot braid σ₁³σ₂⁻³. -/
abbrev sq : Word 3 := [A, A, A, b, b, b]

theorem art {u v : Word 3} (p q x y : Word 3) (h : Artin 3 x y)
    (hu : u = p ++ x ++ q := by decide) (hv : v = p ++ y ++ q := by decide) :
    ClosedEq u v := by
  subst hu hv
  exact Relation.EqvGen.rel _ _ (Or.inl ⟨p, q, x, y, h, rfl, rfl⟩)

theorem rot {u v : Word 3} (x y : Word 3)
    (hu : u = x ++ y := by decide) (hv : v = y ++ x := by decide) : ClosedEq u v := by
  subst hu hv
  exact Relation.EqvGen.rel _ _ (Or.inr ⟨x, y, rfl, rfl⟩)

theorem tr {u v w : Word 3} (h₁ : ClosedEq u v) (h₂ : ClosedEq v w) : ClosedEq u w :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

theorem sy {u v : Word 3} (h : ClosedEq u v) : ClosedEq v u :=
  Relation.EqvGen.symm _ _ h

theorem braid01 : Artin 3 [A, B, A] [B, A, B] := Artin.braid 0 1 rfl

theorem square_amphichiral : ClosedEq sq (mirror sq) := by
  -- append Δ⁻¹Δ = a b a A B A
  have s1 : ClosedEq sq [A, A, A, b, b, b, a, A] :=
    sy (art [A, A, A, b, b, b, a, A].dropLast.dropLast [] [a, A] [] (Artin.cancel 0 false))
  have s2 : ClosedEq [A, A, A, b, b, b, a, A] [A, A, A, b, b, b, a, b, B, A] :=
    sy (art [A, A, A, b, b, b, a] [A] [b, B] [] (Artin.cancel 1 false))
  have s3 : ClosedEq [A, A, A, b, b, b, a, b, B, A] [A, A, A, b, b, b, a, b, a, A, B, A] :=
    sy (art [A, A, A, b, b, b, a, b] [B, A] [a, A] [] (Artin.cancel 0 false))
  -- rotate Δ to the front
  have s4 : ClosedEq [A, A, A, b, b, b, a, b, a, A, B, A] [A, B, A, A, A, A, b, b, b, a, b, a] :=
    rot [A, A, A, b, b, b, a, b, a] [A, B, A]
  -- Δ σ₁³ = σ₂³ Δ
  have s5 : ClosedEq [A, B, A, A, A, A, b, b, b, a, b, a] [B, A, B, A, A, A, b, b, b, a, b, a] :=
    art [] [A, A, A, b, b, b, a, b, a] _ _ braid01
  have s6 : ClosedEq [B, A, B, A, A, A, b, b, b, a, b, a] [B, B, A, B, A, A, b, b, b, a, b, a] :=
    art [B] [A, A, b, b, b, a, b, a] _ _ braid01
  have s7 : ClosedEq [B, B, A, B, A, A, b, b, b, a, b, a] [B, B, B, A, B, A, b, b, b, a, b, a] :=
    art [B, B] [A, b, b, b, a, b, a] _ _ braid01
  -- Δ σ₂⁻¹ = σ₁⁻¹ Δ, three times
  have t1 : ClosedEq [B, B, B, A, B, A, b, b, b, a, b, a] [B, B, B, a, A, A, B, A, b, b, b, a, b, a] :=
    sy (art [B, B, B] [A, B, A, b, b, b, a, b, a] [a, A] [] (Artin.cancel 0 false))
  have t2 : ClosedEq [B, B, B, a, A, A, B, A, b, b, b, a, b, a] [B, B, B, a, A, B, A, B, b, b, b, a, b, a] :=
    art [B, B, B, a, A] [b, b, b, a, b, a] _ _ braid01
  have t3 : ClosedEq [B, B, B, a, A, B, A, B, b, b, b, a, b, a] [B, B, B, a, A, B, A, b, b, a, b, a] :=
    art [B, B, B, a, A, B, A] [b, b, a, b, a] [B, b] [] (Artin.cancel 1 true)
  have u1 : ClosedEq [B, B, B, a, A, B, A, b, b, a, b, a] [B, B, B, a, a, A, A, B, A, b, b, a, b, a] :=
    sy (art [B, B, B, a] [A, B, A, b, b, a, b, a] [a, A] [] (Artin.cancel 0 false))
  have u2 : ClosedEq [B, B, B, a, a, A, A, B, A, b, b, a, b, a] [B, B, B, a, a, A, B, A, B, b, b, a, b, a] :=
    art [B, B, B, a, a, A] [b, b, a, b, a] _ _ braid01
  have u3 : ClosedEq [B, B, B, a, a, A, B, A, B, b, b, a, b, a] [B, B, B, a, a, A, B, A, b, a, b, a] :=
    art [B, B, B, a, a, A, B, A] [b, a, b, a] [B, b] [] (Artin.cancel 1 true)
  have v1 : ClosedEq [B, B, B, a, a, A, B, A, b, a, b, a] [B, B, B, a, a, a, A, A, B, A, b, a, b, a] :=
    sy (art [B, B, B, a, a] [A, B, A, b, a, b, a] [a, A] [] (Artin.cancel 0 false))
  have v2 : ClosedEq [B, B, B, a, a, a, A, A, B, A, b, a, b, a] [B, B, B, a, a, a, A, B, A, B, b, a, b, a] :=
    art [B, B, B, a, a, a, A] [b, a, b, a] _ _ braid01
  have v3 : ClosedEq [B, B, B, a, a, a, A, B, A, B, b, a, b, a] [B, B, B, a, a, a, A, B, A, a, b, a] :=
    art [B, B, B, a, a, a, A, B, A] [a, b, a] [B, b] [] (Artin.cancel 1 true)
  -- Δ Δ⁻¹ = 1
  have w1 : ClosedEq [B, B, B, a, a, a, A, B, A, a, b, a] [B, B, B, a, a, a, A, B, b, a] :=
    art [B, B, B, a, a, a, A, B] [b, a] [A, a] [] (Artin.cancel 0 true)
  have w2 : ClosedEq [B, B, B, a, a, a, A, B, b, a] [B, B, B, a, a, a, A, a] :=
    art [B, B, B, a, a, a, A] [a] [B, b] [] (Artin.cancel 1 true)
  have w3 : ClosedEq [B, B, B, a, a, a, A, a] [B, B, B, a, a, a] :=
    art [B, B, B, a, a, a] [] [A, a] [] (Artin.cancel 0 true)
  have w4 : ClosedEq [B, B, B, a, a, a] (mirror sq) := rot [B, B, B] [a, a, a]
  exact tr s1 (tr s2 (tr s3 (tr s4 (tr s5 (tr s6 (tr s7 (tr t1 (tr t2 (tr t3 (tr u1 (tr u2
    (tr u3 (tr v1 (tr v2 (tr v3 (tr w1 (tr w2 (tr w3 w4))))))))))))))))))

end OMA.MO374033

open OMA.S_mo_374033 OMA.MO374033 in
theorem OMA.solution : type_of% @OMA.S_mo_374033.main := by
  refine ⟨3, sq, by norm_num, ?_, ⟨![0, 1, 2], by decide, 0, 1, by decide⟩, square_amphichiral⟩
  intro i j
  have h : ∀ i j : Fin 3, ∃ k : Fin 3, (strands sq)^[k.val] i = j := by decide
  obtain ⟨k, hk⟩ := h i j
  exact ⟨k.val, hk⟩
