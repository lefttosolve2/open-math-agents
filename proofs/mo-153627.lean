import OMAStatements.S_mo_153627

/-!
# Proof of OMA.S_mo_153627.main

The graph `{v : Option α → ℕ | p (v ∘ some) = (v none : ℤ)}` is cut out directly without
auxiliary existential variables by the polynomial `q = Poly.map Option.some p - Poly.proj none`,
whose evaluation at `v` equals `p (v ∘ some) - (v none : ℤ)`. Applying `Dioph.of_no_dummies`
concludes the proof.
-/

theorem OMA.solution : type_of% @OMA.S_mo_153627.main := by
  intro α p
  let q : Poly (Option α) := Poly.map Option.some p - Poly.proj none
  have hq : ∀ v : Option α → ℕ, p (v ∘ some) = (v none : ℤ) ↔ q v = 0 := by
    intro v
    change p (v ∘ Option.some) = (v none : ℤ) ↔
      (Poly.map Option.some p) v - (Poly.proj none) v = 0
    simp [sub_eq_zero]
  exact ⟨q, hq, Dioph.of_no_dummies _ q hq⟩
