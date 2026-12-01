import OMAStatements.S_mo_224369

-- Problem: "Natural" action of a semidirect product of groups
-- Upstream: formal-conjectures statements/mo-224369.lean:0 (declaration OMA.S_mo_224369.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The relation is `N`-invariant: from the generating pairs,
`m • n • z ~ φ q (m n) • z = φ q m • φ q n • z ~ m • (φ q n • z)`.
Hence `g • (⟦x⟧, y) = (⟦g.left • x⟧, g.right • y)` is well defined, and it is an action because
`(g h).left • x = g.left • (φ g.right h.left • x) ~ g.left • h.left • x`.
The action gives the permutation representation. When `φ = 1` every generating pair is
`(n • z, n • z)`, so the generated equivalence is equality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224369.main := by
  intro N Q X Y _ _ _ _ φ
  set R := OMA.S_mo_224369.generatingPair (X := X) φ with hR
  have gen : ∀ (q : Q) (n : N) (z : X), Relation.EqvGen R (n • z) (φ q n • z) :=
    fun q n z => Relation.EqvGen.rel _ _ ⟨q, n, z, rfl, rfl⟩
  have inv : ∀ (m : N) (x x' : X), Relation.EqvGen R x x' →
      Relation.EqvGen R (m • x) (m • x') := by
    intro m x x' h
    induction h with
    | rel a b hab =>
      obtain ⟨q, n, z, rfl, rfl⟩ := hab
      have h1 := gen q (m * n) z
      have h2 := gen q m (φ q n • z)
      simp only [mul_smul, map_mul] at h1 h2
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let s := OMA.S_mo_224369.quotientRel (X := X) φ
  let act : N ⋊[φ] Q → Quotient s × Y → Quotient s × Y := fun g p =>
    (Quotient.map' (g.left • ·) (fun a b h => inv g.left a b h) p.1, g.right • p.2)
  have act_mk : ∀ g (x : X) (y : Y),
      act g (Quotient.mk _ x, y) = (Quotient.mk _ (g.left • x), g.right • y) := fun _ _ _ => rfl
  have act_one : ∀ p, act 1 p = p := by
    rintro ⟨a, y⟩
    induction a using Quotient.inductionOn with
    | h x => rw [act_mk]; simp
  have act_mul : ∀ g h p, act (g * h) p = act g (act h p) := by
    rintro g h ⟨a, y⟩
    induction a using Quotient.inductionOn with
    | h x =>
      rw [act_mk, act_mk, act_mk, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        mul_smul, mul_smul]
      congr 1
      apply Quotient.sound
      exact inv g.left _ _ (Relation.EqvGen.symm _ _ (gen g.right h.left x))
  let ρ : (N ⋊[φ] Q) →* Equiv.Perm (Quotient s × Y) :=
    { toFun := fun g =>
        { toFun := act g
          invFun := act g⁻¹
          left_inv := fun p => by rw [← act_mul, inv_mul_cancel, act_one]
          right_inv := fun p => by rw [← act_mul, mul_inv_cancel, act_one] }
      map_one' := by ext p : 1; exact act_one p
      map_mul' := fun g h => by ext p : 1; exact act_mul g h p }
  refine ⟨⟨ρ, fun g x y => rfl⟩, ?_⟩
  · intro h1
    apply Setoid.ext
    intro a b
    show Relation.EqvGen R a b ↔ a = b
    constructor
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨q, n, z, rfl, rfl⟩ := hab
        simp [h1]
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact Relation.EqvGen.refl _
