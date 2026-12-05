import OMAStatements.S_mo_462627

/-!
# Disproof for mo-462627 (over-broad formalization)

`stableArrows G` is the finitary wreath product of `G` with the finitary symmetric group
on `ℕ`, which is never abelian, while `Abelianization G` is always commutative. So the two
groups cannot be isomorphic. (Presumably degree-one homology, i.e. the abelianization of
`stableArrows G`, was intended; as written the statement is false.)

Concretely take `G = Unit`. The transpositions `σ = ((0,()) (1,()))` and
`τ = ((1,()) (2,()))` of `ℕ × Unit` lie in `stableArrows Unit` (they are trivially
equivariant and fix every index `≥ 3`). If `e : stableArrows Unit ≃* Abelianization Unit`,
then `e (σ * τ) = e σ * e τ = e τ * e σ = e (τ * σ)`, so `σ * τ = τ * σ`. But
`(σ * τ) (0,()) = (1,())` and `(τ * σ) (0,()) = (2,())`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462627.main) := by
  intro h
  obtain ⟨e⟩ := h Unit
  have mem : ∀ a b : ℕ,
      Equiv.swap (a, ()) (b, ()) ∈ OMA.S_mo_462627.stableArrows Unit := by
    intro a b
    refine ⟨fun i g k => ?_, a + b + 1, fun i hi g => ?_⟩
    · cases g
      cases k
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · cases g
      have ha : (i, ()) ≠ (a, ()) := fun hc => by
        have := congrArg Prod.fst hc
        simp only at this
        omega
      have hb : (i, ()) ≠ (b, ()) := fun hc => by
        have := congrArg Prod.fst hc
        simp only at this
        omega
      exact Equiv.swap_apply_of_ne_of_ne ha hb
  let σ : OMA.S_mo_462627.stableArrows Unit := ⟨_, mem 0 1⟩
  let τ : OMA.S_mo_462627.stableArrows Unit := ⟨_, mem 1 2⟩
  have hc : σ * τ = τ * σ := e.injective (by rw [map_mul, map_mul, mul_comm])
  have := congrArg
    (fun p : OMA.S_mo_462627.stableArrows Unit => (p : Equiv.Perm (ℕ × Unit)) (0, ())) hc
  simp [σ, τ, Equiv.swap_apply_def] at this
