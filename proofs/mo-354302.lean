import OMAStatements.S_mo_354302
import Mathlib

/-!
Part A: take f = X 0. Its image over any field is a variable, which is prime, so the ideal it
spans is prime. Its points over ZMod p are the pairs (0, t), in bijection with ZMod p; the first
projection is the singleton 0 and the second is everything.
Part B: S lies in the product of its coordinate projections, whose cardinality is the product.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  refine ⟨⟨MvPolynomial.X 0, ?_, ?_⟩, ?_⟩
  · intro K _
    rw [MvPolynomial.map_X]
    have h : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) := MvPolynomial.X_prime
    exact (Ideal.span_singleton_prime h.ne_zero).2 h
  · intro p _
    have hpts : OMA.S_mo_354302.points p (MvPolynomial.X 0) =
        {x : Fin 2 → ZMod p | x 0 = 0} := by
      ext x
      simp [OMA.S_mo_354302.points]
    have e : ↥({x : Fin 2 → ZMod p | x 0 = 0}) ≃ ZMod p :=
      { toFun := fun x => x.1 1
        invFun := fun t => ⟨![0, t], by simp⟩
        left_inv := fun x => by
          have hx : x.1 0 = 0 := x.2
          apply Subtype.ext
          funext i
          fin_cases i
          exacts [hx.symm, rfl]
        right_inv := fun t => by simp }
    have h0 : OMA.S_mo_354302.project p (MvPolynomial.X 0) 0 = {0} := by
      rw [OMA.S_mo_354302.project, hpts]
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro ht
        rw [Set.mem_singleton_iff] at ht
        subst ht
        exact ⟨![0, 0], by simp, by simp⟩
    have h1 : OMA.S_mo_354302.project p (MvPolynomial.X 0) 1 = Set.univ := by
      rw [OMA.S_mo_354302.project, hpts]
      ext t
      simp only [Set.mem_univ, iff_true]
      exact ⟨![0, t], by simp, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hpts, Nat.card_congr e, Nat.card_zmod]
    · rw [h0, Nat.card_unique]
    · rw [h1, Nat.card_congr (Equiv.Set.univ (ZMod p)), Nat.card_zmod]
  · intro n K _ S
    have hsub : S ⊆ Set.univ.pi (fun i => (fun x : Fin n → K => x i) '' S) :=
      fun x hx i _ => ⟨x, hx, rfl⟩
    calc Nat.card S ≤ Nat.card ↥(Set.univ.pi fun i => (fun x : Fin n → K => x i) '' S) :=
          Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
      _ = ∏ i, Nat.card ((fun x : Fin n → K => x i) '' S) := by
          rw [Nat.card_congr (Equiv.Set.univPi _), Nat.card_pi]
