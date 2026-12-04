import OMAStatements.S_mo_354302
import Mathlib

open OMA.S_mo_354302 in
theorem mg354302_part1 : ∃ f : MvPolynomial (Fin 2) ℤ,
      (∀ (K : Type) [Field K],
        (Ideal.span {MvPolynomial.map (Int.castRingHom K) f}).IsPrime) ∧
      ∀ p : ℕ, p.Prime →
        Nat.card (points p f) = p ∧ Nat.card (project p f 0) = 1 ∧
          Nat.card (project p f 1) = p := by
  refine ⟨MvPolynomial.X 0, ?_, ?_⟩
  · intro K _
    rw [MvPolynomial.map_X]
    exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).2 MvPolynomial.X_prime
  · intro p hp
    haveI := Fact.mk hp
    have e : points p (MvPolynomial.X 0) ≃ ZMod p :=
      { toFun := fun x => x.1 1
        invFun := fun a => ⟨![0, a], by simp [points]⟩
        left_inv := by
          rintro ⟨x, hx⟩
          simp only [points, Set.mem_setOf_eq, MvPolynomial.map_X, MvPolynomial.eval_X] at hx
          apply Subtype.ext
          funext i
          fin_cases i <;> simp [hx]
        right_inv := fun a => by simp }
    have h0 : project p (MvPolynomial.X 0) 0 = {0} := by
      ext a
      simp only [project, points, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff,
        MvPolynomial.map_X, MvPolynomial.eval_X]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro rfl; exact ⟨0, rfl, rfl⟩
    have h1 : project p (MvPolynomial.X 0) 1 = Set.univ := by
      ext a
      simp only [project, points, Set.mem_image, Set.mem_setOf_eq, MvPolynomial.map_X,
        MvPolynomial.eval_X, Set.mem_univ, iff_true]
      exact ⟨![0, a], rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.card_congr e, Nat.card_zmod]
    · rw [h0]; simp
    · rw [h1, Nat.card_univ, Nat.card_zmod]

theorem mg354302_part2 : ∀ (n : ℕ) (K : Type) [Finite K] (S : Set (Fin n → K)),
      Nat.card S ≤ ∏ i : Fin n, Nat.card ((fun x => x i) '' S) := by
  intro n K _ S
  have hsub : S ⊆ Set.pi Set.univ (fun i => (fun x : Fin n → K => x i) '' S) := by
    intro x hx i _; exact ⟨x, hx, rfl⟩
  calc Nat.card S ≤ Nat.card (Set.pi Set.univ (fun i => (fun x : Fin n → K => x i) '' S)) :=
        Nat.card_mono (Set.toFinite _) hsub
    _ = ∏ i : Fin n, Nat.card ((fun x : Fin n → K => x i) '' S) := by
        rw [Nat.card_congr (Equiv.Set.univPi _), Nat.card_pi]

theorem OMA.solution : type_of% @OMA.S_mo_354302.main :=
  ⟨mg354302_part1, mg354302_part2⟩
