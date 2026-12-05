import OMAStatements.S_mo_354302
import Mathlib

open scoped BigOperators
open OMA.S_mo_354302

 theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  let f : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  refine ⟨⟨f, ?_, ?_⟩, ?_⟩
  · intro K _
    simp only [f, MvPolynomial.map_X]
    exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).2 MvPolynomial.X_prime
  · intro p hp
    have hm (x : Fin 2 → ZMod p) : x ∈ points p f ↔ x 0 = 0 := by simp [f, points]
    let e : points p f ≃ ZMod p := {
      toFun := fun x => x.val 1
      invFun := fun y => ⟨![0,y], (hm _).2 rfl⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        fin_cases i
        · exact ((hm _).1 x.property).symm
        · rfl
      right_inv := fun _ => rfl }
    have h0 : project p f 0 = {0} := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (hm _).1 hx
      · rintro (rfl : y = 0)
        exact ⟨![0,0], (hm _).2 rfl,rfl⟩
    have h1 : project p f 1 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      exact ⟨![0,y], (hm _).2 rfl,rfl⟩
    rw [h0,h1]
    exact ⟨(Nat.card_congr e).trans (Nat.card_zmod p), Nat.card_unique, (Nat.card_congr (Equiv.Set.univ _)).trans (Nat.card_zmod p)⟩
  · intro n K _ S
    classical
    let g : S → (i : Fin n) → ((fun x => x i) '' S) := fun x i => ⟨x.1 i, ⟨x.1, x.2, rfl⟩⟩
    have hg : Function.Injective g := by
      intro x y h
      apply Subtype.ext
      funext i
      have hi := congr_fun h i
      exact congrArg Subtype.val hi
    have hc := Nat.card_le_card_of_injective g hg
    rw [Nat.card_pi] at hc
    simpa using hc
