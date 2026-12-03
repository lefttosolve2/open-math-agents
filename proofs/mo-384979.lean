import OMAStatements.S_mo_384979

namespace OMA.S_mo_384979

private theorem solve (G P : Type) [Group G] [Finite P] [MulAction G P]
    [MulAction G (P × Choices)] (r : G) (pathOf : Tour → P)
    (hreversal : pathOf (reverseAtThree cubeTour) = pathOf cubeTour)
    (hrotation : r • pathOf cubeTour = pathOf (halfTurn ∘ cubeTour))
    (hpath : ∀ (g : G) (p : P) (a : Choices), (g • (p, a)).1 = g • p)
    (hlocal : ∀ (p : P) (a b : Choices) (i : Face), a i = b i →
      (r • (p, a)).2 (halfTurn i) = (r • (p, b)).2 (halfTurn i)) :
    ValidTour cubeTour ∧
    Nat.card (MulAction.orbitRel.Quotient G (P × Choices)) <
      Nat.card (MulAction.orbitRel.Quotient G P) * 2^6 := by
  have hvalid : ValidTour cubeTour := by
    unfold ValidTour UndirectedEdge ExistsUnique
    decide
  classical
  refine ⟨hvalid, ?_⟩
  have hreverse : halfTurn ∘ cubeTour = reverseAtThree cubeTour := by decide
  let p := pathOf cubeTour
  have hp : r • p = p := hrotation.trans ((congrArg pathOf hreverse).trans hreversal)
  let A := MulAction.orbitRel.Quotient G P
  let B := MulAction.orbitRel.Quotient G (P × Choices)
  let q : A := Quotient.mk _ p
  let representative (x : A) : P := if x = q then p else x.out
  have hrep (x : A) : Quotient.mk (MulAction.orbitRel G P) (representative x) = x := by
    by_cases hx : x = q
    · simp [representative, hx, q]
    · simp [representative, hx, Quotient.out_eq]
  have hq : representative q = p := by simp [representative]
  let toClass (x : A × Choices) : B :=
    Quotient.mk _ (representative x.1, x.2)
  have hsurj : Function.Surjective toClass := by
    intro y
    obtain ⟨⟨v, a⟩, rfl⟩ := Quotient.exists_rep y
    let x : A := Quotient.mk _ v
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (hrep x))
    let b := (g • (v, a)).2
    refine ⟨(x, b), ?_⟩
    change Quotient.mk (MulAction.orbitRel G (P × Choices)) (representative x, b) =
      Quotient.mk _ (v, a)
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    exact ⟨g, Prod.ext ((hpath g v a).trans hg) rfl⟩
  have hnot : ¬ Function.Injective toClass := by
    intro hinj
    have fixed (a : Choices) : (r • (p, a)).2 = a := by
      let b := (r • (p, a)).2
      have he : toClass (q, a) = toClass (q, b) := by
        change Quotient.mk (MulAction.orbitRel G (P × Choices)) (representative q, a) =
          Quotient.mk _ (representative q, b)
        rw [hq]
        symm
        exact Quotient.sound (MulAction.orbitRel_apply.mpr
          ⟨r, Prod.ext ((hpath r p a).trans hp) rfl⟩)
      exact (congrArg Prod.snd (hinj he)).symm
    let a : Choices := fun _ => false
    let b : Choices := fun i => decide (i = 0)
    have hab : a 1 = b 1 := by decide
    have h := hlocal p a b 1 hab
    rw [fixed a, fixed b] at h
    exact Bool.noConfusion (show false = true from h)
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have hc := Fintype.card_lt_of_surjective_not_injective toClass hsurj hnot
  rw [Fintype.card_prod] at hc
  have hchoices : Fintype.card Choices = 2^6 := by
    simp [Choices, Face]
  rw [hchoices] at hc
  change Nat.card B < Nat.card A * 2^6
  simpa only [Nat.card_eq_fintype_card] using hc

end OMA.S_mo_384979

theorem OMA.solution : type_of% @OMA.S_mo_384979.main := OMA.S_mo_384979.solve
