import OMAStatements.S_mo_224369


namespace SemidirectActionAux

open OMA.S_mo_224369
open Relation

variable {N Q X : Type} [Group N] [Group Q] [MulAction N X]
variable (φ : Q →* MulAut N)

private theorem basic (q : Q) (n : N) (x : X) :
    (quotientRel φ).r (n • x) (φ q n • x) :=
  EqvGen.rel _ _ ⟨q, n, x, rfl, rfl⟩

private theorem left_invariant (m : N) {x y : X} (h : (quotientRel φ).r x y) :
    (quotientRel φ).r (m • x) (m • y) := by
  change EqvGen (generatingPair φ) x y at h
  induction h with
  | rel x y h =>
    obtain ⟨q, n, z, rfl, rfl⟩ := h
    have h₁ : (quotientRel φ).r (m • n • z) (φ q m • φ q n • z) := by
      simpa only [map_mul, mul_smul] using basic φ q (m * n) z
    exact (quotientRel φ).trans h₁ ((quotientRel φ).symm (basic φ q m (φ q n • z)))
  | refl x => exact (quotientRel φ).refl _
  | symm _ _ _ ih => exact (quotientRel φ).symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (quotientRel φ).trans ih₁ ih₂

private def actLeft (n : N) : Quotient (quotientRel (X := X) φ) →
    Quotient (quotientRel (X := X) φ) :=
  Quotient.map (n • ·) (fun _ _ h => left_invariant φ n h)

private abbrev productAction {Y : Type} [MulAction Q Y] :
    MulAction (N ⋊[φ] Q) (Quotient (quotientRel (X := X) φ) × Y) where
  smul g z := (actLeft φ g.left z.1, g.right • z.2)
  one_smul z := by
    obtain ⟨x, y⟩ := z
    induction x using Quotient.inductionOn with
    | _ x =>
      change (Quotient.mk _ ((1 : N) • x), (1 : Q) • y) = _
      simp
  mul_smul g h z := by
    obtain ⟨x, y⟩ := z
    induction x using Quotient.inductionOn with
    | _ x =>
      change (Quotient.mk _ ((g.left * φ g.right h.left) • x), (g.right * h.right) • y) =
        (Quotient.mk _ (g.left • (h.left • x)), g.right • (h.right • y))
      rw [mul_smul, mul_smul, Prod.mk.injEq]
      exact ⟨Quotient.sound (left_invariant φ g.left ((quotientRel φ).symm
        (basic φ g.right h.left x))), rfl⟩

theorem result : type_of% @OMA.S_mo_224369.main := by
  intro N Q X Y _ _ _ _ φ
  constructor
  · letI : MulAction (N ⋊[φ] Q) (Quotient (quotientRel (X := X) φ) × Y) := productAction φ
    exact ⟨MulAction.toPermHom _ _, fun _ _ _ => rfl⟩
  · intro h
    subst φ
    apply le_antisymm ?_ bot_le
    apply Setoid.eqvGen_le
    rintro x y ⟨q, n, z, rfl, rfl⟩
    change n • z = (1 : Q →* MulAut N) q n • z
    simp

end SemidirectActionAux

theorem OMA.solution : type_of% @OMA.S_mo_224369.main := by
  exact SemidirectActionAux.result
