import OMAStatements.S_mo_71789
import Mathlib
open CategoryTheory Limits Filter in
theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T _ h
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  let G1 : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  let G2 : AddCommGrpCat.{0} := @AddCommGrpCat.of ℤ e.addCommGroup
  let ψ := @AddEquiv.mk G2 G1 G2.str.toAddZeroClass.toAdd G1.str.toAddZeroClass.toAdd e
    (fun x y => e.apply_symm_apply _)
  let φ : G2 ≅ G1 := AddEquiv.toAddCommGrpIso ψ
  have hc := IsColimit.ofIsoColimit (isColimitConstCocone ℕ G1)
    (Cocone.extendIso (constCocone ℕ G1) φ.symm)
  have ht := h _ _ hc
  have heq : G1 = G2 := tendsto_const_nhds_iff.1 ht
  have hs : HEq G1.str G2.str := by rw [heq]
  have hs' : (G1.str : AddCommGroup ℤ) = G2.str := eq_of_heq hs
  let z : AddCommGroup ℤ → ℤ := fun s =>
    @Zero.zero ℤ s.toAddGroup.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero
  have h0 : z G1.str = z G2.str := congrArg z hs'
  have h1 : z G1.str = 0 := by decide
  have h2 : z G2.str = -1 := by decide
  rw [h1, h2] at h0
  exact absurd h0 (by decide)
