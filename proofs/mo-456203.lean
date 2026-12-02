import OMAStatements.S_mo_456203
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.FieldTheory.Finite.GaloisField

theorem OMA.solution : type_of% @OMA.S_mo_456203.main := by
  intro p hp hq h
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p + 2).Prime := ⟨hq⟩
  have hp4 : p % 4 = 3 := by
    simpa [ZMod.exists_sq_eq_neg_one_iff] using h
  refine ⟨ZMod.exists_sq_eq_neg_one_iff.mpr (by omega), ?_⟩
  have : Fact (∀ x : ZMod p, x ^ 2 ≠ -1 + 0 * x) := ⟨by
    intro x hx
    exact h ((isSquare_iff_exists_sq _).mpr ⟨x, by simpa using hx.symm⟩)⟩
  let K := QuadraticAlgebra (ZMod p) (-1) 0
  let coords : K ≃ ZMod p × ZMod p := QuadraticAlgebra.equivProd (-1) 0
  have : Finite K := Finite.of_injective coords coords.injective
  have hbase : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hfield : Nat.card K = p ^ 2 := by
    rw [Nat.card_congr coords, Nat.card_prod, hbase, pow_two]
  -- The circle is the kernel of the field norm on units (Lubin, MathOverflow 456203).
  let norm : Kˣ →* (ZMod p)ˣ := Units.map (Algebra.norm (ZMod p) (S := K))
  have hsurj : Function.Surjective norm := FiniteField.unitsMap_norm_surjective (ZMod p) K
  have hnorm (z : K) : Algebra.norm (ZMod p) z = z.re ^ 2 + z.im ^ 2 := by
    rw [Algebra.norm_apply]
    change (DistribSMul.toLinearMap (ZMod p) K z).det = _
    rw [QuadraticAlgebra.det_toLinearMap_eq_norm]
    simp [QuadraticAlgebra.norm_def, pow_two]
  let circle : norm.ker ≃ {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} :=
    { toFun := fun u => ⟨coords u.val.val, by
        have hu := congrArg Units.val (MonoidHom.mem_ker.mp u.property)
        change Algebra.norm (ZMod p) u.val.val = 1 at hu
        exact (hnorm _).symm.trans hu⟩
      invFun := fun ab => by
        let z := coords.symm ab.val
        have hz : Algebra.norm (ZMod p) z = 1 := (hnorm z).trans ab.property
        have hz0 : z ≠ 0 := by
          intro he
          simp [he, Algebra.norm_zero] at hz
        refine ⟨Units.mk0 z hz0, MonoidHom.mem_ker.mpr (Units.ext ?_)⟩
        exact hz
      left_inv := fun _ => Subtype.ext (Units.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hindex : norm.ker.index = Nat.card (ZMod p)ˣ :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective norm hsurj).toEquiv
  have hcard := norm.ker.card_mul_index
  rw [hindex, Nat.card_units, Nat.card_units, hbase, hfield] at hcard
  rw [← Nat.card_congr circle]
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt)
  simpa only [Nat.sq_sub_sq p 1] using hcard
