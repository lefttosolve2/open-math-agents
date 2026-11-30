import OMAStatements.S_mo_139422

/-!
Let `c = ∏ h, u h`. Reindexing the product by `h ↦ g * h` and using the cocycle relation,
`c = ∏ h, u (g * h) = ∏ h, u g * g • u h = u g ^ |G| * g • c`. Multiplication by the unit `c` is
then an `R`-linear automorphism `e` of `R` with `e (g • r) = c * g • r = u g ^ |G| * g • (c * r)`.
-/

namespace MO139422

theorem norm_eq {G R : Type*} [Group G] [Fintype G] [CommRing R] [MulSemiringAction G R]
    (u : G → Rˣ) (hu : ∀ g h : G, (u (g * h) : R) = (u g : R) * (g • (u h : R))) (g : G) :
    (∏ h : G, (u h : R)) = (u g : R) ^ Fintype.card G * g • (∏ h : G, (u h : R)) := by
  have h1 : (∏ h : G, (u (g * h) : R)) = ∏ h : G, (u h : R) :=
    Equiv.prod_comp (Equiv.mulLeft g) fun h => (u h : R)
  have h2 : (∏ h : G, (u (g * h) : R))
      = (u g : R) ^ Fintype.card G * g • (∏ h : G, (u h : R)) := by
    rw [Finset.smul_prod', ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ => hu g h
  exact h1.symm.trans h2

end MO139422

theorem OMA.solution : type_of% @OMA.S_mo_139422.main := by
  intro G R _ _ _ _ u hu
  have e1 : (((∏ h : G, u h)⁻¹ : Rˣ) : R) * (∏ h : G, (u h : R)) = 1 := by
    rw [← Units.coe_prod, Units.inv_mul]
  have e2 : (∏ h : G, (u h : R)) * (((∏ h : G, u h)⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.coe_prod, Units.mul_inv]
  refine ⟨{ toFun := fun r => (∏ h : G, (u h : R)) * r
            map_add' := fun a b => mul_add _ a b
            map_smul' := fun a r => by
              simp only [smul_eq_mul, RingHom.id_apply]
              ring
            invFun := fun r => (((∏ h : G, u h)⁻¹ : Rˣ) : R) * r
            left_inv := fun r => by
              show (((∏ h : G, u h)⁻¹ : Rˣ) : R) * ((∏ h : G, (u h : R)) * r) = r
              rw [← mul_assoc, e1, one_mul]
            right_inv := fun r => by
              show (∏ h : G, (u h : R)) * ((((∏ h : G, u h)⁻¹ : Rˣ) : R) * r) = r
              rw [← mul_assoc, e2, one_mul] }, ?_⟩
  intro g r
  show (∏ h : G, (u h : R)) * g • r = (u g : R) ^ Fintype.card G * g • ((∏ h : G, (u h : R)) * r)
  rw [smul_mul', ← mul_assoc, ← MO139422.norm_eq u hu g]
