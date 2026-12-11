import OMAStatements.S_mo_250089
import Mathlib.Tactic

namespace OMA.P_mo_250089

open OMA.S_mo_250089

private lemma G_cases (g : G) :
    g = 1 ∨ g = t ∨ g = t * t ∨ g = s ∨ g = t * s ∨ g = t * t * s := by
  decide +revert

private lemma act_one {L : Type*} [Field L] [Algebra ℚ L] (ε : G ≃* (L ≃ₐ[ℚ] L)) (u : U L) :
    act ε 1 u = u := by
  ext
  change (ε 1) (u : L) = (u : L)
  rw [map_one]
  rfl

private lemma act_mul {L : Type*} [Field L] [Algebra ℚ L] (ε : G ≃* (L ≃ₐ[ℚ] L))
    (g h : G) (u : U L) :
    act ε (g * h) u = act ε g (act ε h u) := by
  ext
  change (ε (g * h)) (u : L) = (ε g) ((ε h) (u : L))
  rw [map_mul]
  rfl

private lemma cocycle_one {L : Type*} [Field L] [Algebra ℚ L] (ε : G ≃* (L ≃ₐ[ℚ] L))
    (f : cocycles ε) : f.val 1 = 1 := by
  have h := f.property 1 1
  rw [mul_one, act_one] at h
  exact left_eq_mul.mp h

private lemma cocycle_eq_recipe {L : Type*} [Field L] [Algebra ℚ L] (ε : G ≃* (L ≃ₐ[ℚ] L))
    (f : cocycles ε) (g : G) :
    f.val g = recipe ε (evalPair ε f) g := by
  have h1 : (1 : G) ≠ t := by decide
  have h2 : (1 : G) ≠ t * t := by decide
  have h3 : (1 : G) ≠ s := by decide
  have h4 : (1 : G) ≠ t * s := by decide
  have h5 : (1 : G) ≠ t * t * s := by decide
  have h6 : t ≠ t * t := by decide
  have h7 : t ≠ s := by decide
  have h8 : t ≠ t * s := by decide
  have h9 : t ≠ t * t * s := by decide
  have h10 : t * t ≠ s := by decide
  have h11 : t * t ≠ t * s := by decide
  have h12 : t * t ≠ t * t * s := by decide
  have h13 : s ≠ t * s := by decide
  have h14 : s ≠ t * t * s := by decide
  have h15 : t * s ≠ t * t * s := by decide
  rcases G_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [recipe, cocycle_one]
  · simp [recipe, evalPair, h1.symm]
  · simp [recipe, evalPair, h2.symm, h6.symm, f.property t t]
  · simp [recipe, evalPair, h3.symm, h7.symm, h10.symm]
  · simp [recipe, evalPair, h4.symm, h8.symm, h11.symm, h13.symm, f.property t s]
  · simp [recipe, evalPair, h5.symm, h9.symm, h12.symm, h14.symm, h15.symm, f.property (t * t) s, f.property t t]

private lemma evalPair_injective {L : Type*} [Field L] [Algebra ℚ L] (ε : G ≃* (L ≃ₐ[ℚ] L)) :
    Function.Injective (evalPair ε) := by
  intro f k h
  apply Subtype.ext
  funext g
  rw [cocycle_eq_recipe ε f g, cocycle_eq_recipe ε k g, h]

private lemma recipe_cocycle_of_test {L : Type*} [Field L] [Algebra ℚ L] (ε : G ≃* (L ≃ₐ[ℚ] L))
    (p : U L × U L) (htest : test ε p) :
    ∀ g h, recipe ε p (g * h) = recipe ε p g * act ε g (recipe ε p h) := by
  have h1 : (1 : G) ≠ t := by decide
  have h2 : (1 : G) ≠ t * t := by decide
  have h3 : (1 : G) ≠ s := by decide
  have h4 : (1 : G) ≠ t * s := by decide
  have h5 : (1 : G) ≠ t * t * s := by decide
  have h6 : t ≠ t * t := by decide
  have h7 : t ≠ s := by decide
  have h8 : t ≠ t * s := by decide
  have h9 : t ≠ t * t * s := by decide
  have h10 : t * t ≠ s := by decide
  have h11 : t * t ≠ t * s := by decide
  have h12 : t * t ≠ t * t * s := by decide
  have h13 : s ≠ t * s := by decide
  have h14 : s ≠ t * t * s := by decide
  have h15 : t * s ≠ t * t * s := by decide
  intro g h
  rcases G_cases h with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [recipe]
  · rw [(htest g).2]
    simp [recipe, h1.symm]
  · rw [← mul_assoc, (htest (g * t)).2, (htest g).2, mul_assoc]
    simp [recipe, h2.symm, h6.symm, map_mul, act_mul]
  · rw [(htest g).1]
    simp [recipe, h3.symm, h7.symm, h10.symm]
  · rw [← mul_assoc, (htest (g * t)).1, (htest g).2, mul_assoc]
    simp [recipe, h4.symm, h8.symm, h11.symm, h13.symm, map_mul, act_mul]
  · rw [← mul_assoc, (htest (g * (t * t))).1, ← mul_assoc, (htest (g * t)).2, (htest g).2]
    have hrhs : recipe ε p (t * t * s) = (p.2 * act ε t p.2) * act ε (t * t) p.1 := by
      simp [recipe, h5.symm, h9.symm, h12.symm, h14.symm, h15.symm]
    rw [hrhs]
    simp [map_mul, act_mul, mul_assoc]

lemma main_proof : type_of% @OMA.S_mo_250089.main := by
  intro L _ _ _ _ ε
  have hinj : Function.Injective (evalPair ε) := evalPair_injective ε
  have hrange : ∀ p, p ∈ (evalPair ε).range ↔ test ε p := by
    intro p
    constructor
    · rintro ⟨f, rfl⟩ g
      constructor
      · rw [← cocycle_eq_recipe ε f (g * s), ← cocycle_eq_recipe ε f g]
        exact f.property g s
      · rw [← cocycle_eq_recipe ε f (g * t), ← cocycle_eq_recipe ε f g]
        exact f.property g t
    · intro htest
      let f : cocycles ε := ⟨recipe ε p, recipe_cocycle_of_test ε p htest⟩
      refine ⟨f, ?_⟩
      have h1 : (1 : G) ≠ t := by decide
      have h3 : (1 : G) ≠ s := by decide
      have h7 : t ≠ s := by decide
      have h10 : t * t ≠ s := by decide
      apply Prod.ext
      · change recipe ε p s = p.1
        simp [recipe, h3.symm, h7.symm, h10.symm]
      · change recipe ε p t = p.2
        simp [recipe, h1.symm]
  let d : U L →* cocycles ε :=
    { toFun := fun u => ⟨fun g => act ε g u * u⁻¹, by
        intro g h
        dsimp only
        rw [act_mul, map_mul, map_inv]
        calc act ε g (act ε h u) * u⁻¹
            = (act ε g u * (act ε g u)⁻¹) * (act ε g (act ε h u) * u⁻¹) := by simp
          _ = (act ε g u * u⁻¹) * (act ε g (act ε h u) * (act ε g u)⁻¹) := by ac_rfl⟩
      map_one' := by
        apply Subtype.ext; funext g; simp
      map_mul' := fun u v => by
        apply Subtype.ext; funext g
        simp only [Subgroup.coe_mul, Pi.mul_apply, map_mul, mul_inv_rev]
        ac_rfl }
  have hd_val : ∀ u g, (d u).val g = act ε g u * u⁻¹ := fun _ _ => rfl
  let eRange : cocycles ε ≃* (evalPair ε).range :=
    MulEquiv.ofBijective (evalPair ε).rangeRestrict
      ⟨fun a b hab => hinj (congrArg Subtype.val hab), (evalPair ε).rangeRestrict_surjective⟩
  have hmap : d.range.map eRange.toMonoidHom = d.range.map (evalPair ε).rangeRestrict := rfl
  let E : (cocycles ε ⧸ d.range) ≃*
      ((evalPair ε).range ⧸ (d.range.map (evalPair ε).rangeRestrict)) :=
    QuotientGroup.congr d.range (d.range.map (evalPair ε).rangeRestrict) eRange hmap
  refine ⟨hinj, hrange, d, hd_val, E, fun _ => rfl, ?_⟩
  rw [Nat.card_congr E.toEquiv]
  exact (Subgroup.index_eq_card _).symm

end OMA.P_mo_250089

theorem OMA.solution : type_of% @OMA.S_mo_250089.main :=
  OMA.P_mo_250089.main_proof
