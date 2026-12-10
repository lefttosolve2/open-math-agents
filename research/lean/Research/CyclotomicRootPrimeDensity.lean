import Research.OddBinomialSimplePrimeDensity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! A polynomial expression in a root of unity gives simple roots at every
sufficiently large completely split prime of the cyclotomic field. -/

open Polynomial Finset

namespace CubeCheck.Density

private theorem primitive_root_in_residue_field (p : Nat.Primes) {m : ℕ} (hm : 0 < m)
    (cong : (p.val : ZMod m) = 1) : ∃ u : ZMod p.val, IsPrimitiveRoot u m := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let : NeZero m := ⟨hm.ne'⟩
  have modEq : 1 ≡ p.val [MOD m] :=
    (ZMod.natCast_eq_natCast_iff 1 p.val m).mp (by simpa using cong.symm)
  have div : m ∣ p.val-1 := (Nat.modEq_iff_dvd' p.property.one_lt.le).mp modEq
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p.val)ˣ)
  have order : orderOf (g : ZMod p.val) = p.val-1 := by
    rw [orderOf_units,hg,Nat.card_eq_fintype_card,ZMod.card_units]
  have nonzero : orderOf (g : ZMod p.val) ≠ 0 := by rw [order]; have := p.property.two_le; omega
  have dvdg : m ∣ orderOf (g : ZMod p.val) := by rwa [order]
  let u := (g : ZMod p.val)^(orderOf (g : ZMod p.val)/m)
  have hu : orderOf u = m := orderOf_pow_orderOf_div nonzero dvdg
  exact ⟨u,hu ▸ IsPrimitiveRoot.orderOf u⟩

/-- If a root is an integer polynomial T in a primitive mth root of unity,
and F and its derivative have a nonzero integer Bézout identity, its
simple-root primes have divergent reciprocal sum. -/
theorem cyclotomic_witness_prime_mass (F T S U : ℤ[X]) {m : ℕ} (hm : 0 < m)
    (witness : cyclotomic m ℤ ∣ F.comp T) (c : ℤ) (hc : c ≠ 0)
    (bezout : S * F + U * F.derivative = C c) (bound : ℝ) :
    ∃ B : Finset Nat.Primes, (∀ p ∈ B, p ∈ simpleRootPrimes F) ∧
      bound < ∑ p ∈ B, (1 : ℝ)/p := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨B, subset, mass⟩ := progression_mass_above (1 : ZMod m) isUnit_one c.natAbs bound
  refine ⟨B, ?_, mass⟩
  intro p hp
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨u,prim⟩ := primitive_root_in_residue_field p hm (subset p hp).2
  let f := Int.castRingHom (ZMod p.val)
  let x := T.eval₂ f u
  have cyclo : (cyclotomic m ℤ).eval₂ f u = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic]
    exact prim.isRoot_cyclotomic hm
  obtain ⟨Q,hQ⟩ := witness
  have root : F.eval₂ f x = 0 := by
    rw [show F.eval₂ f x = (F.comp T).eval₂ f u from (eval₂_comp ..).symm, hQ, eval₂_mul, cyclo,zero_mul]
  have simple : F.derivative.eval₂ f x ≠ 0 := by
    intro hz
    have e := congrArg (fun P : ℤ[X] => P.eval₂ f x) bezout
    simp only [eval₂_add,eval₂_mul,eval₂_C,root,hz,mul_zero,add_zero] at e
    have div := (ZMod.intCast_zmod_eq_zero_iff_dvd c p.val).mp e.symm
    exact (Nat.not_le_of_lt (subset p hp).1)
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp div))
  have readback (G : ℤ[X]) : ((G.eval (x.val:ℤ) : ℤ) : ZMod p.val) = G.eval₂ f x := by
    have e := (eval₂_at_apply (p := G) f (x.val : ℤ)).symm
    simpa [f] using e
  refine ⟨x.val, ZMod.val_lt _, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((readback F).trans root), ?_⟩
  exact fun h => simple ((readback F.derivative).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h))

/-- The cubic for ζ₇+ζ₇⁻¹. -/
noncomputable def realSeventhCubic : ℤ[X] := X^3 + X^2 - 2*X - 1

theorem real_seventh_cubic_prime_mass (bound : ℝ) : ∃ B : Finset Nat.Primes,
    (∀ p ∈ B, p ∈ simpleRootPrimes realSeventhCubic) ∧
    bound < ∑ p ∈ B, (1 : ℝ)/p := by
  apply cyclotomic_witness_prime_mass realSeventhCubic (X+X^6)
    (1+6*X) (3-X-2*X^2) (m := 7) (by decide) ?_ (-7) (by decide) ?_ bound
  · let : Fact (Nat.Prime 7) := ⟨by decide⟩
    refine ⟨X^12-X^11+3*X^7-2*X^6-X^4+3*X^2-X-1, ?_⟩
    rw [cyclotomic_prime]
    simp [realSeventhCubic, Finset.sum_range_succ]
    ring
  · simp [realSeventhCubic,derivative_pow]
    ring

theorem real_seventh_cubic_zero_density (k : ℕ) : UniformBlockDensity.ZeroDensity
    (fewSimpleValues (fun n => (realSeventhCubic.eval (n:ℤ)).natAbs) k) :=
  polynomial_zero_density_of_simple_primes _ k _ real_seventh_cubic_prime_mass (fun _ h => h)

end CubeCheck.Density

#print axioms CubeCheck.Density.cyclotomic_witness_prime_mass
#print axioms CubeCheck.Density.real_seventh_cubic_zero_density
