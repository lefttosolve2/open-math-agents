import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Exact local obstruction among reduced prime-square classes

For `p ≡ 3 mod 4` and `p ∤ s`, the classes `s+pj`, `1 ≤ j < p`, are
distinct units modulo `p²`. None can contain an integer of the form
`s+x²+y²`. Their proportion among all unit classes is exactly `1/p`.
-/

open Finset
namespace TernaryObstructions.BoundedCoordinate

/-- An explicit family of `p−1` forbidden unit classes, and its exact
cardinality as a fraction of the totient. -/
theorem forbidden_unit_classes {p s : ℕ} (hp : p.Prime) (inert : p%4=3) (away : ¬p∣s) :
    ∃ U : Finset (ZMod (p^2))ˣ, U.card=p-1 ∧ U.card*p = (p^2).totient ∧
      (∀ u ∈ U, ∃ j : ℕ, 1≤j ∧ j<p ∧ (u : ZMod (p^2)) = ((s+p*j : ℕ) : ZMod (p^2))) ∧
      ∀ u ∈ U, ∀ x y : ℕ, (u : ZMod (p^2)) ≠ ((s+x^2+y^2:ℕ) : ZMod (p^2)) := by
  classical
  let value (i : Fin (p-1)) := s+p*(i.val+1)
  have cop (i : Fin (p-1)) : (value i).Coprime (p^2) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    exact fun h => away ((Nat.dvd_add_left (dvd_mul_right p (i.val+1))).mp h)
  let lift (i : Fin (p-1)) := ZMod.unitOfCoprime (value i) (cop i)
  have gap (i : Fin (p-1)) : p*(i.val+1)<p^2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  have inj : Function.Injective lift := by
    intro i j eq
    have h := congrArg (fun u : (ZMod (p^2))ˣ => (u : ZMod (p^2))) eq
    simp only [lift,ZMod.coe_unitOfCoprime,value,Nat.cast_add,add_right_inj] at h
    have e := (ZMod.natCast_eq_natCast_iff' (p*(i.val+1)) (p*(j.val+1)) (p^2)).mp h
    rw [Nat.mod_eq_of_lt (gap i),Nat.mod_eq_of_lt (gap j)] at e
    exact Fin.ext (Nat.add_right_cancel (Nat.mul_left_cancel hp.pos e))
  let U := univ.image lift
  have size : U.card=p-1 := by simp [U,card_image_of_injective _ inj]
  refine ⟨U,size,?_,?_,?_⟩
  · rw [size,Nat.totient_prime_pow_succ hp 1,pow_one,mul_comm]
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact ⟨i.val+1,by omega,by omega,ZMod.coe_unitOfCoprime ..⟩
  · intro u hu x y eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    have e : ((p*(i.val+1):ℕ) : ZMod (p^2)) = ((x^2+y^2:ℕ) : ZMod (p^2)) := by
      simpa only [lift,ZMod.coe_unitOfCoprime,value,Nat.add_assoc,Nat.cast_add,add_right_inj] using eq
    have congr := (ZMod.natCast_eq_natCast_iff (p*(i.val+1)) (x^2+y^2) (p^2)).mp e
    have pdiv := (congr.dvd_iff (dvd_pow_self p (by decide : 2≠0))).mp (dvd_mul_right ..)
    have low : ¬p^2∣x^2+y^2 := fun h => (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hp.pos (by omega))
      (gap i)) ((congr.dvd_iff (dvd_refl _)).mpr h)
    have nz : x^2+y^2≠0 := fun h => low (h ▸ dvd_zero _)
    obtain ⟨k,hk⟩ := Nat.eq_sq_add_sq_iff.mp ⟨x,y,rfl⟩ p (Nat.mem_primeFactors.mpr ⟨hp,pdiv,nz⟩) inert
    have first : 1 ≤ padicValNat p (x^2+y^2) :=
      (Nat.pow_dvd_iff_le_padicValNat hp.ne_one nz).mp (by simpa using pdiv)
    have last : ¬ 2 ≤ padicValNat p (x^2+y^2) := fun le =>
      low ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one nz).mpr le)
    omega

/-- Over the independent unit groups of a finite prime-square sieve, the
fraction surviving these tests is exactly the indicated finite product.
Every represented integer coprime to the moduli passes each test. -/
theorem finite_prime_unit_sieve {s : ℕ} (P : Finset ℕ)
    (pr : ∀ p∈P, p.Prime ∧ p%4=3 ∧ ¬p∣s) :
    ∃ A : (p : P) → Finset (ZMod (p.val^2))ˣ,
      (∏ p : P, ((A p).card:ℝ)/((p.val^2).totient:ℝ)) =
        ∏ p : P, (1-1/(p.val:ℝ)) ∧
      ∀ (p : P) (u : (ZMod (p.val^2))ˣ) (x y : ℕ),
        (u : ZMod (p.val^2)) = ((s+x^2+y^2:ℕ) : ZMod (p.val^2)) → u ∈ A p := by
  classical
  have pp (p : P) := pr p.val p.property
  let ne (p : P) : NeZero (p.val^2) := ⟨(pow_pos (pp p).1.pos 2).ne'⟩
  let u (p : P) := (forbidden_unit_classes (pp p).1 (pp p).2.1 (pp p).2.2).choose
  have h (p : P) := (forbidden_unit_classes (pp p).1 (pp p).2.1 (pp p).2.2).choose_spec
  refine ⟨fun p => (u p)ᶜ,prod_congr rfl (fun p _ => ?_),?_⟩
  · have pc : (u p).card=p.val-1 := (h p).1
    have nonzero : 0 < (p.val^2).totient := Nat.totient_pos.mpr (pow_pos (pp p).1.pos 2)
    have le : (u p).card ≤ (p.val^2).totient := by
      rw [←ZMod.card_units_eq_totient]
      exact card_le_univ _
    have exactPart : ((u p).card:ℝ)*p.val = (p.val^2).totient := by
      exact_mod_cast (h p).2.1
    rw [card_compl,ZMod.card_units_eq_totient,Nat.cast_sub le]
    have hp : (0:ℝ)<p.val := by exact_mod_cast (pp p).1.pos
    have htot : (0:ℝ)<(p.val^2).totient := by exact_mod_cast nonzero
    field_simp
    nlinarith only [exactPart]
  · intro p v x y eq
    exact mem_compl.mpr (fun vbad => (h p).2.2.2 v vbad x y eq)

end TernaryObstructions.BoundedCoordinate
