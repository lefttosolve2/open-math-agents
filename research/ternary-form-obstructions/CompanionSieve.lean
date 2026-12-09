import PrimeUnitObstructions
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units

namespace TernaryObstructions.CompanionSieve
open Finset

/-- For a prime r congruent to three modulo four and r ∤ c h, at least one
out of every r reduced classes u modulo r² forces the companion c−hu
to have r-adic valuation one. The congruence formulation also works
when the companion is sampled through a large integer modulus. -/
theorem local_classes {r c h : ℕ} (pr : r.Prime) (inert : r%4=3) (rc : ¬r∣c) (rh : ¬r∣h) :
    ∃ A : Finset (ZMod (r^2))ˣ, A.card = (r-1)^2 ∧
      ∀ u ∉ A, ∀ b : ℕ, (h : ZMod (r^2)) * (u : ZMod (r^2)) + b = c →
        r ∣ b ∧ ¬r^2 ∣ b := by
  classical
  let : NeZero (r^2) := ⟨(pow_pos pr.pos 2).ne'⟩
  obtain ⟨U, size, _, values, _⟩ := BoundedCoordinate.forbidden_unit_classes pr inert rc
  let H := ZMod.unitOfCoprime h ((pr.coprime_iff_not_dvd.mpr rh).symm.pow_right 2)
  let e := Equiv.mulLeft H
  let F := U.map e.symm.toEmbedding
  refine ⟨Fᶜ, ?_, ?_⟩
  · have := pr.two_le
    rw [card_compl, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ pr 1, pow_one]
    simp only [F,card_map,size]
    rw [show r*(r-1) = (r-1)^2+(r-1) by
      rw [pow_two,←Nat.succ_mul];congr 1;omega]
    omega
  intro u hu b relation
  have mem : u∈F := by simpa using hu
  obtain ⟨v, hv, vu⟩ := Finset.mem_map.mp mem
  have hval : H*u=v := by
    change e u = v
    rw [←vu]; exact e.apply_symm_apply v
  obtain ⟨j, jpos, jsmall, vrep⟩ := values v hv
  have huval : (h : ZMod (r^2))*(u : ZMod (r^2)) = ((c+r*j : ℕ) : ZMod (r^2)) :=
    (show ((H*u : (ZMod (r^2))ˣ) : ZMod (r^2)) = _ from congrArg Units.val hval).trans vrep
  rw [huval,Nat.cast_add,add_assoc] at relation
  have div : r^2 ∣ r*j+b := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_add]
    exact add_left_cancel (relation.trans (add_zero _).symm)
  have weak : r ∣ r*j+b := (dvd_pow_self r (by decide : 2≠0)).trans div
  refine ⟨(Nat.dvd_add_right (dvd_mul_right r j)).mp weak, ?_⟩
  intro bad
  have imp := (Nat.dvd_add_left bad).mp div
  exact (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos pr.pos jpos)
    (by rw [pow_two];exact Nat.mul_lt_mul_of_pos_left jsmall pr.pos)) imp

/-- A single finite set of reduced classes modulo the full product of squares
contains every candidate with no exact-once prime in its companion. Its
cardinality is independent of the invertible constant and multiplier. -/
theorem finite_classes (P : Finset ℕ) {c h : ℕ}
    (pr : ∀ r∈P, r.Prime ∧ r%4=3 ∧ ¬r∣c ∧ ¬r∣h) :
    let M := ∏ r : P, r.val^2
    ∃ A : Finset (ZMod M)ˣ, A.card = ∏ r : P, (r.val-1)^2 ∧
      (A.card:ℝ)/(M.totient:ℝ) = ∏ r : P, (1-1/(r.val:ℝ)) ∧
      ∀ (u : (ZMod M)ˣ) (b : ℕ), (h : ZMod M)*(u : ZMod M)+b=c →
        (∀ r∈P, r∣b → r^2∣b) → u∈A := by
  classical
  let m := fun r : P => r.val^2
  let M := ∏ r : P, m r
  have hr (r : P) := pr r.val r.property
  have cp : Pairwise (fun i j : P => (m i).Coprime (m j)) := by
    intro i j neq
    exact Nat.coprime_pow_primes _ _ (hr i).1 (hr j).1 (fun h => neq (Subtype.ext h))
  let φ := ZMod.prodEquivPi m cp
  let e : (ZMod M)ˣ ≃* ((r : P) → (ZMod (m r))ˣ) :=
    (Units.mapEquiv φ.toMulEquiv).trans MulEquiv.piUnits
  have A (r : P) := local_classes (hr r).1 (hr r).2.1 (hr r).2.2.1 (hr r).2.2.2
  let boxes := Fintype.piFinset (fun r => (A r).choose)
  let : ∀ r : P, NeZero (m r) := fun r => ⟨(pow_pos (hr r).1.pos _).ne'⟩
  let : NeZero M := ⟨(Finset.prod_pos (fun r _ => pow_pos (hr r).1.pos 2)).ne'⟩
  have size : (boxes.map e.symm.toEquiv.toEmbedding).card = ∏ r : P, (r.val-1)^2 := by
    simp only [card_map, boxes, Fintype.card_piFinset]
    exact prod_congr rfl (fun r _ => (A r).choose_spec.1)
  refine ⟨boxes.map e.symm.toEquiv.toEmbedding, size, ?_, ?_⟩
  · have tot : M.totient = ∏ r : P, (m r).totient := by
      rw [← ZMod.card_units_eq_totient, Fintype.card_congr e.toEquiv, Fintype.card_pi]
      exact prod_congr rfl (fun r _ => ZMod.card_units_eq_totient (m r))
    rw [size,tot,Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib]
    apply prod_congr rfl
    intro r _
    have gt := (hr r).1.two_le
    have hr1 : (1:ℝ) < r.val := by exact_mod_cast (show 1<r.val by omega)
    dsimp only [m]
    rw [Nat.totient_prime_pow_succ (hr r).1 1,pow_one]
    push_cast [Nat.cast_sub (by omega : 1≤r.val)]
    field_simp
  intro u b equation clean
  suffices has : e u ∈ boxes from mem_map.mpr ⟨e u,has,e.symm_apply_apply u⟩
  apply Fintype.mem_piFinset.mpr
  intro r
  let f := ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ r)) (ZMod (m r))
  have reduction : ((e u r : (ZMod (m r))ˣ) : ZMod (m r)) = f (u : ZMod M) := by
    change φ (u : ZMod M) r = _
    exact ZMod.prodEquivPi_apply ..
  have relation : (h : ZMod (m r))*((e u r : (ZMod (m r))ˣ) : ZMod (m r))+b=c := by
    rw [reduction]
    simpa only [map_add,map_mul,map_natCast] using congrArg f equation
  by_contra excluded
  have ob := (A r).choose_spec.2 (e u r) excluded b relation
  exact ob.2 (clean r r.property ob.1)


/-- A small cofactor h of a large prime factor hp in a surviving row is a sum
of two squares. Coprimality of the companion b prevents cancellation of an
odd inert-prime valuation between the two factors. -/
theorem representable_cofactor {h p b cutoff : ℕ} (hp : p.Prime) (hh : h ≤ cutoff)
    (large : cutoff < p) (hb : b ≠ 0) (cop : h.Coprime b)
    (survives : ∀ r : ℕ, r.Prime → r%4=3 → r ≤ cutoff → Even ((h*p*b).factorization r)) :
    ∃ x y : ℕ, h=x^2+y^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro r mem inert
  obtain ⟨rr, divides, hn⟩ := Nat.mem_primeFactors.mp mem
  have small := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) divides).trans hh
  have distinct : r ≠ p := (small.trans_lt large).ne
  have notp := (rr.coprime_iff_not_dvd).mp ((Nat.coprime_primes rr hp).mpr distinct)
  have notb := rr.coprime_iff_not_dvd.mp (cop.of_dvd_left divides)
  have e := survives r rr inert small
  rw [Nat.factorization_mul (Nat.mul_ne_zero hn hp.ne_zero) hb,
    Nat.factorization_mul hn hp.ne_zero] at e
  simpa only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd notp,
    Nat.factorization_eq_zero_of_not_dvd notb,add_zero,Nat.factorization_def h rr] using e

end TernaryObstructions.CompanionSieve
