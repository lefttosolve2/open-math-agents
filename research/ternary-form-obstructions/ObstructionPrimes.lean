import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Prime obstructions to x² + y² + 125z²

For an unrepresented integer n, the sum-of-two-squares theorem supplies a prime
p ≡ 3 mod 4 with odd valuation in each difference n − 125z² ≥ 0. We count distinct
primes needed to witness this failure across all admissible odd coordinates z.

For m trial coordinates let a be the product of the odd primes up to m that do
not divide n. Test a + 2(m#)i for i = 0,...,m−1, where m# is the primorial. Each
trial avoids every p ≤ m in the obstruction set. For larger p the trial coordinates
are distinct modulo p, and at most two of them can solve 125z² ≡ n mod p. Thus k
primes account for at most 2k incidences. This proves explicit bounds by taking
m = 2k+1 for one witness per trial or m = k+1 for two witnesses per trial.

The ternary-form tail for OEIS A187054 asks for representation of all squarefree
n > 211055 congruent to 7 modulo 8. The following bounds constrain its possible
counterexamples. B. Z. Moroz proved eventual representation in Theorem 2 and
Remark 2, Astérisque 209 (1992), p. 276.
<https://www.numdam.org/item/AST_1992__209__275_0/>
-/
namespace TernaryObstructions
open Finset

private def origin (n m : ℕ) : ℕ := ∏ p ∈ (Nat.primesLE m).filter (fun p => p ≠ 2 ∧ ¬p ∣ n), p

private theorem dvd_origin {n m p : ℕ} (hp : p.Prime) :
    p ∣ origin n m ↔ p ≤ m ∧ p ≠ 2 ∧ ¬p ∣ n := by
  rw [origin, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,dvd⟩
    obtain ⟨hq,rem⟩ := mem_filter.mp hq
    have e := (Nat.prime_of_mem_primesLE hq).eq_one_or_self_of_dvd p dvd
    rcases e with e|e
    · exact False.elim (hp.ne_one e)
    · simpa only [e] using And.intro (Nat.le_of_mem_primesLE hq) rem
  · rintro ⟨le,rem⟩
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,hp⟩,rem⟩,dvd_rfl⟩

private theorem origin_le (n m : ℕ) : origin n m ≤ primorial m := by
  apply Nat.le_of_dvd (primorial_pos m)
  rw [origin,primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..)

private theorem large_fiber {p m a d n : ℕ} (hp : p.Prime) (big : m < p)
    (unit : ¬p ∣ d) (five : ¬p ∣ 125) (i j k : Fin m) (ij : i<j) (jk : j<k)
    (hi : n ≡ 125*(a+d*i.val)^2 [MOD p])
    (hj : n ≡ 125*(a+d*j.val)^2 [MOD p])
    (hk : n ≡ 125*(a+d*k.val)^2 [MOD p]) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  let x (i : Fin m) : ZMod p := a+(d : ZMod p)*i.val
  have eq (i : Fin m) (hi : n ≡ 125*(a+d*i.val)^2 [MOD p]) :
      (n : ZMod p) = 125*(x i)^2 := by
    simpa only [x,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff ..).mpr hi
  have u : (d : ZMod p) ≠ 0 := fun h => unit ((ZMod.natCast_eq_zero_iff ..).mp h)
  have f : (125 : ZMod p) ≠ 0 := by exact_mod_cast (show ((125 : ℕ) : ZMod p) ≠ 0 from
    fun h => five ((ZMod.natCast_eq_zero_iff ..).mp h))
  have inj : Function.Injective x := by
    intro v w eq
    have eq' := mul_left_cancel₀ u (add_left_cancel eq : (d : ZMod p)*v.val=d*w.val)
    have e := (ZMod.natCast_eq_natCast_iff ..).mp eq'
    change v.val % p = w.val % p at e
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (v.isLt.trans big)).symm.trans
      (e.trans (Nat.mod_eq_of_lt (w.isLt.trans big)))
  have h₁ := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ f ((eq i hi).symm.trans (eq j hj)))
  have h₂ := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ f ((eq i hi).symm.trans (eq k hk)))
  rcases h₁ with h₁|h₁
  · exact ij.ne (inj h₁)
  rcases h₂ with h₂|h₂
  · exact (ij.trans jk).ne (inj h₂)
  · exact jk.ne (inj (neg_inj.mp (h₁.symm.trans h₂)))

/-- Upper bound for an odd trial coordinate that avoids any given k inert primes. -/
def radius (k : ℕ) : ℕ := (4*k+1)*primorial (2*k+1)

/-- If each trial had at least b obstruction primes, the incidence count would be
at least m*b. The chosen trial witnesses the strict failure of that bound. -/
theorem few_obstruction_primes_at_trial (n : ℕ) (P : Finset ℕ) {m b : ℕ}
    (good : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) (budget : 2*P.card < m*b) :
    ∃ z ≤ (2*(m-1)+1)*primorial m, Odd z ∧ (P.filter fun p => n ≡ 125*z^2 [MOD p]).card < b := by
  classical
  let a := origin n m
  let d := 2*primorial m
  let z (i : Fin m) := a+d*i.val
  have oddA : Odd a := Nat.not_even_iff_odd.mp (fun h => (dvd_origin Nat.prime_two).mp (even_iff_two_dvd.mp h) |>.2.1 rfl)
  have oddZ (i : Fin m) : Odd (z i) := by
    obtain ⟨c,h⟩ := oddA
    exact ⟨c+primorial m*i.val,by dsimp [z,d]; rw [h]; ring⟩
  have leZ (i : Fin m) : z i ≤ (2*(m-1)+1)*primorial m := by
    have hi : i.val ≤ m-1 := by have := i.isLt; omega
    calc z i ≤ primorial m + (2*primorial m)*(m-1) :=
          Nat.add_le_add (origin_le n m) (Nat.mul_le_mul_left _ hi)
      _ = _ := by ring
  let hitAt (i : Fin m) (p : ℕ) := n ≡ 125*(z i)^2 [MOD p]
  by_contra! bad
  have lower (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) : b ≤ (P.bipartiteAbove hitAt i).card :=
    bad _ (leZ i) (oddZ i)
  have upper (p : ℕ) (pm : p ∈ P) : (Finset.univ.bipartiteBelow hitAt p).card ≤ 2 := by
    by_contra! heavy
    let S := Finset.univ.bipartiteBelow hitAt p
    let f := S.orderEmbOfCardLe (show 3 ≤ S.card from heavy)
    have hit (j : Fin 3) : n ≡ 125*(z (f j))^2 [MOD p] :=
      (Finset.mem_filter.mp (S.orderEmbOfCardLe_mem heavy j)).2
    obtain ⟨hp,hmod⟩ := good p pm
    have no2 : p ≠ 2 := by omega
    have no5 : ¬p ∣ 125 := by
      have eq : 125 = 5^3 := by decide
      intro h
      have := hp.dvd_of_dvd_pow (eq ▸ h)
      have := Nat.prime_five.eq_one_or_self_of_dvd p this
      omega
    by_cases small : p ≤ m
    · have hd : p ∣ d := dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr small) 2
      have za : z (f 0) ≡ a [MOD p] := by
        simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd (f 0).val)).add_left a
      have ha := (hit 0).trans ((za.pow 2).mul_left 125)
      by_cases div : p ∣ n
      · have hh := Nat.modEq_zero_iff_dvd.mp (ha.symm.trans (Nat.modEq_zero_iff_dvd.mpr div))
        have haD := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hh).resolve_left no5)
        exact (dvd_origin hp).mp haD |>.2.2 div
      · have haD := (dvd_origin hp).mpr ⟨small,no2,div⟩
        exact div (Nat.modEq_zero_iff_dvd.mp (ha.trans (Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_right (haD.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) 125))))
    · have hu : ¬p ∣ d := by
        intro h
        rcases hp.dvd_mul.mp h with h|h
        · exact no2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
        · exact small (hp.dvd_primorial_iff.mp h)
      exact large_fiber hp (by omega) hu no5 (f 0) (f 1) (f 2)
        (f.strictMono (by decide)) (f.strictMono (by decide)) (hit 0) (hit 1) (hit 2)

  have count : m*b ≤ P.card*2 := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_card_nsmul (R:=ℕ) hitAt lower upper
  omega

theorem avoid (n : ℕ) (P : Finset ℕ) (good : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) :
    ∃ z ≤ radius P.card, Odd z ∧ ∀ p ∈ P, ¬ n ≡ 125*z^2 [MOD p] := by
  obtain ⟨z,le,odd,hits⟩ := few_obstruction_primes_at_trial n P (m:=2*P.card+1) (b:=1) good (by omega)
  refine ⟨z,?_,odd,?_⟩
  · simpa only [radius,Nat.add_sub_cancel,←Nat.mul_assoc] using le
  · intro p hp hit
    have mem : p ∈ P.filter (fun p => n ≡ 125*z^2 [MOD p]) := mem_filter.mpr ⟨hp,hit⟩
    have := card_pos.mpr ⟨p,mem⟩
    omega

/-- A set of inert primes witnesses failure of the two-square criterion at every
odd trial coordinate whose contribution fits inside n. -/
def Obstructs (n : ℕ) (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime ∧ p%4=3) ∧ ∀ z : ℕ, Odd z → 125*z^2 ≤ n →
    ∃ p ∈ P, Odd (padicValNat p (n-125*z^2))

/-- Every finite obstruction set must grow with the size of the input,
uniformly in the sizes of the obstructing primes. -/
theorem obstructs_size {n : ℕ} {P : Finset ℕ} (h : Obstructs n P) :
    n < 125*(radius P.card)^2 := by
  by_contra! large
  obtain ⟨z,size,odd,avoid⟩ := avoid n P h.1
  have fits : 125*z^2 ≤ n := (Nat.mul_le_mul_left 125 (Nat.pow_le_pow_left size 2)).trans large
  obtain ⟨p,hp,ho⟩ := h.2 z odd fits
  have d : p ∣ n-125*z^2 := by
    by_contra no
    rw [padicValNat.eq_zero_of_not_dvd no] at ho
    exact (by decide : ¬Odd (0 : ℕ)) ho
  exact avoid p hp ((Nat.modEq_iff_dvd' fits).mpr d).symm

/-- A numerical logarithmic lower bound on the cardinality, stated exponentially. -/
theorem obstructs_exp {n : ℕ} {P : Finset ℕ} (h : Obstructs n P) :
    n < 32000 * 1024 ^ P.card := by
  let k := P.card
  have hk : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have small : 4*k+1 ≤ 4*2^k := by omega
  have R : radius k ≤ 16*32^k := by
    calc radius k ≤ (4*2^k)*4^(2*k+1) := Nat.mul_le_mul small (primorial_le_four_pow _)
      _ = 16*32^k := by rw [pow_add,pow_mul,show (32:ℕ)=2*4^2 by decide,mul_pow]; ring
  apply (obstructs_size h).trans_le
  calc 125*radius k^2 ≤ 125*(16*32^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left R _)
    _ = _ := by rw [mul_pow,←pow_mul, Nat.mul_comm k 2,pow_mul]; dsimp [k]; ring

/-- If n is not represented, the two-square theorem gives a finite supply of
obstruction primes, each with an actual odd valuation at one or more differences. -/
theorem exists_obstruction {n : ℕ} (miss : ¬∃ x y z : ℕ, n = x^2+y^2+125*z^2) :
    ∃ P : Finset ℕ, Obstructs n P ∧ ∀ p ∈ P, ∃ z : ℕ, Odd z ∧ 125*z^2 ≤ n ∧
      Odd (padicValNat p (n-125*z^2)) := by
  classical
  let occurs (p : ℕ) := ∃ z : ℕ, Odd z ∧ 125*z^2 ≤ n ∧ Odd (padicValNat p (n-125*z^2))
  let P := (Nat.primesLE n).filter (fun p => p%4=3 ∧ occurs p)
  refine ⟨P,⟨fun p hp => ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩,?_⟩,
    fun p hp => (mem_filter.mp hp).2.2⟩
  intro z odd fits
  have bad : ¬∃ x y : ℕ, n-125*z^2=x^2+y^2 := by
    rintro ⟨x,y,eq⟩
    exact miss ⟨x,y,z,by omega⟩
  rw [Nat.eq_sq_add_sq_iff] at bad
  push Not at bad
  obtain ⟨p,prime,mod4,oddVal⟩ := bad
  have ho := Nat.not_even_iff_odd.mp oddVal
  exact ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors prime).trans (Nat.sub_le ..),
    Nat.prime_of_mem_primeFactors prime⟩,mod4,z,odd,fits,ho⟩,ho⟩

/-- Every admissible odd coordinate has two distinct inert primes of odd valuation. -/
def DoublyObstructs (n : ℕ) (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime ∧ p%4=3) ∧ ∀ z : ℕ, Odd z → 125*z^2 ≤ n →
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ Odd (padicValNat p (n-125*z^2)) ∧ Odd (padicValNat q (n-125*z^2))

/-- Two witnesses per trial give the smaller primorial with index k+1. -/
theorem doubly_obstructs_size {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) :
    n < 125*((2*P.card+1)*primorial (P.card+1))^2 := by
  by_contra! large
  obtain ⟨z,le,odd,hits⟩ := few_obstruction_primes_at_trial n P (m:=P.card+1) (b:=2) h.1 (by omega)
  simp only [Nat.add_sub_cancel] at le
  have fits : 125*z^2 ≤ n := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)).trans large
  obtain ⟨p,hp,q,hq,ne,op,oq⟩ := h.2 z odd fits
  let S := P.filter fun p => n ≡ 125*z^2 [MOD p]
  have contains (p : ℕ) (hp : p∈P) (ho : Odd (padicValNat p (n-125*z^2))) : p ∈ S := by
    refine mem_filter.mpr ⟨hp,((Nat.modEq_iff_dvd' fits).mpr ?_).symm⟩
    by_contra no
    rw [padicValNat.eq_zero_of_not_dvd no] at ho
    exact (by decide : ¬Odd (0:ℕ)) ho
  have two := Finset.one_lt_card.mpr ⟨p,contains p hp op,q,contains q hq oq,ne⟩
  exact (not_lt_of_ge two) hits

/-- In particular the number of actual obstruction primes is logarithmic in n. -/
theorem doubly_obstructs_exp {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) :
    n < 8000*64^P.card := by
  let k := P.card
  have hk : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have R : (2*k+1)*primorial (k+1) ≤ 8*8^k := by
    calc _ ≤ (2*2^k)*4^(k+1) := Nat.mul_le_mul (by omega) (primorial_le_four_pow _)
      _ = _ := by rw [pow_add,show (8:ℕ)=2*4 by decide,mul_pow]; ring
  apply (doubly_obstructs_size h).trans_le
  calc 125*((2*k+1)*primorial (k+1))^2 ≤ 125*(8*8^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left R _)
    _ = _ := by rw [mul_pow,←pow_mul, Nat.mul_comm k 2,pow_mul]; dsimp [k]; ring

end TernaryObstructions
